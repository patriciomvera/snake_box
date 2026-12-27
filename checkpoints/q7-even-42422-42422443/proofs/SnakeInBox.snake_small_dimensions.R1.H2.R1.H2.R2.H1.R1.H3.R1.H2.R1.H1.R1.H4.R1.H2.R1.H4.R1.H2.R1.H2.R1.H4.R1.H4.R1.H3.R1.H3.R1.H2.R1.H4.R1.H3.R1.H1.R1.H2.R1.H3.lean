import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s31458 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260687) (lf 122052099407904) (lf 90117)) (node (lf 11879653541) (lf 138553095569415) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898132620) (lf 1135032464785047638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 108807751488355205487591464) (lf 140752723886174) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1384593) (lf 3195205) (lf 7969849215037097885734) (lf 1384593)) (node (lf 105015105872015) (lf 8265060173910305767468) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832787653) (lf 1022407284762116108) (lf 14832787653) (lf 14832787653)) (node (lf 1957999) (lf 7010456380421731205134) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 3473779) (lf 990910671452045372) (lf 12013723795)) (node (lf 94905178124558541550665770) (lf 9150593962542034059310) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961290) (lf 1022413882771505178) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056371) (lf 792724797103849492) (lf 2056371) (lf 2056371))) (node (node (lf 14966841495) (lf 126452897726518) (lf 14966841495) (lf 14966841495)) (node (lf 14430052551) (lf 8265105217603160948794) (lf 14430052551) (lf 14430052551)) (node (lf 141302345490649) (lf 1022425978875985968) (lf 141302345490649) (lf 141302345490649)) (node (lf 2056411) (lf 140747555176470) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1138823) (lf 3195163) (lf 972891874627551264) (lf 1138823)) (node (lf 11611234443) (lf 1080989262411497479) (lf 11611234443) (lf 11611234443)) (node (lf 1071978771065159878) (lf 8855473103149164445786) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8855486620552901755048) (lf 675616912067182604) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403045515) (lf 3408215) (lf 140749300006960) (lf 10403045515)) (node (lf 11879702697) (lf 9371927868729675431980) (lf 11879702697) (lf 11879702697)) (node (lf 52232641372183) (lf 1022407284896333838) (lf 52232641372183) (lf 52232641372183)) (node (lf 1958063) (lf 1153018271159943182) (lf 1958063) (lf 1958063))) (node (node (lf 1253401) (lf 3506559) (lf 1153040264614051902) (lf 1253401)) (node (lf 69823216705583) (lf 1026922976333217846) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980353243) (lf 124805710135328) (lf 16980353243) (lf 16980353243)) (node (lf 8523817079) (lf 122052099407892) (lf 8523817079) (lf 8523817079))) (node (node (lf 11208532131) (lf 1026922978548154426) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 9371954898024021098554) (lf 7047094345) (lf 7047094345)) (node (lf 1892579) (lf 1022438074040942648) (lf 1892579) (lf 1892579)) (node (lf 141304358887647) (lf 972862187813208090) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1351813) (lf 3375405) (lf 7010555471708161441828) (lf 1351813)) (node (lf 97318390292645) (lf 1144046255673950320) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461164236816) (lf 9150666047623862812768) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958125) (lf 1153011673955860492) (lf 1958125) (lf 1958125))) (node (node (lf 9961448974183116652550) (lf 3375457) (lf 855785088431390776) (lf 9961448974183116652550)) (node (lf 3959840787) (lf 1135039059036340268) (lf 3959840787) (lf 3959840787)) (node (lf 8191327264458147414166) (lf 124805575901204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303419347121) (lf 1153040261392826382) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 50031738707987) (lf 1116987273641295879) (lf 1153043564356943952) (lf 50031738707987)) (node (lf 12752191664) (lf 138552827101238) (lf 12752191664) (lf 12752191664)) (node (lf 1576329145255452762) (lf 17181728800) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 1144050661371723990) (lf 140751984590868) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1026915284114751620) (lf 1008918475643289676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679563) (lf 8412679180088710447180) (lf 1679563) (lf 1679563)) (node (lf 9003056068993060733092) (lf 127550328954940) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304224751841) (lf 828752495148040224) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 335889) (lf 3408183) (lf 1153025969217847332) (lf 335889)) (node (lf 34637904994319) (lf 837764092583657516) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728595) (lf 9150666050922397696102) (lf 1728595) (lf 1728595)) (node (lf 7584194661) (lf 792711602964168718) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436088337) (lf 3309929) (lf 8191345261806441168952) (lf 5436088337)) (node (lf 34638307680279) (lf 8412553062806469427246) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709622509769) (lf 1022401787874983958) (lf 123709622509769) (lf 123709622509769)) (node (lf 974931) (lf 107756703186964) (lf 974931) (lf 974931))) (node (node (lf 14698111115) (lf 1080959577006932014) (lf 14698111115) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 1144040757645852726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690051161) (lf 140752723410980) (lf 53332690051161) (lf 53332690051161)) (node (lf 141303956185305) (lf 7674593214670058078230) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1035923583015338118) (lf 981902375571374166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344237589254090412032012) (lf 9371972922318135263308) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 1022439174492110918) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 828759092217905184) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3195157) (lf 936853181466918944) (lf 155655)) (node (lf 15637815465) (lf 1026943869269082208) (lf 15637815465) (lf 15637815465)) (node (lf 14966989003) (lf 1135043459901489238) (lf 14966989003) (lf 14966989003)) (node (lf 128108608659657) (lf 7674485122781442850828) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1646761) (lf 3211591) (lf 1153025969352065062) (lf 1646761)) (node (lf 8781505959783715651726) (lf 1135019267826745388) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269854691524) (lf 76972458213388) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8523735143) (lf 972855590743441422) (lf 8523735143) (lf 8523735143))) (node (node (lf 945853788618670227) (lf 3408249) (lf 1044956066809086012) (lf 945853788618670227)) (node (lf 105015911276715) (lf 9371972905825460846638) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 124804905009178) (lf 122610245066907) (lf 122610245066907)) (node (lf 9224480056518695862450) (lf 855780690384781332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122058542629014) (lf 16911876101) (lf 122058542629014) (lf 122058542629014)) (node (lf 127008023044291) (lf 8265123232001670463546) (lf 127008023044291) (lf 127008023044291)) (node (lf 141302345441489) (lf 1022438073504071728) (lf 141302345441489) (lf 141302345441489)) (node (lf 1153060609606975708) (lf 8191237156723686408214) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1204363) (lf 3244321) (lf 140751447654432) (lf 1204363)) (node (lf 12550758563) (lf 1144039658604183652) (lf 12550758563) (lf 12550758563)) (node (lf 1071978771065127054) (lf 9372026973210245202010) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 909421) (lf 1153003977374351372) (lf 909421) (lf 909421))) (node (node (lf 1155085) (lf 3211609) (lf 1153029268558086192) (lf 1155085)) (node (lf 11879686313) (lf 1135030262943186988) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038389123694614) (lf 78071969841166) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312605488510992432) (lf 990869989521588238) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893719) (lf 783720902088310828) (lf 8560181070686570725444) (lf 5972893719)) (node (lf 1564859) (lf 138550947823670) (lf 1564859) (lf 1564859)) (node (lf 15101305037) (lf 15234203680) (lf 15101305037) (lf 15101305037)) (node (lf 8523800679) (lf 999903577189629972) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013854883) (lf 1080966174076698682) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 1135032462905999418) (lf 14564270279) (lf 14564270279)) (node (lf 57731139018789) (lf 140754334187576) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445881521099734106302) (lf 6494001596149522546714) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 188423) (lf 3440943) (lf 7010591500505180471332) (lf 188423)) (node (lf 130304007577765) (lf 138555109204088) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432081) (lf 9372063005305799114848) (lf 14027432081) (lf 14027432081)) (node (lf 1941675) (lf 7231952416195958210572) (lf 1941675) (lf 1941675))) (node (node (lf 11745222795) (lf 3375461) (lf 140749836877880) (lf 11745222795)) (node (lf 4094058517) (lf 1144052855360962604) (lf 4094058517) (lf 4094058517)) (node (lf 9076798001593970114710) (lf 6644269076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132506789224625) (lf 82465519747092) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1270064576834265106) (lf 95666571755566) (lf 1153042465382170712) (lf 1270064576834265106)) (node (lf 140750240546992) (lf 138553095569462) (lf 140750240546992) (lf 140750240546992)) (node (lf 15101321431) (lf 792723701014855716) (lf 15101321431) (lf 15101321431)) (node (lf 13872496543863466164280) (lf 936831191234117654) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 30239724199971) (lf 1080976069681348684) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663171) (lf 9371909871923351961676) (lf 1663171) (lf 1663171)) (node (lf 108203214782563847118798918) (lf 17181925436) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 17249050849) (lf 936838887815544864) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 598057) (lf 3277113) (lf 8560226089090658467876) (lf 598057)) (node (lf 61026049777679) (lf 1116987273641377836) (lf 61026049777679) (lf 61026049777679)) (node (lf 6107586579) (lf 9372063008604333998182) (lf 6107586579) (lf 6107586579)) (node (lf 7315693613) (lf 990869989521260558) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940559) (lf 3457387) (lf 936853181466918972) (lf 14026940559)) (node (lf 93696104703966975552176150) (lf 1135009372356165678) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272265) (lf 82470016352278) (lf 15101272265) (lf 15101272265)) (node (lf 111830139851395718072385586) (lf 122052099178516) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14765211788) (lf 138550143148078) (lf 14765211788) (lf 14765211788)) (node (lf 15369543875) (lf 138555109081142) (lf 15369543875) (lf 15369543875)) (node (lf 53332690018337) (lf 91266109374502) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445854497302812360920) (lf 1153018271696814102) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3825541159) (lf 1035945571099918422) (lf 3825541159) (lf 3825541159)) (node (lf 112713566560397) (lf 9150666036628746534988) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454243913) (lf 1022435876628267088) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227913) (lf 140749299908640) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548875) (lf 3326229) (lf 1044939574134423584) (lf 548875)) (node (lf 3959791659) (lf 1117015861950873696) (lf 3959791659) (lf 3959791659)) (node (lf 14027382927) (lf 8855446081551400173658) (lf 14027382927) (lf 14027382927)) (node (lf 132506789388489) (lf 76967961591820) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1812045835) (lf 3342663) (lf 1153040263003439142) (lf 1812045835)) (node (lf 26941189365801) (lf 8855401020266358947884) (lf 26941189365801) (lf 26941189365801)) (node (lf 134155184259268) (lf 1022435872064864268) (lf 134155184259268) (lf 134155184259268)) (node (lf 17114734831) (lf 7674584203072756809742) (lf 17114734831) (lf 17114734831))) (node (node (lf 10256632912558071889926) (lf 3187075) (lf 1153030369009254462) (lf 10256632912558071889926)) (node (lf 1126004372998078618) (lf 9150666020136072118318) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956382669815962) (lf 1022435873004388378) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 958565) (lf 990893079265738772) (lf 958565) (lf 958565))) (node (node (lf 158331889188880) (lf 139646903238710) (lf 158331889188880) (lf 158331889188880)) (node (lf 4899528773) (lf 9150566947541339553850) (lf 4899528773) (lf 4899528773)) (node (lf 1153045214564942032) (lf 140752723509296) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 14093884496544902529118) (lf 8191291199919214952470) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597587) (lf 3457315) (lf 140751984590880) (lf 1597587)) (node (lf 26941055131661) (lf 138553901228134) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 8486529217773582450784) (lf 62128917192781) (lf 62128917192781)) (node (lf 909411) (lf 936825693675978764) (lf 909411) (lf 909411))) (node (node (lf 11610988683) (lf 3359067) (lf 1153035865627951152) (lf 11610988683)) (node (lf 132503030833297) (lf 9150611975841031946284) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653084887) (lf 1022435872199081998) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192074449) (lf 1153025967741452302) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825475609) (lf 1008900883457245228) (lf 1153043563685855302) (lf 3825475609)) (node (lf 2089151) (lf 1008918473160097846) (lf 2089151) (lf 2089151)) (node (lf 2072797) (lf 124808529051680) (lf 2072797) (lf 2072797)) (node (lf 7986798647) (lf 1044942872669356052) (lf 7986798647) (lf 7986798647))) (node (node (lf 6778331173) (lf 1116994971229945914) (lf 6778331173) (lf 6778331173)) (node (lf 15638012101) (lf 1135033562417643578) (lf 15638012101) (lf 15638012101)) (node (lf 130307766132933) (lf 124807723647036) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304359002361) (lf 1153018271965249562) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1237127) (lf 3211569) (lf 8560118002699601379364) (lf 1237127)) (node (lf 1062946280693907620) (lf 139654889193479) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101206673) (lf 1135033565236215908) (lf 15101206673) (lf 15101206673)) (node (lf 1958059) (lf 140746884087820) (lf 1958059) (lf 1958059))) (node (node (lf 1140973581) (lf 3506533) (lf 7969930289725995352120) (lf 1140973581)) (node (lf 3825508373) (lf 1080959575597170734) (lf 3825508373) (lf 3825508373)) (node (lf 66526963769369) (lf 124807857881108) (lf 66526963769369) (lf 66526963769369)) (node (lf 8892402629997261095088) (lf 972859988789870612) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1532059) (lf 963865986695086126) (lf 1532059) (lf 1532059)) (node (lf 5570601027) (lf 138553498271798) (lf 5570601027) (lf 5570601027)) (node (lf 14967070935) (lf 124805576097828) (lf 14967070935) (lf 14967070935)) (node (lf 141303956299993) (lf 1044917583901622294) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 88859811120682653817520134) (lf 1117004865827602439) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504331) (lf 8855446073854818779212) (lf 14698504331) (lf 14698504331)) (node (lf 135805324288167) (lf 140750239850558) (lf 135805324288167) (lf 135805324288167)) (node (lf 17248952545) (lf 792724797103849504) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1253511) (lf 3440955) (lf 8117360117232259432486) (lf 1253511)) (node (lf 91277957943850287122137102) (lf 8264979109117012951084) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728659) (lf 1144052859924365424) (lf 1728659) (lf 1728659)) (node (lf 16175177933) (lf 6051207674188580175886) (lf 16175177933) (lf 16175177933))) (node (node (lf 936845489248256140) (lf 3375473) (lf 140750642249788) (lf 936845489248256140)) (node (lf 8120639543) (lf 8265105211006091182126) (lf 8120639543) (lf 8120639543)) (node (lf 16711884953) (lf 1022435872735952918) (lf 16711884953) (lf 16711884953)) (node (lf 2007251) (lf 828752495148040212) (lf 2007251) (lf 2007251))) (node (node (lf 10403111055) (lf 112159112134710) (lf 10403111055) (lf 10403111055)) (node (lf 15369609413) (lf 8043699252721969889338) (lf 15369609413) (lf 15369609413)) (node (lf 53332555735073) (lf 1022431475763118118) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445854497302006923448) (lf 8117396137233185439766) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7046766629) (lf 1117010364392734806) (lf 7046766629) (lf 7046766629)) (node (lf 114912724033677) (lf 9372062994310682837068) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642341) (lf 140752723771472) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178765) (lf 990893079265738784) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 990899676335603744) (lf 1138821)) (node (lf 3959775243) (lf 1144037459715145824) (lf 3959775243) (lf 3959775243)) (node (lf 13624729743) (lf 8486529214475047567450) (lf 13624729743) (lf 13624729743)) (node (lf 136905372803273) (lf 882782497342128140) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9597722763) (lf 3244369) (lf 8560118009296671146032) (lf 9597722763)) (node (lf 11216124826914795094032) (lf 8412697176895033917484) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232775721031) (lf 140752723214348) (lf 52232775721031) (lf 52232775721031)) (node (lf 1958119) (lf 1153012773601722382) (lf 1958119) (lf 1958119))) (node (node (lf 118207768879251) (lf 3383707) (lf 8560226103384309628990) (lf 118207768879251)) (node (lf 4094124077) (lf 9372062977818008420398) (lf 4094124077) (lf 4094124077)) (node (lf 15101305051) (lf 1044959918455324698) (lf 15101305051) (lf 15101305051)) (node (lf 16980549861) (lf 104457765879828) (lf 16980549861) (lf 16980549861))) (node (node (lf 1297089471455625232) (lf 963872583899070522) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5436416069) (lf 8486511182484352008250) (lf 5436416069) (lf 5436416069)) (node (lf 843875) (lf 1022424879901212728) (lf 843875) (lf 843875)) (node (lf 115457101795695841518534718) (lf 1153040261929697302) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 172037) (lf 3227943) (lf 140752387293216) (lf 172037)) (node (lf 33538393350157) (lf 1117024657037197317) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396644407632368042000) (lf 9371972933313251541088) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 811083) (lf 140746883858444) (lf 811083) (lf 811083))) (node (node (lf 13758734477) (lf 3490139) (lf 8191345257408394657840) (lf 13758734477)) (node (lf 1466419) (lf 9150620983040286703660) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 140752723230734) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419347177) (lf 7969930266636251168782) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14563877015) (lf 1026915282100977708) (lf 1153040265822011472) (lf 14563877015)) (node (lf 12819308721) (lf 138552155930678) (lf 12819308721) (lf 12819308721)) (node (lf 69825498701915) (lf 122052435230752) (lf 69825498701915) (lf 69825498701915)) (node (lf 16712130775) (lf 1044949469739221012) (lf 16712130775) (lf 16712130775))) (node (node (lf 125905692598437) (lf 138550948454458) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 9372026955618059157562) (lf 1663051) (lf 1663051)) (node (lf 130307497435301) (lf 124808529051708) (lf 130307497435301) (lf 130307497435301)) (node (lf 17249067257) (lf 7969930273233320935450) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 204807) (lf 3391797) (lf 936838887815741476) (lf 204807)) (node (lf 1062946280693858444) (lf 8412499018511429255212) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178579089) (lf 9372026978707803340900) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056363) (lf 1153035863212032012) (lf 2056363) (lf 2056363))) (node (node (lf 2214731789) (lf 3457383) (lf 1153035866164822072) (lf 2214731789)) (node (lf 11363716799950563344404) (lf 7527109347266800336942) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 15101272279) (lf 124809468690452) (lf 15101272279) (lf 15101272279)) (node (lf 974965) (lf 90162369658900) (lf 974965) (lf 974965))) (node (node (lf 14698373275) (lf 1008901982968873006) (lf 14698373275) (lf 14698373275)) (node (lf 14161600707) (lf 138553766740022) (lf 14161600707) (lf 14161600707)) (node (lf 1827031) (lf 1022425978070679588) (lf 1827031) (lf 1827031)) (node (lf 141303956283609) (lf 7674584207470803320854) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 783718705347707014) (lf 138552155930631) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535388872717) (lf 8486529206778466173004) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394278) (lf 140754334285892) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260675) (lf 972868784883023904) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1253509) (lf 3162431) (lf 8560118003799113007142) (lf 1253509)) (node (lf 97318524477583) (lf 9150422824656682041388) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569923) (lf 124803965157388) (lf 14698569923) (lf 14698569923)) (node (lf 15906676909) (lf 8191029986742780477454) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 3482023) (lf 972891874627551292) (lf 1812127763)) (node (lf 16711622809) (lf 8855419035764380090414) (lf 16711622809) (lf 16711622809)) (node (lf 51133398278171) (lf 1044959918186889238) (lf 51133398278171) (lf 51133398278171)) (node (lf 2023635) (lf 990882084149297172) (lf 2023635) (lf 2023635))) (node (node (lf 14966546575) (lf 119855827861558) (lf 14966546575) (lf 14966546575)) (node (lf 12027736542807803314182) (lf 9150503897146556252218) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 12986944728738600452128) (lf 140754334040102) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1007707) (lf 891795194289553430) (lf 1007707) (lf 1007707))) (node (node (lf 11342766245) (lf 1026940570734198874) (lf 11342766245) (lf 11342766245)) (node (lf 130306960629901) (lf 8855446079352376918102) (lf 130306960629901) (lf 130306960629901)) (node (lf 66527500738601) (lf 140752723837016) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326221) (lf 104457765879840) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3293455) (lf 17180360736) (lf 155653)) (node (lf 12416524453) (lf 138553095938138) (lf 12416524453) (lf 12416524453)) (node (lf 8707854107422429315212) (lf 9371972927815693402198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 108807751488355205353373736) (lf 140753059471464) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1646737) (lf 3227973) (lf 8117423167627042734118) (lf 1646737)) (node (lf 7010555477762724118670) (lf 8412634126500250615852) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832836805) (lf 1022408384273760268) (lf 14832836805) (lf 14832836805)) (node (lf 7584211047) (lf 747675606019473422) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 3506547) (lf 999917870841004092) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 1135030263077404718) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 828747000475746330) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1859795) (lf 855775192826560532) (lf 1859795) (lf 1859795))) (node (node (lf 14966841487) (lf 131950321729590) (lf 14966841487) (lf 14966841487)) (node (lf 15503794375) (lf 8486466146488078221370) (lf 15503794375) (lf 15503794375)) (node (lf 123709890961617) (lf 1022431476434206768) (lf 123709890961617) (lf 123709890961617)) (node (lf 2056379) (lf 7674701301061115166742) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1204359) (lf 3277083) (lf 990906273405468704) (lf 1204359)) (node (lf 11745452195) (lf 1117018060839911524) (lf 11745452195) (lf 11745452195)) (node (lf 999913480043151502) (lf 1135033564565127258) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9150634525732254580904) (lf 7674521151578461880332) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476885643) (lf 3424599) (lf 8117423173124600873008) (lf 11476885643)) (node (lf 132503030849705) (lf 8412724198492798189612) (lf 132503030849705) (lf 132503030849705)) (node (lf 103367511432038939215151174) (lf 1022408384407977998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1974385) (lf 8117396132835138928654) (lf 1974385) (lf 1974385))) (node (node (lf 1677910037) (lf 3539327) (lf 8191345265104976052286) (lf 1677910037)) (node (lf 69823216672815) (lf 1035930175722176566) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305037) (lf 124806381305888) (lf 15101305037) (lf 15101305037)) (node (lf 8121147495) (lf 127550328635412) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476967587) (lf 1026922978682372154) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 8486529196882861523002) (lf 7047159881) (lf 7047159881)) (node (lf 1859779) (lf 999900278990553144) (lf 1859779) (lf 1859779)) (node (lf 141304358887615) (lf 990876586591125530) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1613957) (lf 3440941) (lf 8560081973902582349860) (lf 1613957)) (node (lf 97318390292621) (lf 1144046255204073479) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432137) (lf 1135039062526001248) (lf 14027432137) (lf 14027432137)) (node (lf 1941731) (lf 1153012773467504652) (lf 1941731) (lf 1941731))) (node (node (lf 1215997189231337478) (lf 3408225) (lf 936849882932019256) (lf 1215997189231337478)) (node (lf 12550824099) (lf 9372026947921477763116) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571222) (lf 124805710135316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507057660081) (lf 8560280120191559106574) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50031738707979) (lf 138550008913964) (lf 1153049061915164752) (lf 50031738707979)) (node (lf 140750240546992) (lf 1026940568519524406) (lf 140750240546992) (lf 140750240546992)) (node (lf 1576329145255452758) (lf 17181925408) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 2039929) (lf 1153006177068728342) (lf 2039929) (lf 2039929))) (node (node (lf 1026915284316102788) (lf 1026932871938015237) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 13758980291) (lf 8855401037858544992332) (lf 13758980291) (lf 13758980291)) (node (lf 9003074083391570215076) (lf 127558583386172) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 17249050873) (lf 90163980304416) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 598033) (lf 3424567) (lf 7674728330355460833316) (lf 598033)) (node (lf 61027123601455) (lf 1008900880973873196) (lf 61027123601455) (lf 61027123601455)) (node (lf 6107619411) (lf 1135039062928654438) (lf 6107619411) (lf 6107619411)) (node (lf 7584194637) (lf 855761998686879758) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219409) (lf 3359083) (lf 1153042463234687032) (lf 5436219409)) (node (lf 34638307581975) (lf 8486340039101441851438) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930391) (lf 124804636344342) (lf 136904298930391) (lf 136904298930391)) (node (lf 811091) (lf 114354578259988) (lf 811091) (lf 811091))) (node (node (lf 14698373275) (lf 1080959575597105159) (lf 14698373275) (lf 14698373275)) (node (lf 11953940559313576148996) (lf 1117024657037197366) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 53332690051153) (lf 140754334023716) (lf 53332690051153) (lf 53332690051153)) (node (lf 141303956185273) (lf 8191102048734865047574) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1384489) (lf 1008923973201428566) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947084) (lf 8855473095452583051340) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454243941) (lf 1044959921408114758) (lf 62129454243941) (lf 62129454243941)) (node (lf 3383707) (lf 936845484885409824) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548871) (lf 3227925) (lf 972881979022753824) (lf 548871)) (node (lf 15637881001) (lf 1035951068523839584) (lf 15637881001) (lf 15637881001)) (node (lf 14027415695) (lf 9372062999808240975958) (lf 14027415695) (lf 14027415695)) (node (lf 136905372803303) (lf 7969633027961332547596) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7379454317793767374980) (lf 3227975) (lf 1153030367398641702) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 9371864818334892130348) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 120960776290500) (lf 124803965485068) (lf 120960776290500) (lf 120960776290500)) (node (lf 7449927727) (lf 990869989521358862) (lf 7449927727) (lf 7449927727))) (node (node (lf 1243006692703223812) (lf 3424633) (lf 140752253059132) (lf 1243006692703223812)) (node (lf 105015911276699) (lf 8855473078959908634670) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675210) (lf 1022421579353014298) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2007157) (lf 140749299908628) (lf 2007157) (lf 2007157))) (node (node (lf 122058542629006) (lf 16912523318) (lf 122058542629006) (lf 122058542629006)) (node (lf 15503909063) (lf 8412697184591615311930) (lf 15503909063) (lf 15503909063)) (node (lf 9445746397716005191888) (lf 1022439173015715888) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 1153060609606910172) (lf 8191246163922941165590) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1335435) (lf 3277089) (lf 990910671452045344) (lf 1335435)) (node (lf 12550758539) (lf 1144039658738401380) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770662473870) (lf 1135043460169924698) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 893027) (lf 1153006176397639692) (lf 893027) (lf 893027))) (node (node (lf 9887652990688889487364) (lf 3227993) (lf 1153030368069730352) (lf 9887652990688889487364)) (node (lf 132503030833321) (lf 9371954890327439704108) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110882003) (lf 124804099702798) (lf 122610110882003) (lf 122610110882003)) (node (lf 13577312605488510795824) (lf 999877188910546958) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797333) (lf 94566925910060) (lf 8560226106682844512324) (lf 2214797333)) (node (lf 17114325179) (lf 1144016568389681206) (lf 17114325179) (lf 17114325179)) (node (lf 16980386013) (lf 138001460477984) (lf 16980386013) (lf 16980386013)) (node (lf 8523800663) (lf 140750239547412) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013887651) (lf 1080966172666970119) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 9371972912422530613306) (lf 15638012103) (lf 15638012103)) (node (lf 107598678076773038304280644) (lf 104460248924220) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445881521099733975230) (lf 7010510430214329516058) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 319495) (lf 3457327) (lf 7231952429390097743908) (lf 319495)) (node (lf 130304007577741) (lf 1144050653720461432) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206729) (lf 1144052858850623584) (lf 15101206729) (lf 15101206729)) (node (lf 1958115) (lf 7674674273965792755724) (lf 1958115) (lf 1958115))) (node (node (lf 1171595) (lf 3391845) (lf 7674701319752812838968) (lf 1171595)) (node (lf 4094107685) (lf 837765192095285294) (lf 4094107685) (lf 4094107685)) (node (lf 1777753) (lf 15234203668) (lf 1777753) (lf 1777753)) (node (lf 141303419117745) (lf 828744798566531092) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1270064576834265098) (lf 837765197262700590) (lf 8560289168072744091736) (lf 1270064576834265098)) (node (lf 17181376688) (lf 1026943867054456886) (lf 17181376688) (lf 17181376688)) (node (lf 17114603743) (lf 1022413883442593828) (lf 17114603743) (lf 17114603743)) (node (lf 13872496543863466033208) (lf 972859988789952534) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 56628540203047) (lf 1080976068271767559) (lf 56628540203047) (lf 56628540203047)) (node (lf 1794251) (lf 9150566957436944203852) (lf 1794251) (lf 1794251)) (node (lf 108203214782563847118798886) (lf 1130522266477199422) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141303956250849) (lf 972867685371379744) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 79791760605869320014184452) (lf 3309881) (lf 1153035864822644772) (lf 79791760605869320014184452)) (node (lf 91276186993368266130636814) (lf 138550008266796) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1761491) (lf 1144052859253276774) (lf 1761491) (lf 1761491)) (node (lf 7315497005) (lf 1044913185855012878) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456909) (lf 3506539) (lf 972881979022753852) (lf 11879456909)) (node (lf 93696104730988573316399126) (lf 9371783754641110941742) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711950553) (lf 124804636573718) (lf 16711950553) (lf 16711950553)) (node (lf 2023669) (lf 127550328406036) (lf 2023669) (lf 2023669))) (node (node (lf 1802394) (lf 1144009971790233646) (lf 1802394) (lf 1802394)) (node (lf 13758963909) (lf 1144050653250650166) (lf 13758963909) (lf 13758963909)) (node (lf 53332689952801) (lf 124805710315558) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445854497302812360888) (lf 828744798835245078) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7046766631) (lf 1080981567239487574) (lf 7046766631) (lf 7046766631)) (node (lf 121509793849485) (lf 1135039061183823948) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129454243881) (lf 1022439175163199568) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260681) (lf 101159096746016) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286739) (lf 3162391) (lf 140750239547424) (lf 286739)) (node (lf 3154468899) (lf 138553498271749) (lf 3154468899) (lf 3154468899)) (node (lf 14966988943) (lf 9150593986731289870426) (lf 14966988943) (lf 14966988943)) (node (lf 132506789388457) (lf 738667307118788620) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1812062219) (lf 3375437) (lf 1153049059096592422) (lf 1812062219)) (node (lf 62125695688749) (lf 1135024765384966188) (lf 62125695688749) (lf 62125695688749)) (node (lf 134155184308420) (lf 1022438071088152588) (lf 134155184308420) (lf 134155184308420)) (node (lf 1974511) (lf 7969732108252646506510) (lf 1974511) (lf 1974511))) (node (node (lf 10256777027746147745798) (lf 3219847) (lf 7969930293024530235454) (lf 10256777027746147745798)) (node (lf 1126004372998013082) (lf 1135039059170557998) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810525) (lf 990876587061379098) (lf 1810525) (lf 1810525)) (node (lf 16980582645) (lf 999900278654697492) (lf 16980582645) (lf 16980582645))) (node (node (lf 1297089471455625232) (lf 139647037456438) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5436416071) (lf 1135026965347778618) (lf 5436416071) (lf 5436416071)) (node (lf 1153045214564909264) (lf 140754334122032) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 14093884496544902529086) (lf 8560226081394077073430) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597603) (lf 3522851) (lf 999920069864292384) (lf 1597603)) (node (lf 24741897609229) (lf 138553901244518) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418129) (lf 8855464099248444571744) (lf 62127843418129) (lf 62127843418129)) (node (lf 1007727) (lf 972854491231813644) (lf 1007727) (lf 1007727))) (node (node (lf 13758472331) (lf 3391835) (lf 8117540266714912718896) (lf 13758472331)) (node (lf 16174686377) (lf 1135032461966475308) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881943) (lf 1022438071222370318) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192074417) (lf 1153029266276384782) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972959257) (lf 1026915279751708677) (lf 8117540284307098763344) (lf 5972959257)) (node (lf 12819325103) (lf 1026932871938015286) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 124809065988128) (lf 16980353229) (lf 16980353229)) (node (lf 7986667575) (lf 140750642249748) (lf 7986667575) (lf 7986667575))) (node (node (lf 6778363941) (lf 138550947823621) (lf 6778363941) (lf 6778363941)) (node (lf 14564335817) (lf 9371981919621785370682) (lf 14564335817) (lf 14564335817)) (node (lf 130307766132901) (lf 108858295500860) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304359002353) (lf 8191183115727181119514) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1368199) (lf 3260721) (lf 1153022670682914852) (lf 1368199)) (node (lf 8707655931444491223180) (lf 139654889267326) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174948497) (lf 9371981942711529554020) (lf 16174948497) (lf 16174948497)) (node (lf 1859787) (lf 7969849200743446724620) (lf 1859787) (lf 1859787))) (node (node (lf 2214731791) (lf 3359079) (lf 8117504242315940200504) (lf 2214731791)) (node (lf 4093943829) (lf 1116988373153005614) (lf 4093943829) (lf 4093943829)) (node (lf 12691792317210438467608) (lf 124808529051668) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445818464107209818288) (lf 999881586956746772) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1794203) (lf 963865986829303854) (lf 1794203) (lf 1794203)) (node (lf 5570650179) (lf 1144037459110920246) (lf 5570650179) (lf 5570650179)) (node (lf 14967070935) (lf 90168208359460) (lf 14967070935) (lf 14967070935)) (node (lf 141303956299961) (lf 140747554947094) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 96218610196643) (lf 1117004866834595916) (lf 96218610196643) (lf 96218610196643)) (node (lf 1679437) (lf 9150593979034708475980) (lf 1679437) (lf 1679437)) (node (lf 128108608413863) (lf 1022431477776384068) (lf 128108608413863) (lf 128108608413863)) (node (lf 9482770506747171700960) (lf 828753594659684384) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1384583) (lf 3473723) (lf 8560081975002093977638) (lf 1384583)) (node (lf 91277957943849737030778894) (lf 8412553061706957799468) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698602707) (lf 1144052860461236344) (lf 14698602707) (lf 14698602707)) (node (lf 16175177901) (lf 6124994650483552600078) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 3408241) (lf 972886377069330492) (lf 1204243)) (node (lf 66524279136281) (lf 1135024765519183918) (lf 66524279136281) (lf 66524279136281)) (node (lf 136904298930329) (lf 1022438071759241238) (lf 136904298930329) (lf 136904298930329)) (node (lf 2007219) (lf 855774093314916372) (lf 2007219) (lf 2007219))) (node (node (lf 12819062935) (lf 117656670355510) (lf 12819062935) (lf 12819062935)) (node (lf 8412634141899923931268) (lf 8412634134196832010298) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332287299617) (lf 1022438072832983078) (lf 53332287299617) (lf 53332287299617)) (node (lf 9445854496202495295672) (lf 8191183113528157863958) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3825606697) (lf 138552827486294) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301325) (lf 1144052857508446284) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454227529) (lf 140754334384208) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195149) (lf 999900278654697504) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3293463) (lf 1044942872669356064) (lf 1204357)) (node (lf 11745468587) (lf 1035953267547095140) (lf 11745468587) (lf 11745468587)) (node (lf 16040845511) (lf 9150612001129799385178) (lf 16040845511) (lf 16040845511)) (node (lf 136905372803241) (lf 936825693675880460) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403029131) (lf 3260753) (lf 1153022671488221232) (lf 10403029131)) (node (lf 11216124826914660876304) (lf 8855419034664868462636) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232775720983) (lf 124804099375118) (lf 52232775720983) (lf 52232775720983)) (node (lf 16040911023) (lf 7674638246268285353998) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429659287) (lf 3408255) (lf 1153035866567475262) (lf 14429659287)) (node (lf 1564735) (lf 1144052855495180334) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 140747823931418) (lf 16980353243) (lf 16980353243)) (node (lf 2072821) (lf 114354578489364) (lf 2072821) (lf 2072821))) (node (node (lf 1297089471455625232) (lf 981886982408585274) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973286981) (lf 8855446063959214129210) (lf 5973286981) (lf 5973286981)) (node (lf 811075) (lf 1022425979412856888) (lf 811075) (lf 811075)) (node (lf 141304358953199) (lf 8191345243114743496726) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 303109) (lf 3260711) (lf 8117315080136474017828) (lf 303109)) (node (lf 33538124849165) (lf 1117024657037197319) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716465226405969936) (lf 8855473106447699329120) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811051) (lf 6789140486433576091660) (lf 811051) (lf 811051))) (node (node (lf 7527046280383705464964) (lf 3539291) (lf 1153042462697816112) (lf 7527046280383705464964)) (node (lf 450611) (lf 1135033561478119468) (lf 450611) (lf 450611)) (node (lf 122609976533143) (lf 140754333843470) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057856721) (lf 8117504219226196017166) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14564139161) (lf 1080958477495304236) (lf 8191345275000580702288) (lf 14564139161)) (node (lf 17248542905) (lf 1035945568885194806) (lf 17248542905) (lf 17248542905)) (node (lf 69825498701911) (lf 124809468690464) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114783975) (lf 140751447654420) (lf 17114783975) (lf 17114783975))) (node (node (lf 774711505958748292) (lf 1144016568994218042) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6107537483) (lf 1135043458022441018) (lf 6107537483) (lf 6107537483)) (node (lf 9003074085041039229124) (lf 118753900298300) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 17249067249) (lf 8117504225823265783834) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 335879) (lf 3424565) (lf 990882084149493796) (lf 335879)) (node (lf 1433647) (lf 8855220876281263800364) (lf 1433647) (lf 1433647)) (node (lf 132506252353737) (lf 1135043460841013348) (lf 132506252353737) (lf 132506252353737)) (node (lf 1663147) (lf 8117540246923703418892) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 3539303) (lf 8117540271112959230008) (lf 3288473613)) (node (lf 34638441930791) (lf 7896044228741662457902) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384969) (lf 127558583386132) (lf 14564384969) (lf 14564384969)) (node (lf 958563) (lf 101158828113940) (lf 958563) (lf 958563))) (node (node (lf 12550627475) (lf 1008901983103090734) (lf 12550627475) (lf 12550627475)) (node (lf 8338874188302428700867) (lf 1144039658134208566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114587351) (lf 1022431475628900388) (lf 17114587351) (lf 17114587351)) (node (lf 141303956283577) (lf 8117306065240637866006) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8486285992611741450374) (lf 138552156414028) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132727140365) (lf 8855464088253328293964) (lf 51132727140365) (lf 51132727140365)) (node (lf 8781695141208057757862) (lf 1022431477910601798) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326211) (lf 990883183660941344) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1384581) (lf 3350935) (lf 855775192826740774) (lf 1384581)) (node (lf 131403519221927) (lf 1135009372221947948) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698569875) (lf 1022399588180606988) (lf 14698569875) (lf 14698569875)) (node (lf 16980484301) (lf 1153003977508569102) (lf 16980484301) (lf 16980484301))) (node (node (lf 5570224147) (lf 3359091) (lf 990906273405468732) (lf 5570224147)) (node (lf 136351858360472) (lf 1135026964542472238) (lf 136351858360472) (lf 136351858360472)) (node (lf 52232909905995) (lf 140754333909014) (lf 52232909905995) (lf 52232909905995)) (node (lf 2023603) (lf 999889283538255892) (lf 2023603) (lf 2023603))) (node (node (lf 14966841499) (lf 123154228576310) (lf 14966841499) (lf 14966841499)) (node (lf 98531217821732469624815622) (lf 1135019268766269498) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025212121) (lf 1022418282294476848) (lf 123710025212121) (lf 123710025212121)) (node (lf 1007675) (lf 972859988790181910) (lf 1007675) (lf 1007675))) (node (node (lf 11879653543) (lf 1117012563281772634) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132676) (lf 1135030265761759318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642313) (lf 140754334449752) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162383) (lf 114354578489376) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 548869) (lf 3326223) (lf 882809985133166624) (lf 548869)) (node (lf 15637749925) (lf 1144034161180262490) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898083468) (lf 1135033564296691798) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789404901) (lf 140754334580840) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1384601) (lf 3342661) (lf 8191210143922015158310) (lf 1384601)) (node (lf 8781505959783715651750) (lf 8855355984270085161004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16443482329) (lf 1022413881831981068) (lf 16443482329) (lf 16443482329)) (node (lf 8523751535) (lf 792711602964267022) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013756563) (lf 3252619) (lf 140751984590908) (lf 12013756563)) (node (lf 94905178115550791936065562) (lf 9371954891426951331886) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357895706) (lf 1022418280818081818) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1859763) (lf 936839987327189012) (lf 1859763) (lf 1859763))) (node (node (lf 104463940632718) (lf 131948911968263) (lf 104463940632718) (lf 104463940632718)) (node (lf 14430036163) (lf 1135024766324490298) (lf 14430036163) (lf 14430036163)) (node (lf 141302345474265) (lf 972874283179769904) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445872513900345131228) (lf 8191210135125922136086) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335431) (lf 3178785) (lf 999913472794427424) (lf 1335431)) (node (lf 12550791339) (lf 138553767010404) (lf 12550791339) (lf 12550791339)) (node (lf 1071971074081079438) (lf 9150666044325327929434) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9150666052579047833768) (lf 7969669056758351577100) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13624369291) (lf 3490135) (lf 8191210149419573297200) (lf 13624369291)) (node (lf 11879702673) (lf 8855446056262632734764) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038939215151126) (lf 1022413881966198798) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129454063665) (lf 1153022669206519822) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797335) (lf 125353386082309) (lf 1153043563148984382) (lf 2214797335)) (node (lf 1432213954964701230) (lf 1080966172666970166) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 16980386013) (lf 124806918242336) (lf 16980386013) (lf 16980386013)) (node (lf 8121147479) (lf 17180360724) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013838499) (lf 1035930177802911802) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 8855464078357723643962) (lf 13490512069) (lf 13490512069)) (node (lf 1859747) (lf 1044959920468590648) (lf 1859747) (lf 1859747)) (node (lf 141304358756543) (lf 140747823382554) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1105927) (lf 3457325) (lf 1153018272636338212) (lf 1105927)) (node (lf 95119232770189) (lf 1144046255808168048) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206733) (lf 9372026976508780085344) (lf 15101206733) (lf 15101206733)) (node (lf 2056429) (lf 6789194529629104635916) (lf 2056429) (lf 2056429))) (node (node (lf 11745239183) (lf 3490145) (lf 990893079265771576) (lf 11745239183)) (node (lf 12550824083) (lf 1135043457082916908) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 124806381305876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303419314385) (lf 1153043559927758862) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1270046982567772170) (lf 138550008930348) (lf 8191345279398627213400) (lf 1270046982567772170)) (node (lf 17181425848) (lf 1080983764853276726) (lf 17181425848) (lf 17181425848)) (node (lf 15101321435) (lf 1022408385884373028) (lf 15101321435) (lf 15101321435)) (node (lf 66527500640313) (lf 828744798566613014) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1368103) (lf 1026932874152804428) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 9150548943038434689100) (lf 14698520779) (lf 14698520779)) (node (lf 1892455) (lf 17180680252) (lf 1892455) (lf 1892455)) (node (lf 141304224686305) (lf 855774093314916384) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 335897) (lf 3473719) (lf 7969930278730879074340) (lf 335897)) (node (lf 25841409253391) (lf 1026915279751790636) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839151123) (lf 9372026979807314968678) (lf 5839151123) (lf 5839151123)) (node (lf 7584194605) (lf 882783596853755918) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 3391851) (lf 1153043562746331192) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 8855274920576303972398) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509721) (lf 1022413882503069718) (lf 123709622509721) (lf 123709622509721)) (node (lf 811059) (lf 118753161642004) (lf 811059) (lf 811059))) (node (node (lf 14832328845) (lf 1116988374025961518) (lf 14832328845) (lf 14832328845)) (node (lf 13758931139) (lf 138554572144694) (lf 13758931139) (lf 13758931139)) (node (lf 53332690051105) (lf 1022413883576811558) (lf 53332690051105) (lf 53332690051105)) (node (lf 141303956054201) (lf 1153012774138593302) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2751782949) (lf 1008923973335646294) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114897932) (lf 9150621000632472748108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500755045) (lf 140752723689542) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178761) (lf 972874282441244704) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 990896377800671264) (lf 155659)) (node (lf 1400875) (lf 1080987064797626464) (lf 1400875) (lf 1400875)) (node (lf 14966988999) (lf 1144052858179534934) (lf 14966988999) (lf 14966988999)) (node (lf 136904835915977) (lf 1152999579327774732) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1138699) (lf 3260743) (lf 8117504232420335550502) (lf 1138699)) (node (lf 8781505959233624260750) (lf 8043744281021662281772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134155184308434) (lf 1022425976460066828) (lf 134155184308434) (lf 134155184308434)) (node (lf 8523735087) (lf 140747018076174) (lf 8523735087) (lf 8523735087))) (node (node (lf 1237015) (lf 3449251) (lf 140752387293244) (lf 1237015)) (node (lf 102816351084699) (lf 1135033561612337198) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 1022425977399590938) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121131109) (lf 855785088431357972) (lf 8121131109) (lf 8121131109))) (node (node (lf 122058542596238) (lf 16911876103) (lf 122058542596238) (lf 122058542596238)) (node (lf 8486466154191170060422) (lf 8486484160886587736122) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976714764496) (lf 1044959919931719728) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1139548161054703836) (lf 1153030366324899862) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597579) (lf 3293473) (lf 999917870841004064) (lf 1597579)) (node (lf 6862972516324592599178) (lf 1080990361923141639) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 9372063002007264231514) (lf 1712209) (lf 1712209)) (node (lf 893003) (lf 738667307118886924) (lf 893003) (lf 893003))) (node (node (lf 9887797105876965343236) (lf 3277145) (lf 7969930285327948841008) (lf 9887797105876965343236)) (node (lf 11879686289) (lf 8486529189186280128556) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748119) (lf 1022425976594284558) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312605488242360368) (lf 140747018305550) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3825410069) (lf 837764097616855084) (lf 1153035866970128452) (lf 3825410069)) (node (lf 1564847) (lf 963882476215304246) (lf 1564847) (lf 1564847)) (node (lf 16980353229) (lf 124807723647008) (lf 16980353229) (lf 16980353229)) (node (lf 8523800631) (lf 936856480001851412) (lf 8523800631) (lf 8523800631))) (node (node (lf 8338730055520019054755) (lf 1080966174210916410) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 8855473085556978401338) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076773038304280612) (lf 124807320944700) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445881521099197104318) (lf 1153012774407028762) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 581639) (lf 3522863) (lf 7674674287159932289060) (lf 581639)) (node (lf 130303739076749) (lf 139654889193477) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948553) (lf 8855473108646722584676) (lf 16174948553) (lf 16174948553)) (node (lf 2056431) (lf 7969822179145682452492) (lf 2056431) (lf 2056431))) (node (node (lf 1433743) (lf 3424613) (lf 7674728341350577111096) (lf 1433743)) (node (lf 4094107669) (lf 1008901980485500974) (lf 4094107669) (lf 4094107669)) (node (lf 66526963769431) (lf 124807320944660) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445818464107210014928) (lf 891795194289242132) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1269907) (lf 918829990421299246) (lf 1153043564893814872) (lf 1269907)) (node (lf 1597507) (lf 1080987063388209206) (lf 1597507) (lf 1597507)) (node (lf 1843423) (lf 1022418281489170468) (lf 1843423) (lf 1843423)) (node (lf 13872496543862660726840) (lf 990874387567869974) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88858040197222780681601030) (lf 1117004865827602437) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663115) (lf 1135026966555738188) (lf 1663115) (lf 1663115)) (node (lf 108203214782563297027211302) (lf 1130525565012131902) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 17249018097) (lf 990882084149297184) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1106053) (lf 3359035) (lf 8117540260117842952228) (lf 1106053)) (node (lf 91277957943850287122169894) (lf 1144008871808253996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1794259) (lf 1135043461646319728) (lf 1794259) (lf 1794259)) (node (lf 16175177957) (lf 140747017977870) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940557) (lf 3539307) (lf 990896377800671292) (lf 14026940557)) (node (lf 1515577) (lf 1135019267960963118) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 1022425977131155478) (lf 15101272217) (lf 15101272217)) (node (lf 2056437) (lf 17180131348) (lf 2056437) (lf 2056437))) (node (node (lf 14765211788) (lf 1144009971924451374) (lf 14765211788) (lf 14765211788)) (node (lf 125907840344261) (lf 139654889193526) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332555800657) (lf 1022421580158320678) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445854497302812229816) (lf 7674674279463350894614) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3288670245) (lf 1080981565829988359) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301381) (lf 9372026965513663807564) (lf 121510062301381) (lf 121510062301381)) (node (lf 66527500755017) (lf 1044959922079203408) (lf 66527500755017) (lf 66527500755017)) (node (lf 3293449) (lf 936849882931986464) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548883) (lf 3211543) (lf 891820483057057824) (lf 548883)) (node (lf 3959808043) (lf 138553498574944) (lf 3959808043) (lf 3959808043)) (node (lf 16040730767) (lf 1135030266030194778) (lf 16040730767) (lf 16040730767)) (node (lf 136904835899593) (lf 792710503452540940) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2885902347) (lf 3457357) (lf 828759092486406192) (lf 2885902347)) (node (lf 62125695688721) (lf 9371909854331165917228) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761367) (lf 1022439170599796748) (lf 1761367) (lf 1761367)) (node (lf 16175194287) (lf 1153011674090078222) (lf 16175194287) (lf 16175194287))) (node (node (lf 84023517546404981246148614) (lf 3416479) (lf 8117504245614475083838) (lf 84023517546404981246148614)) (node (lf 1126002723126591642) (lf 9372026949020989390894) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332555817037) (lf 1022438072027676698) (lf 53332555817037) (lf 53332555817037)) (node (lf 16712114405) (lf 1044936275599491092) (lf 16712114405) (lf 16712114405))) (node (node (lf 158336117121048) (lf 918836587625283642) (lf 158336117121048) (lf 158336117121048)) (node (lf 5973286983) (lf 9371927876426256826426) (lf 5973286983) (lf 5973286983)) (node (lf 1153045214430691536) (lf 101161714024504) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 14093884496544902398014) (lf 1153035863883120662) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 1044956066809085984) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 1144040758115811430) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192721) (lf 9150612004428334268512) (lf 62128917192721) (lf 62128917192721)) (node (lf 909387) (lf 990868890009731084) (lf 909387) (lf 909387))) (node (node (lf 11611021453) (lf 3440987) (lf 8191327243009885143088) (lf 11611021453)) (node (lf 16174686353) (lf 9371972904725949218860) (lf 16174686353) (lf 16174686353)) (node (lf 119311441649815) (lf 1022439170734014478) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303419363505) (lf 8117459183229922230286) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5973155865) (lf 1026915281966759980) (lf 8191327260602071187536) (lf 5973155865)) (node (lf 17114325179) (lf 1080976068271767606) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 120952923586592) (lf 1826911) (lf 1826911)) (node (lf 17114800375) (lf 990906273405468692) (lf 17114800375) (lf 17114800375))) (node (node (lf 88255274378863047984037892) (lf 138550948438074) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638077641) (lf 9150666026733141884986) (lf 15638077641) (lf 15638077641)) (node (lf 134705812644005) (lf 124807857881148) (lf 134705812644005) (lf 134705812644005)) (node (lf 17249067261) (lf 1153022670011826202) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1630343) (lf 3309873) (lf 855774093315112996) (lf 1630343)) (node (lf 1062946280693907596) (lf 783720896786710572) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178579145) (lf 9150666049822886068324) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859755) (lf 1153025967607234572) (lf 1859755) (lf 1859755))) (node (node (lf 3288473615) (lf 3408231) (lf 8191291218610912624696) (lf 3288473615)) (node (lf 11363716799950966112292) (lf 138550142484526) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 12691900403601495359512) (lf 124809065988116) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445818464106941382832) (lf 140747554865172) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12550627475) (lf 981880385204600878) (lf 12550627475) (lf 12550627475)) (node (lf 13356277955) (lf 1080989262411497526) (lf 13356277955) (lf 13356277955)) (node (lf 1827035) (lf 1022421580024102948) (lf 1827035) (lf 1827035)) (node (lf 136905775456473) (lf 6789140491931134230550) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 127004935774371) (lf 138552155930629) (lf 127004935774371) (lf 127004935774371)) (node (lf 42336231399437) (lf 1135030265090670668) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805189808295) (lf 1044959921273897028) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162371) (lf 855775192826560544) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646727) (lf 3506491) (lf 1153018272770555942) (lf 1646727)) (node (lf 97318524510351) (lf 8486340038001930223660) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134467) (lf 16845135932) (lf 14430134467) (lf 14430134467)) (node (lf 16980484325) (lf 675618013457858574) (lf 16980484325) (lf 16980484325))) (node (node (lf 1543675923) (lf 3441009) (lf 999907975236206652) (lf 1543675923)) (node (lf 11511308765289750265880) (lf 9371909855430677545006) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9150593986187843141784) (lf 1022439171270885398) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056439) (lf 882795691481792532) (lf 2056439) (lf 2056439))) (node (node (lf 14966546583) (lf 117656804573238) (lf 14966546583) (lf 14966546583)) (node (lf 1630279) (lf 8486421110491804434490) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 1044959919260631078) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056315) (lf 1153022669743390742) (lf 2056315) (lf 2056315))) (node (node (lf 7046832169) (lf 138552827502678) (lf 7046832169) (lf 7046832169)) (node (lf 121509793800333) (lf 8855419057754612645974) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454227497) (lf 1022439175700070488) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244301) (lf 1044936275599491104) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3326231) (lf 1044943972181000224) (lf 1335429)) (node (lf 11611234467) (lf 1035953267681312868) (lf 11611234467) (lf 11611234467)) (node (lf 14966907023) (lf 1135032465053483098) (lf 14966907023) (lf 14966907023)) (node (lf 9150666052579048063176) (lf 1044912086343385100) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476770955) (lf 3342673) (lf 855780690384879664) (lf 11476770955)) (node (lf 11879702701) (lf 9150566939844758159404) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 1022399588314824718) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089199) (lf 7969786151448175050766) (lf 2089199) (lf 2089199))) (node (node (lf 14429642899) (lf 3441023) (lf 8117540274411494113342) (lf 14429642899)) (node (lf 34638576148527) (lf 981886979388424246) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810651) (lf 140752723329050) (lf 1810651) (lf 1810651)) (node (lf 2007269) (lf 118753161871380) (lf 2007269) (lf 2007269))) (node (node (lf 2617548835) (lf 1008908580038639674) (lf 2617548835) (lf 2617548835)) (node (lf 7047028805) (lf 9150593969139103825978) (lf 7047028805) (lf 7047028805)) (node (lf 811043) (lf 1022431476971077688) (lf 811043) (lf 811043)) (node (lf 141304358953183) (lf 8560289131788860375062) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 565253) (lf 3309863) (lf 6789194542823244169252) (lf 565253)) (node (lf 90673421238059478307651620) (lf 138554572316784) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716473473078755344) (lf 9150621011627589025888) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 614443) (lf 738667308729532428) (lf 614443) (lf 614443))) (node (node (lf 1171471) (lf 3162463) (lf 1153043562209460272) (lf 1171471)) (node (lf 483379) (lf 9371981911925203976236) (lf 483379) (lf 483379)) (node (lf 135804116066455) (lf 124804636262420) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507057856689) (lf 1153035863346249742) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118759605084310) (lf 1080958476085460999) (lf 8560280156475442823248) (lf 118759605084310)) (node (lf 17248542897) (lf 1080981565829988406) (lf 17248542897) (lf 17248542897)) (node (lf 69825364451415) (lf 127558583386144) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114783959) (lf 990910671452045332) (lf 17114783959) (lf 17114783959))) (node (node (lf 8412490009117514285188) (lf 963882479369502796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107521091) (lf 9372062984415078187066) (lf 6107521091) (lf 6107521091)) (node (lf 9003074085041039229092) (lf 120952923586620) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 17249067233) (lf 8117540254620284813338) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 598023) (lf 3473717) (lf 140748494700580) (lf 598023)) (node (lf 34637904994343) (lf 1135002775152082988) (lf 34637904994343) (lf 34637904994343)) (node (lf 132506252353681) (lf 9372063007504822370404) (lf 132506252353681) (lf 132506252353681)) (node (lf 9224444023323630321834) (lf 8560289126291302236172) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957261) (lf 3228009) (lf 8191327247407931654200) (lf 5435957261)) (node (lf 34638441930775) (lf 8043618181331607306286) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711885015) (lf 17181728788) (lf 16711885015) (lf 16711885015)) (node (lf 958547) (lf 4026794004) (lf 958547) (lf 958547))) (node (node (lf 14698111123) (lf 1026916381478387758) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 1080990361923141686) (lf 1613893) (lf 1613893)) (node (lf 2089183) (lf 1022435873675477028) (lf 2089183) (lf 2089183)) (node (lf 136905641238745) (lf 8191093041535610290198) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1035920284480454790) (lf 1144026464598868044) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51132458639373) (lf 9150611993433217990732) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076843046387410583718) (lf 1022435875957178438) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3416479) (lf 1044926379994693664) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646725) (lf 3547567) (lf 140748628918310) (lf 1646725)) (node (lf 131403519221903) (lf 9371783753541599313964) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832836819) (lf 1022401787203895308) (lf 14832836819) (lf 14832836819)) (node (lf 16980484269) (lf 6125012664882062114830) (lf 16980484269) (lf 16980484269))) (node (node (lf 5570256915) (lf 3391859) (lf 999913472794427452) (lf 5570256915)) (node (lf 1531963) (lf 9371927869829187059758) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 1022407285701640218) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056419) (lf 1044925280483049492) (lf 2056419) (lf 2056419))) (node (node (lf 12819030159) (lf 125353251864630) (lf 12819030159) (lf 12819030159)) (node (lf 12027736550504451858438) (lf 9371864826031473524794) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 141302345490653) (lf 96763667513392) (lf 141302345490653) (lf 141302345490653)) (node (lf 2072827) (lf 990874387568099350) (lf 2072827) (lf 2072827))) (node (node (lf 12416524455) (lf 138553095569413) (lf 12416524455) (lf 12416524455)) (node (lf 8117504253868195217548) (lf 9371954913417183887446) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642281) (lf 1044959922884509788) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211535) (lf 118753161871392) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 891817184522125344) (lf 90119)) (node (lf 12416589993) (lf 1026943867054456837) (lf 12416589993) (lf 12416589993)) (node (lf 14027415751) (lf 1135039061854912598) (lf 14027415751) (lf 14027415751)) (node (lf 136904835916005) (lf 639588115048153100) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1646745) (lf 3162439) (lf 8560145025396877279270) (lf 1646745)) (node (lf 8781442908838841073806) (lf 9150503889449974857772) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443449541) (lf 1022418279878557708) (lf 16443449541) (lf 16443449541)) (node (lf 7584210991) (lf 936826793187606542) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 3375481) (lf 999920069864292412) (lf 14161240211)) (node (lf 94905178124557991190806554) (lf 1135032462100693038) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825607806998102042) (lf 84669039607834) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1728691) (lf 140748628738068) (lf 1728691) (lf 1728691))) (node (node (lf 122056126677134) (lf 131950455947318) (lf 122056126677134) (lf 122056126677134)) (node (lf 15503777987) (lf 9371909862027747311674) (lf 15503777987) (lf 15503777987)) (node (lf 141302345474257) (lf 1022435874480783408) (lf 141302345474257) (lf 141302345474257)) (node (lf 1153060609606975724) (lf 1153025968278323222) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597575) (lf 3211553) (lf 1044949469739221024) (lf 1597575)) (node (lf 11745452171) (lf 138553767026788) (lf 11745452171) (lf 11745452171)) (node (lf 1071978771065159822) (lf 1135039062123348058) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9150666052578913616040) (lf 8191029985643268849676) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7453250302387237781643) (lf 3178841) (lf 1153025970023153712) (lf 7453250302387237781643)) (node (lf 16174686383) (lf 9150593961442522431532) (lf 16174686383) (lf 16174686383)) (node (lf 103367511405016791359471638) (lf 1022418280012775438) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13577312605488510992464) (lf 936826793187835918) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410071) (lf 126452897726469) (lf 1153049060707205182) (lf 3825410071)) (node (lf 12819325103) (lf 1116994970222805046) (lf 12819325103) (lf 12819325103)) (node (lf 1843421) (lf 6644269088) (lf 1843421) (lf 1843421)) (node (lf 8121147447) (lf 972881979022753812) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476983971) (lf 1035930177937129530) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 9150611983537613340730) (lf 14027399367) (lf 14027399367)) (node (lf 1876069) (lf 140749837197368) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106334) (lf 8191093043734633545754) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 122887) (lf 3408175) (lf 828752495416639524) (lf 122887)) (node (lf 97318390243469) (lf 138555109187704) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948557) (lf 1135043460572577888) (lf 16174948557) (lf 16174948557)) (node (lf 1941707) (lf 1153018271025725452) (lf 1941707) (lf 1941707))) (node (node (lf 1187983) (lf 3514795) (lf 1044936275599523896) (lf 1187983)) (node (lf 102266595197074) (lf 9372062976718496792620) (lf 102266595197074) (lf 102266595197074)) (node (lf 9076798002144061472918) (lf 124806918242324) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303419314353) (lf 1153049057485979662) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1270064574753816586) (lf 1144008872278605868) (lf 8560280160873489334360) (lf 1270064574753816586)) (node (lf 17181425840) (lf 1117012562409111606) (lf 17181425840) (lf 17181425840)) (node (lf 15101321431) (lf 747687706351681572) (lf 15101321431) (lf 15101321431)) (node (lf 13872496543863466164312) (lf 882787994900365334) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 30239724216359) (lf 1026932871938015239) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758980235) (lf 1135024767532449868) (lf 13758980235) (lf 13758980235)) (node (lf 57731273252903) (lf 17181728828) (lf 57731273252903) (lf 57731273252903)) (node (lf 17249050865) (lf 882795691481792544) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 598041) (lf 3522871) (lf 8117504231320823922724) (lf 598041)) (node (lf 34637770711055) (lf 1080958476085542956) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586627) (lf 1135043460975231078) (lf 6107586627) (lf 6107586627)) (node (lf 7315693645) (lf 936826793187508238) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456911) (lf 3441003) (lf 1153049060304551992) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 9150422825756193669166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043033) (lf 1022418280549646358) (lf 136903762043033) (lf 136903762043033)) (node (lf 679987) (lf 120952453333012) (lf 679987) (lf 679987))) (node (node (lf 1261708) (lf 138550143131694) (lf 1261708) (lf 1261708)) (node (lf 125907840311491) (lf 1144046255204073526) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018385) (lf 1022418281623388198) (lf 53332690018385) (lf 53332690018385)) (node (lf 136904835801273) (lf 8191147084731138834454) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3288670247) (lf 1026938371845161046) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082885) (lf 1135033563625603148) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642343) (lf 140754334302278) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211529) (lf 990888681219162144) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286731) (lf 3293461) (lf 999903577189629984) (lf 286731)) (node (lf 3154485291) (lf 1117015861816655968) (lf 3154485291) (lf 3154485291)) (node (lf 16040730823) (lf 8412724223781565628506) (lf 16040730823) (lf 16040730823)) (node (lf 136905372803301) (lf 675616911396077580) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1006739467) (lf 3293511) (lf 8560226090190170095654) (lf 1006739467)) (node (lf 1450033) (lf 8265105209906579554348) (lf 1450033) (lf 1450033)) (node (lf 134154915823812) (lf 1022431474018287628) (lf 134154915823812) (lf 134154915823812)) (node (lf 16175194343) (lf 7305649321597894688782) (lf 16175194343) (lf 16175194343))) (node (node (lf 47832447000599) (lf 3473785) (lf 140753058463804) (lf 47832447000599)) (node (lf 1126004372998078634) (lf 9371981913024715604014) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224362949183415074970) (lf 1022431474957811738) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 991349) (lf 936849882931986452) (lf 991349) (lf 991349))) (node (node (lf 999903581216882830) (lf 16912539702) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1646665) (lf 8855419042361449857082) (lf 1646665) (lf 1646665)) (node (lf 1153045214564942040) (lf 140749300326448) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2089087) (lf 8117504223624242528278) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3326241) (lf 1044953867785797664) (lf 1335443)) (node (lf 1417261) (lf 1080990363466727526) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1144052858447970394) (lf 53331750395977) (lf 53331750395977)) (node (lf 892971) (lf 882782497342226444) (lf 892971) (lf 892971))) (node (node (lf 9887797121270329483268) (lf 3342681) (lf 8117504237917893689392) (lf 9887797121270329483268)) (node (lf 16174686381) (lf 8855464070661142249516) (lf 16174686381) (lf 16174686381)) (node (lf 122610110881991) (lf 1022431474152505358) (lf 122610110881991) (lf 122610110881991)) (node (lf 13577312604388730732592) (lf 8117423154432903200782) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5972893717) (lf 918828887084204039) (lf 8560226107782356140102) (lf 5972893717)) (node (lf 17114325167) (lf 981896874993221686) (lf 17114325167) (lf 17114325167)) (node (lf 1810637) (lf 124807857881120) (lf 1810637) (lf 1810637)) (node (lf 7986798679) (lf 972885277557686292) (lf 7986798679) (lf 7986798679))) (node (node (lf 1351717) (lf 1116994971095728186) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 9150620990736868098106) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076771388835266596) (lf 107758783856700) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 9408965512754617893054) (lf 7010555466210603302938) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1171591) (lf 3178801) (lf 8117396144929766834212) (lf 1171591)) (node (lf 792728653582860428) (lf 139654889250942) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16175079633) (lf 9150621013826612281444) (lf 16175079633) (lf 16175079633)) (node (lf 1958091) (lf 1153022669072302092) (lf 1958091) (lf 1958091))) (node (node (lf 1187857) (lf 3457381) (lf 1153030368606601272) (lf 1187857)) (node (lf 7852236857) (lf 1035923578652377134) (lf 7852236857) (lf 7852236857)) (node (lf 66526426882073) (lf 124807723646996) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445818464107210014896) (lf 936831191234035732) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1269899) (lf 918829990555516974) (lf 1153043565162250332) (lf 1269899)) (node (lf 4765294659) (lf 1117015860944044086) (lf 4765294659) (lf 4765294659)) (node (lf 17114603743) (lf 90166597746724) (lf 17114603743) (lf 17114603743)) (node (lf 13872496542763149099064) (lf 999881586956828694) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88859811084653856798556166) (lf 1117004866700378188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504387) (lf 8412724216084984234060) (lf 14698504387) (lf 14698504387)) (node (lf 131407277777063) (lf 1044959920871243838) (lf 131407277777063) (lf 131407277777063)) (node (lf 17249018081) (lf 1044925280483049504) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1187975) (lf 3391803) (lf 6789194543922755797030) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 8043618180232095678508) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728707) (lf 9372063014101892137072) (lf 1728707) (lf 1728707)) (node (lf 16980517101) (lf 675618011578810382) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027202705) (lf 3285391) (lf 140750239547452) (lf 14027202705)) (node (lf 3825655833) (lf 8043744282121173909550) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 1022431474689376278) (lf 16711885001) (lf 16711885001)) (node (lf 2007267) (lf 792723697592205332) (lf 2007267) (lf 2007267))) (node (node (lf 1802380) (lf 102263507337270) (lf 1802380) (lf 1802380)) (node (lf 15369576645) (lf 7896125300132025040954) (lf 15369576645) (lf 15369576645)) (node (lf 53332555800609) (lf 1022425978204897318) (lf 53332555800609) (lf 53332555800609)) (node (lf 9187586568371679461560) (lf 7969822184643240591382) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3825541157) (lf 1117010364258517078) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323589) (lf 1135043459230400588) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500754985) (lf 140751447810128) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326217) (lf 972878680487821344) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227927) (lf 936856480001851424) (lf 77978150488493595035746308)) (node (lf 3959775267) (lf 138553498591328) (lf 3959775267) (lf 3959775267)) (node (lf 14966939847) (lf 9371954915616207143002) (lf 14966939847) (lf 14966939847)) (node (lf 136904835899561) (lf 828739301008375820) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5033385995) (lf 3490125) (lf 7231952435987167510576) (lf 5033385995)) (node (lf 11215841098488869093392) (lf 8265123224305089069100) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106587159) (lf 1044959917515800588) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114718439) (lf 8117315068041846112270) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777044238889312262) (lf 3359103) (lf 8191291221909447508030) (lf 10256777044238889312262)) (node (lf 9224227823600260169882) (lf 1135043457217134638) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305051) (lf 1022439171539320858) (lf 15101305051) (lf 15101305051)) (node (lf 2040053) (lf 140749836845076) (lf 2040053) (lf 2040053))) (node (node (lf 158336117121040) (lf 963872583764852794) (lf 158336117121040) (lf 158336117121040)) (node (lf 7047028807) (lf 8412724206189379584058) (lf 7047028807) (lf 7047028807)) (node (lf 827491) (lf 124806918275128) (lf 827491) (lf 827491)) (node (lf 14093884496544365527102) (lf 8117540252421261557782) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 106501) (lf 3162407) (lf 140752253059104) (lf 106501)) (node (lf 26941055082509) (lf 1144040758250029158) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078755400) (lf 1135032465456136288) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 909355) (lf 1044912086343483404) (lf 909355) (lf 909355))) (node (node (lf 13758505101) (lf 3473755) (lf 1153040263674527792) (lf 13758505101)) (node (lf 8855234388183685070992) (lf 8855473077860397006892) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804250415255) (lf 1044959917650018318) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507191877809) (lf 1153030365788028942) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416393367) (lf 1026915279751708679) (lf 8560262142076933308496) (lf 12416393367)) (node (lf 17114325167) (lf 1117004865827602486) (lf 17114325167) (lf 17114325167)) (node (lf 53332690034775) (lf 138003473989664) (lf 53332690034775) (lf 53332690034775)) (node (lf 16712130791) (lf 999913472794427412) (lf 16712130791) (lf 16712130791))) (node (node (lf 125905692565667) (lf 138550947823623) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638143177) (lf 1135039059975864378) (lf 15638143177) (lf 15638143177)) (node (lf 128108474179749) (lf 114355853721660) (lf 128108474179749) (lf 128108474179749)) (node (lf 141304358969585) (lf 140747823611930) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 139271) (lf 3375413) (lf 882795691481989156) (lf 139271)) (node (lf 1062944631225090188) (lf 6862972516317008347180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353741) (lf 1135039062794436708) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056395) (lf 7969930265536739541004) (lf 2056395) (lf 2056395))) (node (node (lf 5435957263) (lf 3424615) (lf 8560226100085774745656) (lf 5435957263)) (node (lf 11363716797751540088852) (lf 1144009971319881774) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 12691900407449987383320) (lf 124809334456340) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 9445818463007429755056) (lf 999883785980035092) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12550627467) (lf 981880385338818606) (lf 12550627467) (lf 12550627467)) (node (lf 13624713411) (lf 1117018059967332406) (lf 13624713411) (lf 13624713411)) (node (lf 17114587351) (lf 1022424878559035428) (lf 17114587351) (lf 17114587351)) (node (lf 136905775325369) (lf 738672806287671318) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 127005338427555) (lf 138552156397644) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132727140421) (lf 9371954907919625748556) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870068535266394310) (lf 140752723673156) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195139) (lf 936839987327189024) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1187973) (lf 3522875) (lf 7674674288259443916838) (lf 1187973)) (node (lf 105015240155303) (lf 8855274919476792344620) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 1022395190134030348) (lf 14430134419) (lf 14430134419)) (node (lf 15906676941) (lf 7305586271203111387150) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 3457393) (lf 140750776483900) (lf 1812111379)) (node (lf 16711622825) (lf 8265123225404600696878) (lf 16711622825) (lf 16711622825)) (node (lf 52233044189211) (lf 1130525562327777302) (lf 52233044189211) (lf 52233044189211)) (node (lf 2023651) (lf 936838887815544852) (lf 2023651) (lf 2023651))) (node (node (lf 12819062927) (lf 119855693643830) (lf 12819062927) (lf 12819062927)) (node (lf 12027664485213765386246) (lf 8855355991966666555450) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 12986944728738600517664) (lf 140752723427366) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1040507) (lf 855766396733718550) (lf 1040507) (lf 1040507))) (node (node (lf 7046897705) (lf 1008926172224684122) (lf 7046897705) (lf 7046897705)) (node (lf 130305886822541) (lf 1135026967226826838) (lf 130305886822541) (lf 130305886822541)) (node (lf 66527500738633) (lf 1044959922616074328) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260685) (lf 140749836845088) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3162395) (lf 140750776483872) (lf 1597573)) (node (lf 12550774955) (lf 1080989263820882020) (lf 12550774955) (lf 12550774955)) (node (lf 16040648847) (lf 9371972930014716657754) (lf 16040648847) (lf 16040648847)) (node (lf 9150666052579048063144) (lf 140746883760140) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624254603) (lf 3359063) (lf 1044931877553012784) (lf 13624254603)) (node (lf 132503030849709) (lf 1135026964408254508) (lf 132503030849709) (lf 132503030849709)) (node (lf 47834326425623) (lf 124804099473422) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114718383) (lf 8117360104038119899150) (lf 17114718383) (lf 17114718383))) (node (node (lf 963853893275631750) (lf 3473791) (lf 8191327250706466537534) (lf 963853893275631750)) (node (lf 69823216705591) (lf 1008908577555300406) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853197) (lf 124805575901216) (lf 14832853197) (lf 14832853197)) (node (lf 2023543) (lf 120952453562388) (lf 2023543) (lf 2023543))) (node (node (lf 87650737709102135901454371) (lf 1008908580172857402) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5973352521) (lf 1135030263882711098) (lf 5973352521) (lf 5973352521)) (node (lf 1876195) (lf 1022435875017654328) (lf 1876195) (lf 1876195)) (node (lf 141304358953151) (lf 1153043560464629782) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1155205) (lf 3326247) (lf 792723698397610020) (lf 1155205)) (node (lf 90673421238057828838834188) (lf 138554572333168) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396716473473078722576) (lf 1135033564967780448) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 109412288176133264657432618) (lf 7674584201973245181964) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1215980696489771014) (lf 3318163) (lf 1153049059767681072) (lf 1215980696489771014)) (node (lf 3959873587) (lf 9150666019036560490540) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 15233974292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419347153) (lf 8117540248023215046670) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269787) (lf 1116987274514333740) (lf 1153042464845299792) (lf 1269787)) (node (lf 17248493745) (lf 1117010363385823286) (lf 17248493745) (lf 17248493745)) (node (lf 1576312652513886294) (lf 17180680224) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 16577781975) (lf 999917870841004052) (lf 16577781975) (lf 16577781975))) (node (node (lf 1026913085091496068) (lf 981896877879017548) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6107521035) (lf 1144052856300486714) (lf 6107521035) (lf 6107521035)) (node (lf 8707908163813707907236) (lf 122052435230780) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304224751857) (lf 792723697592205344) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 204817) (lf 3359031) (lf 8117423166527531106340) (lf 204817)) (node (lf 26941189316623) (lf 9371729710346070769708) (lf 26941189316623) (lf 26941189316623)) (node (lf 8855446076609772716176) (lf 1144052859119059044) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1941613) (lf 747675606019375118) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 3260777) (lf 1153040264211398712) (lf 3288604689)) (node (lf 31339772698647) (lf 8264979110216524578862) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 17181925396) (lf 14564384921) (lf 14564384921)) (node (lf 974947) (lf 104457765650452) (lf 974947) (lf 974947))) (node (node (lf 12550627467) (lf 1035923580867362862) (lf 12550627467) (lf 12550627467)) (node (lf 11953832472922519257092) (lf 138553900974134) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1843297) (lf 1044959919126413348) (lf 1843297) (lf 1843297)) (node (lf 136905641107641) (lf 7305658333195195957270) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1035923583082487942) (lf 981902375437156438) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100344827939109294114947140) (lf 1135032464113958988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870067985174806694) (lf 1022438074980466758) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3514795) (lf 140748628738080) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253521) (lf 3178821) (lf 7674701309857208188966) (lf 1253521)) (node (lf 96218744414351) (lf 7896125292435443646508) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564352197) (lf 124803965255692) (lf 14564352197) (lf 14564352197)) (node (lf 15906480301) (lf 6493947546356924235790) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 3424627) (lf 140751447654460) (lf 10403111059)) (node (lf 34638710399003) (lf 8855446057362144362542) (lf 34638710399003) (lf 34638710399003)) (node (lf 50033349713947) (lf 1022408385213284378) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056403) (lf 140748494503956) (lf 2056403) (lf 2056403))) (node (node (lf 14966513807) (lf 126452763508790) (lf 14966513807) (lf 14966513807)) (node (lf 12027736550504384708614) (lf 8043744288718243676218) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123710025179345) (lf 124806381404208) (lf 123710025179345) (lf 123710025179345)) (node (lf 2089211) (lf 999881586957058070) (lf 2089211) (lf 2089211))) (node (node (lf 15637749927) (lf 138553095921754) (lf 15637749927) (lf 15637749927)) (node (lf 8707800064226900869260) (lf 8486529212276024311894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108807751456828358694338600) (lf 1044959923018727518) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244303) (lf 120952453562400) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p31458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38146bc85c71bcd491e92686fd0dea19343769249248e183c36786cd0b761dac2de820701de010c0458025040e0abc0dd5247a49a1934923924b040e186c367524d8dea193437686190d9a0ecc3b4524ba492492c924864d0da6289451384530115492e5128a272465491e6d492471b9149266e482f91b52491e1668cdea48b1bd4376876902761daa921c7f312262052920c4530da51fae3f5810b11de20322e7c06b0b9e22b291dd23b0fd148fe1cf81330ae6135c220923d915648ee4828898a473013c1464a2b945228ac045523781d2022a91ac13b011548ce15a82b30115124e3be853122b1122e24586f109250d661ac8355091145b60a8916ca46321dc43e88baa45f1dec18f88c4a2af15e48ab88b0a3731e0428d91b8a3771df48dd51778efa1c6c8bb48a3921a228a30fc46d0c3d48b6077808aa45721f443b516190ca236647c88d88a9f153c8b051bf8ef60c7c8df52298716175a913c4630a6e14028f8c7b523e1489639486890f21488e32987030a1d48861e5865ca43f1bcc161848906ca00d290ec6a10cb9486e33787c70f0d45562238424a2a70f041fd43cf8762022a18ac78322a60c548aa82c3058a0f3a40fc911103d486641592178b9e01aa8a9c7830cb608a41159152a42b0814312486b917e21aa909c4630949484626c858ea41f19c4366520d8d0a1e42905c6950da54826474863ea40f1a443d352058ce60f2c8f052038d2a0a12900c73d0f4d0c4e3c18225064e0c4a8ffc2250cb947f60668426a3f70dc41fd51f98de61c1c24651f58cfe47d28fbc4cb091947d605c8254a3e7246445847978eee1e5a8f8c783231b1c6c8c64a2f8f0628ba8f7c6910f59231639687948fbf1f7c46251ed8d0a1cb43c851eb8f06054418951e98e3612328f3c46f08e200d28f2c783066a1eba263c7830629130626386f909811e4e34687770e5a0c8c3c951e38f060c4a8f0c6930cb9477e1e683c9006947763bb87290d121e4a2e6c5990b99476e2d0869907161cfc2ef51d989b216328ebc1ff03f216f28eac5a10b4a076a471d1650f211f8e3f188e30c7d22e63ef88b8916713b404543d1922a22ca1e7c3d1079e00d28e9c3c7078600d23eec7dd1165471e8e3891c8aa7168c2d2803488e711cc2a98510912b23e444a51d1a2b623c28e7c685239b1ddc3c951cb819a08941998288909b02f421247e18fc221328e4c849238f243446b51c5842a09b28e1c20f052609b28b1d1630c7d470631f88b711f223a28dfc2bf060146f610a82bf060d1e463bb8790a37714948dcc71b0f09212e47c884aa36f1ddc10a832104e61e648dac84b11f2247a434c2f500d621a42e7c8ef0fd509ee02985cf04f6076a8d9c04103f206840df51b180a607ec13b81d8a35f20240a5c913104d05260a5800d029146b606c819089631bec38384be895712ac2588708a357174c1d591a2a35306840de501d83f607e4128501ba352406c1cc9026a02b405480e8391203540561cb839d202946a61d0839d202d469e20b91a7071a10341aa83faa34f0e941d383faa347014c8d151a580a607f404551a383ba00cc1c651a18b421dfc39d8708a33b014c8ce519f83f2014c0d081dca33b077400e808aa337014c0fd81de910f244444351998efe1cd48cbc69f065e1ea28cac2f705f2022a8c9c3b50115464647f890d10e1461619490ec8a8b11b428b87810a8a46120b0c6a1085505760ae81610069462648c886ca2e71ddc15f872d060e45f43c95171a31615d28abc91911811f763ee891aa2a345442885107870a00d2876c78322d93df606682889d5319f412a43038eee0c8434682150f2e45f41814c618b2e1c44334917285830b046314b5d8f0214745ae451f8f02147c5ae4c218f060544194916c85831c6c160867d22e90b0663182c118422f8e29081530a1b1df42864b5d82a614362aa83cb0a190b066318531058121be2cf85ba85830b044378bac945f0c4418986f30c921e32437c15118c61df4194915706210b066328ab718c62f8c517891b0fba21bc29c8777145a08445ae83190636441c18083030306060415f82c102863ffc7548f7d01a6049408880bf102e24143ff4b5d98ca2adc5ae8be3063243b2517c5390efa1ddc8c48c610e421e5418d8a2f16ba2eb2517c777145e46428b5c13f02d52f8e6319171184214548b58be2a2e3144c3be815322e2144c3be864722b146460a88310a2d3054c8b4518f819a062a8c6c5310f11462e8ad88c0a3131c4c3be87c30f11461e3c084730aa246161e5850aa3071e042398551079614428c0c59f06e2170a8bfc52f02d945f648d917b922a21ba8bcc2bd060145de2988784a2eb1df4298878ca2e706cc2d7517188da143a187c783061d45be1d88624a2db087c189516b8a26318c3be871b0cf61e328abc7830de6455c5f1867b0a5a1e328b4c3cb08e614428b3c7770d1a083c3c991658c7e246c8b1c91511c945863bf87bd06621eb28afc2bf0609457616181dc96bb0c7c5ae515b9232245a8acc71b0f19455e3be8c650a720eec28a8779145e246c3ee88b311ca1414280813f0dc60ca4189820d044a087c5858ab70d1a19ac31f4a2f96ba1cb41618a2f0f2a1e4418d83230d022c2c11280cd051a0a240fd81dca2ab143c3838314a2a7143c8a8c47908f600d230fc51b0a15187630e80890c3d) (ReplayFast.packedGroup 6 0x20c40cf47ed9066067a035c7ef00d51f9e3f6806a8fcb1f9c03547db8fca01aa00bc7db002d1f663ec80168faf1f5c00b52a5835e16ba43bc87710fa248c3cc43018ef60c02183c77b060d0c163bd83048f331ddc3cc45058ef21412283c7790a0d14063bc85008a071de428145ad8b2e16b22d7c5970b5d0ac633982b08d231dfc34848d78b42235a944c44725114a1633892848eeb1df43ba516d8f0645b28f7c77f23dd486e3be921aa40f1dfc90352018efe480213dc1fb04f545663be9158a31b1df48c651d78b3e475a8e5c6a1239511ce3c08472a35307e48d451ab83fe46aa8cbc77f232d076602981d883bb014c0ee41e180a607821c6c05507191eae3bf87aa8f531dfc3d447ad8efe1eb23d3c77f0f4d1ebe3bf87ae83bf014c0ef41bd808206f28aec05322b90c5e3c183168a231e04288450b8f02142a287c7810a1d187e3c0861e8f131df43c441ad8b4a06b21adc5a306b5177e2d085de823f014408f40bb807e02ea2dec59f0b7917062cf85c08bbb16842ee45db8b42176a2ecc5a10bb1175e2d085d6837701040dd41c38082070a0dfc041037d070602081c086e7010c1b943118f060c422dfc59f0b7d170e2cf85c28f1b1df43c6478b8efa1e2a3c3c77d0f0d1e163be8784a50f010494345bb8cda16ea036c67300d9488e3c09222a3ab014c8ea51998f724662720c239046a39023eac7d5002d4a8e32a822b04521c2423bc47508ee00d2950c6550ca6029c2a9529f82de05ac04d80baa53b1a242e5529b8ef21dec5c952998c1e1da294bc669036608f294ac7790eee30ba914c7390d2616843059228a527165c2cc8c5085630ac49204eb19d62097c84452918e721c5c26e876ca51f1a343448b0ca51b40642d48fcc8ee711ac24747718ee21bac3b9528b879a032c05352898d260f0421344e789ce1302943c073004a06fa942c693088e1b4a920c69324814a0e8ad88c8a503166434587310396172a434c12d10d149d6021924ca3934724136526d8b2e232442b85ad05aa1784176876aa4a72174422c8f910894936275848aa2f308548bc52478366417291dc693089e1b4a8b4c4630a7a140a6a3c53d0f2123f6163870891571dec10a831d060121b61578258803b22ac2f080430b7628942cb801d00da250c33482a72332293c38881b30b5a232448c886d068e0c9c4c589b504220c648df48cf85aa076e46788f910b901b601f8041053e086c129401d9156182c036801d00f6259c0ed91691156182c518868b0bc2010c2dd8a250b2e0104388898b0e62072c15d8d470b96234c46a8919122a232447e85ad0dd2199c23089d70e2e14bc2485191919a24344215169808616ec51281b312860abc020803f04b137ee32886d291ff243423088fe9be746443744de783ca35d26b1c06b24ea02ba348c6910f5122ae38b88aa922f1a4c22786cc91d31a4c36748d78d1e1762455c7751156293c39a86910ed61b3c19c87a891571a4c366842d089e285445586f90e3e1cdc39c8a3113e61a2429d8791122e24644608043091e124426585130ae922ae3ba80430d261b34216844f088e1da426e89f31156132c4eb8a1511ae239e4ff846d0a3a124246bc7770776118c28a8501116322c448c88c10ae922ae50a85350a7214ec4ff916913e5211e34a82a70d9d16ee2cf87150c1e16ea3bac8ab007e01046b192470cb2211c3648253088e182c2f085970f021dfc3ba86ff0dea1e0c4eb866713fe293c4da8a3112860eec10887290d1218fc47388e9121a23e446b88b70b920dd422783bb142a145491389f30ab2239626e84be909b23e44674847915600fc0218d630c16178492387810efe1dd432b864d0f061b4c1ff828f0b2e27fc52789b51462275c3948689055e0a9c33383bb1286259c10883210c7e239c472890d122a235c4238dd904de0dd442647fb808e24443fd80be9bb31a242e44d79913623bc41547e9920a1fa40354cfb913a064c43d882e99bf48ec03548aba49a358c30d864d24da1b4c92392530c16169c38086fd0cb21a8c3a18df31a8603844558767056a022c273813919be00e46bc8de707260abc15381c319f6466c0d64d7999be00e4070838d00660d546ec8399054e33ee67d80491b5204c40ed8d7905be07a443448ab9be6350c07087431bf60e7c0998573087e226448288ab09ad49fe09b808a84ef09dc0ed527d914e204e4888812a4f3245447e86e8a4db358c92684530dea1bb4936876d0d9249e48ca47eb8fd601aa93dc19324af495c40b52799bf6364c37f86f50cb21934028804f00a6015467d8cbb1af20a1c6f384c504be12744a95277915220264898808a4eb49443f3527391562414938c829033549b6229926ca4df215445f8802a4db1d9c364861b09e2022c326804f0cb2014c14380511b52364c67d8cbb1af20b7c12f8948a4d703d408947f38322052e0a587f2a4d313cc933c45d011549961918ae8a4932ca49248b6ca4c72474431c90d10c54986388925f921a23fe47f86e890b3245442c525d920a22aa92dc82524b324443fd5257920a20a292ac8d910e5494e32b864d2489494648987f2a49f0c8c594524b863e49261908ad4a48b013c702c0550849358e923924d0dfa1bd432686ed0d9e1b343b59245040e03bc6b1808b234a01542ec92491465358e02080431c0a358c2d48dd8a493)) (q (ReplayFast.packedGroup 6 0x16f29dbc13703fa0bea9dac81302214ece01b80dd0fb54ec62d883ef06e54ebe06c8037009203d43f553ad841604ec3b382faa4e7192432d84008d630ed422f86bb0d6219720d8d27309a50196440880900d20194085801503620d8a214c8911039108e21184289f1701340248f8aa7571a5c3d753a98ae645323fcc87b0ff14e9e31293a5810a13d29d1c0ef08bd4e8603f84f4a73f0fcc22f40138222004c0e6539d8dd61be4246539b90f620429ccc0930ff54e5e1cb87e8a72b191c32d8250a72707bc01d8049024e485a9c8c4f50e2e1cdc384538f88fe121c384538d824603d4085938d017d4dc60729370a71b202c3ff538b820a1c229c4c0f502154e0607a9380a70f06940df47f181561fec3f845b58b6a06fa9c2c5b70c4d4e0e07b810aa70323ec9bfc8151012042a0e8c2df033a07429bdc08f26f51ff692887fca6fb19e432e82450b794dee05f87fd24a202b29bcd1cd22fa0c029bbc3cb0aaa14429acc47726b212fc883c11d220d4dd610081bea69b477c9a643cf80860f3a9b9d21700d620644488115002a0dda9b8c099017514a61e0852925e14dbe466874895df14e4577536d8e4a133429b84a2a6d7440c87c856b1ff94da63bc877718594d9e4188906a6cb03540698fe2a6c7024c05f536181c2035c742443d902e044221bc43700c610f29afc39f1bd94d7641a87e6a6b73f9c8598573215d4d6623b84c2a6af1bec38384c2a2d30e948b45355919a24729a9c24703794d4666d82d31abd4d3e297848ca3171e5c8c58578a69b1a6432e534b8d1a1e623fbc7f710194d1e90b9346a6931c843ca5347915a1352951d2a3061d4d163958794a6871b8431a8500a6830aec173533f8d321cfc1c585d6a67b0edc313533b83661c442d653398576497a99bc63d060d4cd63468796a667086c144533181b202ba997c1b305a94cb62168424a6571f7428253298d3a1eb2993d1df0cb94b9e38a92e68c7318e428053258f721eae39a87aaa647026401a53218e6e177a585c68d16154c7e14e8346a63b471c940531b8e7e176298cc73103964a048b0d16105c94c5e11591e2a62b17842ec5313817219fc10d829d04a9486690c8190a6230bb494841df83fa077a987c08306e54c3626c846b09194c2e1b28488a60711b498153098d3a1eba983c07f08bd4c1639e87aea6070f2c2855301865e1eba97fc6790b854bf610882bd06094bee33e878c99bf087c187443b99be10ea97cc8b912421e5297bc5330f194bd639f838b08d6136425f52e78e6e4b9a904c607241146e630f864723711e9e39d86970f4d4bce19392bca5e319fc05c8400a5df456c28092ed8c6a1e42973c6070bae1774320869b23ae4b9c0ec52eb89961d1a974c1a503750c560ac8314a5cf06842de52e58d2e1cec2ef85d703fe189a971c46b09114b86444888106c14b7e0ff81d8a5bb14c424452db87a2140296cc35f10f601aa96bc6750e321e1296ac70d0b554b4e4698906a5a314bc1fd52cfa062407c24e8f5286db19dc1b6886ea59b49e448d52cb844a0a32374c8b90dd14b261058620a58f1c342f28748a58b233445a52c385120a2c11181dca41319dc904485590aa0a62960cf87093a448295fc5290b294af6112830ea5770f2c236851d0a154ae60fb81e912054ade3eb87fca56b1c7443751fb8cee47ea959c4eb0ee10a9615282a101154ac61e5861ea55f14541dd88eea55b145493652ab865e1a7c3d6521f8cee487a954c5330cf61e2a953c4af09e94a7633d85330f0949b61dd8500a4d71cf42ab915ea4d308040e1523f84121882156c2ad0552022a913c3bb0a09487e38e920986e221ba8e1c7e710aa0a6a8dec4cd0e8d46de10a8306a34f082431251798e6a457a8b9c8a30945108e3278422a2d30d541c6515f8d3a1e9a8a8c5e50e8d3766388926c9ac70b1490f4919806e358a48ac45b24d1244e3c091509223038491f490d8d1a46da485c055234d241618f91729207166494e49018ef645e247dc04924d523e62cc8dd890db19cc436427780a609da47bc77722d123be3bc922691db1a1c8e148df863a46f2462c777118916ae2cb85aa8b9316642e441b5807606d21b0c03d06c10d7e01e835e86c700f41b140ab806e02aa056c037015902be01b80ae822b012408a41138092044a08bc049022d044602481108183011c06040bf808e02fa061c0470185073e02581ce83a3012c0e841cd80960732085c039021523763bd915e86f301341bc437b809a0dea1bbc04d06ed0dfe026837e86fb01341be47958eee1e522e5c5990b95232e48a88ca9063246441848d39232234a44fc919113d217e48c885e8fb323bc3ec483b91de20ea3fbc8ef0fed231e47788de90a723bc429480191de200244dc8ef11352236477888c9117241446e4883920a220a41cc9051071205e482881690172414405487d920a222a3f6c87d0fd9219e43e8866914b231c4524897918e225a475c8f92411067e47c819e91c323e447b48cd921a242a42dc90d10b5221648688cc90f721ec44248af90f622ba44ec87b1139224643d8890917f22fc4704855917e215241ec8bf107920d645f88348faf244c3eb488192262202410c91310411f5648887d4917b244445e4879922221e241bc911106d1ba648186e890672404374483191f61ba231fc8ed0c7d1fbe475863e833f) (ReplayFast.packedGroup 6 0x4e669cc8824a9df15c467d54ed8752022aa25d44b279953ae0269404a9d3227421c54e7912201aaa72d1e709191d661ce921884b31d643a88804849f093c3248258a9c701343f554e186c621fc4438376885310a41bd54df8b6e06faa6ec5730331536e0b28108a13b0cec84e549386f6524c1b154d98ba60772a6bc34f06ed535638e81bea9a706eca1481bea76b4ed40c8481f903e051aa68c091015952d609594b4a99f1cf42ab9308a99b0e4c1bb54cb8416022a9bfc51d10d711b428742f5824e07dc08882f510d6206a6eac12326fe3752a64c0d126f5531e323842aa98b023c06880bea71b023c068938ca987183ca60c66d0d9d52fe07a94bd821652ee4048827032152e609d91a4a96f209c0cd54b581ea520aa59c7ff26c552c602693968037006c011808aa95f069416340198032008404554ad80924862a55c35706e552a639c87370719529e1058622a94b45a4a51c6990bb11ac6102804301da0fc4a4f8027005a0d5c04580bb09da0914358538382564e0a04ec09d013e1972a50c0390336209c414880900131fa4004810aa93f16dc1b9549d84ce0302a12c1f928491fae01c87eaa9370d3c2e38378a933149438d8788a92f102c20a865ca92b0ecc2c4845ea927220444454918cda245a13ec419083e197213ac27504fa1972a47c49d0225523604280870ba618929c2c3b1270949ee09280f924f6044293bc12f021649dc269548b8416080c2de548988d6137438b848ea703048c9c05487911a485c0028376a90b037ca025483832646bc085519381de464aa40c093018151fe24e8cf8919716b446588d4a8fb1a94a22547b9bee15a46ff40a18142154aa3ccd110ae6343aa3bc05101fe51d60a785529997332c6a68d9705a6331a657c0d3195d518e3528d30a2eb19f437791749bab03d40884be58bc62f926e9cdd31baa0e646f64de7a8c6379c6af5473826604ac66a54718caa16842d2901d03b951be406810aa8db010401f8256a8d70364a34c09101554dd62cf85a526e9332ea348ccb05963302a34c2cd05a23542a33cd6b059a330aa32c587273d518e0f881eb1a89374e1d0839d1ba5518606c80e1191d517e3258653084151766f685731bed516e46886a8a8b3515c6c681e71ae9515e0fa81eb1ac950f61d4943c9beb37d46f485691bd537d62b9856b1be9515666a857319a54f9633093e4a4fb044c93e84d2a8a7034490b5451a4b203020a5c14b03254ed69da8824a89f167c2d2942aa89b512c61885f11875512e2f285e7186534b62d48d2ca89304940895447809a0124676544581be470aa21c0c7084d51062cf85a5040a06faa1fc8bf0fcd50f62d085a3095e0e326fccdf91be215cc6a0543b87da50e61d6837285570aac10586cea86f0eb407683f108bd50c63eb8850a73f03b49cf542d874e10aaa15c203037d3b1609581eb275d32ee38885a905a92e266f08df5093a33d23c6c7190f192e06342872123992dfe29e85391701231e5bf853b171112e602484b91cf5173e2e784d28ebf19043248288897332ec65c804d00963adc74c84b90ba61754a1888c70ed21dac25a875e918f32e465d804b1d32013475b84b90baa50c440288c728663b02463d42d0b4e012c74c93b71d4a32e465d804d1d6e12e42ea9431100a174c76385c500ba016c3a285ff118e22b4a158ec5023d50b6025942d1d3150d60d482c6a863012c74c87170e3a50b69db91b31d4a50b474a542fa3665094a14c67910dd12e60258e99009a3adc65d8cb92862077401781a9285e12e4a14811ea85f012c74c919f1d2a1c5c9db942ea86704e425a811ea863012c74c919f1d2a012c74c81fd285f3a94a16c2d11cd93b1602c805d02723a347608ec509ad50ae0268eb700b2017424a84b509aa3b0225cc4b9097a1c22a14c087010a468aa13c1fd03b93b160268eb70ae615a475e840d1d8950960d081baa6db118c9b65423858608a418752df8bbe4b7c2eb54218b860814437541f8cfe095a9edc70d27b5507607580ef07fd506e1a286cb0681505e3dd9416a833118c2835417865647baa0ac2af0d9d504e39691cca823080c0e1540f891e0fd424646d79002208a36ac6d70c821b523d4c7b90f51503634e855d23c9502e15d87331061502646886a6a80f0e2c39f84be9a8f1cac6a354058fd249c2a01c5f10e8d50062969158a53b1c5c3e1929ca7ff48ac49191cca3031c748c053fda7b216b29fdd3d90e8d4fe642c8908a7ef1d24468c8cd11e913962728592906723ac41945ab8b560f7c44b88d0a7eb08140e153f3857620c29f8c3b106e54fbe342866308621a9a9f6c21106014fae14786a8a7d3178490f53e7834207629f2c6850e4217c49e791cca7ab4f5448f53e3919623ca9b7d36f12394f862f893df8b5a4f643a453dd88d613d29edc5f10b554f664658908a7af19dc1fd840310de03b430b861501154f5647086a8a7a71be43b753d1a3a21e42952c35d25494f3e8e886a6a79b0b0461d53cba502072c9e4c8db10ce0baa3aec45f01d210aa3aac10102061d743aa8708a78f099c0e653c581a606423afc1370ebe1d5c9e1c11f100b040c0808708880b224440243fd8446075c34d828487f3101432383fc87d70fe41f5865c99f7038467d8438a7830b0c11484c6a77f171c0e753bd805600cc1b980bb0e3a4eee0db93b98cf2))) (q (q (ReplayFast.packedGroup 6 0x246c8bd93ecac0720940cc56018c0a1b3aaffc2af068d57f62aa918ea4af0a9c1414117a4ae045a8b9d173123957ee336886e86cf0d9c1ad55f98ce60952afbc6890b994a9620192a510d930c62f88c30abeb198447555f383f60adaaf8c21b244157be0d28708abdb1cf438455eb835e0b52af4d33f17f5579e1c5873f0d324b7aaf2c605267d578e0668282abc3072c2e64639a4be0f4431c55df8d26577622386d0ab471dec8bd95a2abb7496406152238d1a473223cd22308f2143aaecd15b170156f6066818ca38f471c2e65549817a09ca8ffc6952a911a7e3bf869f23fd568eade9278a3cb1814368447b8e7a156c8f2447988f211ecad1865cabaf111c1e083feabab111cae9c3c125e142b62b890ac866f0cdcae8c55d26110e261c492deab9f2abc2f28ab6a7e71c9c9f955cd8d2e175aae5c42d08455676ace8112a6031cf434f9300ab9315749d553018ab64c02ae3c0430082170aae2c33522d9570e44a83deab834dc40b355bf8ca61c22abbc54d2aed56f631d86e5060156ee216858cab7300fc0b455b787425012adac7152abd4f4e37893d2ab671a842135577888a55daad8c7370bad56be33b87f8907720ec41555ad80a601542ef41cd839a20ec40c55878d06561aad5c1cb11d956a634185e70e46172aad3d25b032556962f387230e9123f6018803311f9568e11382230069568606280f0ab3f1c8c2e45273817249cc8fa559d8fb22062910c6a124414f8e9f186a6ab370434264545b8cc217c4a2d9546a62b212c470826d0d52071498a5599883a0a32acbc679036e0942acac6470cb6095a0d6c22303ae06b2ac9c041007e093aac8c1c50bb1563e331866117bd563605b83f8a6731c9c99c48d78e7e235aac5c0eb0175562605c816ea5a7072c96955878bce1aa2ac2c22523c5560e6368c570bca318aac0c5f118cd55fe1f483f70cb954862cc873103965482abec1af05ad55ee39c84c2a7c319849f0557990be241aabbc3c123f955d6320864f07f555ce34386a8aae3181cab7c7370bb155b60b780eb253d53a6a74806aaad717840d785bc871301541c48034aad3178c63548d391a623c2ab3c5e718a55596028804f0319558e0a88310a5a71c8c34185e70b964b4c3a455618a9a463aaafc5c3284206ea8fec6a123f955761128333062d4b6e6a384630a7a4b6c48d555b8fc623c2aacc2af2aaf19cc3695555842a0afcaa9c1cb05ca09b44258864aaa3213447085ad046a1aa2aa7c5e10d5155360638422812f0afc10a891b012e45ec183553fa6de2e028e4c1cb239254fa9eac6850cc22e042f893d4a2c3072c8b085e52501552e34a821b053e19cc14291b304a1552610d86730cb914a62228528aa8f1c442f8953aa7ef4fdc35455458cd21c442f8953b27b24ceaaa1c5f12a81232e33085e3119654faaa0c3232a764d545c0526788b6499aa9fc5e3250154f61968346a7db0af418c93ec812f247c48e88eb10c6497c04b82e501fa13fc1a981c90fb2208c0a34343851e0bb41a1553b85e21c9c3a454a1825652829ebc71527ad4e462d09390a69b16849a653598ab24d62951c7832545358e3838d62aa671ddca994115872a0452358c3b30d61521e0269486a8e3190ca3854838256520a9bec59f26f94ffe39693feaa230e8ca88537b81a24dea5bfc5652969231e5bf88c6a75f04949d753c582624f129d3c3b7274d4f2e39893caaa6b0afca9a54138d0a504aa9cc0d7017d526e1ce949aa91f04a4a4742ab8ce60aaaa95c12b02154efe0f593beaa47152427252c78e464b1a0cfc59d033d1fb62ce87ecaa0f1ceca9554df8272548aa6cc20529bd4ec61da93b0a93f0eb4a8345b5840a16d29c2c205270951461d8949ea80307fca6c53db8cc24f6a9a9c20126a54d9606b9364a6c3038c9b052b98e524ae2904c7152411240e394890291f7048c47d48f98e5223e213bc1fb04ed237e3bd88dea377035414c9451109d1f163e291baa7cf07e49f344b9808e12e29d5c73b27551dd633d94008c8b19143ba51a9808246a2a9bc6a1019a0a329ffc31f27fe46faa9ac211063e0c02a99c59922ca4772903c735240d54c6290878caa5f14143ee8798aa5b0544189552b8ab64eaaa94cb65176e0c745895235840e48d2a93c373005a02eaa92c2010375548e25b811eaa4349e443082e4a6e71c742e04115809a12749b994870006206408a551f805e047aa8ec04902521fa2a8dc1eb0b5206740da47f98e2a16f2260c55909810d860348061015e1fe41b055198d261b443238426aa2f138c26055158d421092a89c0f7025e042aa88c1f7026a1fa2a87c6730da1002e01e88830fd2002c1af550d8ca2196c21547fd84be023ca7a87fd01811fee0c99483104a00343fd537b87ba4dea972d2e50c39542e320865104a1464e429882a814b08248c940a3814a028c32e550987da05baa83c3ef0b720dcaa82c03303791a4639e8690a40f1edc903415582ae05542a955038de21be43b651bb8cde46ea9d0d259102602fc00681108517020c9d0428385161944141426f8d0e09ba3c6c6750f1954060db81ac878b0f145ea54ff842a24126eac0f51ba953f60919388a9f71eec34854f98cda16f2a7bc22f03814e2e079810a820f041c9c554f5811e53d28c0c677230153d606880ac848b091432e54f3807a0e6490b54f18326) (ReplayFast.packedGroup 6 0x149c22d871d0cda2a6cae3891b22f6296c157834b02d605bc09f80b1060e08341288933036e01c427694e494b70c7c268845b0e4e2a6c48d917b0e3a19b4ae385270fa245acb3e920b08ae59ea499d48b05f5116e3e8965108b5142e2f0965488b7142c29387d109a22bfc48e891b22f624cc15795932bfe0d2ca85845a92670c7c39382bf0ef62accb3e85970e1a497c23184f909fa2a4c2a4914e8a171f442689651045e149c18f8aff123645ec8b5967c88bb497c27f8c10878b134418f872708ba2a9460a8aa90ce6296c48e88cd078a1c7428e846d0e4e0bc438791f6878b134422e8aa5182a1474393831f155219cc52d891f109a0abc2368781186e0f14581821b262609445ea81af2cee17945428c3e878b165c10a89330a16199c1e24a5b8f0247749118c3f14b62c0a552c4d10fa22f443368545154a2a7a5e8c7d109a20c7c39382bf0ef62f4448e8863119a151460e8a9f0b2e1c34157925f06960bb417282e7258e1d2c3a481c51846125c2f088d717ed30ce1b9849088bb1344393821108ba30cc60a91678a3a5982619c211063e0afc54d891b22f60c1c5fcc13f17eb149c0b54a9b8fa219b48e68a9b054e48ea22ec4d1063e11746078c3688bb084418f82bf0a4e2f4448d917b08b92f4629387d115ff48bc29a844f0b212a96157923a9537524494745938fa2164a542c5a12441296e2d095f09267085460883b90a15143e8b394ff123a13fc92f44d1863e1c9c15f877b1536143c3428b81123e2474490884d11c21f7c3ba871b0a62124c3c6865f0cfa2a1452d8539154a24cc54189370862145435386ab0aea13442bc4aa59702246c8bd964494b71dec15f87270a1e0c7c5c0891d123e213438d8531150a124c33e878d2932296c5514a85919a2fd252dc531063e143c5c0891b22f60afcb2244d18bfa17ec06f84d08a1f0c7c8c687750a62124c3e3878d0cfa143c5ed8c0f1509143e54d850f0a7248bc48d917b07a224744668863123e124c33e865f0a621e348c687c7063e0afc1dd92ad0dc630449f68a5a8a1f124c33e865f0a621e348c687c729321dd454d831f0e4e0afc3bd8c33154a2f442cb870d04220eec8b38aff08ba48acb14892317f2597c2874c118ef61a3410a88ea981f1c3415f82f103664fb418c964310e12a6e5f1831f0e4e0afc3bd8a9b1702247c48e884d119a1c6c29884930f1a19f4b418bf58b2e1c3447fc8ff27b52be633a84929537303c5f1831f0e4e463424987c70cfa2a6cb02855f063e1e3c91791dd244614ec1608af92cbe2fd2607cbe3063e30443428b81123e246c8bd8531092652643c6865f0cfa303caa88a96981f303c3e4852b0f1619f4b41d625153130465f1918d29321f1c60844d189a24862b40c70f2a75567639382e505ce1d2c0e481292b39573e37184ff15231dec108866511d5296e52d8aaf0e1a1c9c178953b0e960b942f095cf099a0714b2a8a90aaa31c34aa89534a7b74f6ca01835d09961222a01c70d280552663e49498acff113c2a68590abd31814af45645842211768b5830688b7116c0bd816a88b716442c7845b08ba04ec0458051009e25a4b228186aa5f014408d92668c7b0c1c31b863d2a5d59f615f830711be084452e52118a4e4842b3dd20b08ba4a7a2fbc5f706bd59e61ae8490acef1c3433385acaceb1c6c90d567384360942b38c6a12cc94cce066832d053a1a8499941b5833a06d2b37c4cd0ae959b61d187e8ac630cb4b188bfaacd7086c34a829f050952463029490acd348ac49188751172118c29e87990c6a141ab14d22b124621c4231853d2c52497ab33c5392559592623584d92c9159960668286acc711aca03566188da0f2c2854835829a00d20dac83d106a073c96381b4acbf0cb4b1851f7a3ee1d2ab2ec38b0991596e33787c7108d5966108868527fd595e323864f0d9d595639f869b0bb1594e040807f05f554f612082490cb9548e14e953c8b270abc2c945db8d1e176a2c9c673247513862a495230b2613849195651854e54f2a7fc68d29fd593e1ba95cb0d55558609f9560ac9b053c064818aab771d1c35384cb2b75592e1969560ac931cfc261534185e24d02ac8c73f2b21591e33986ceac031a3cb004d3f832e34fab22c13f11bd55462f89550ac87216c16a45218e324bda18ac521062911ee8f1865108f547062cc868b23814bde33d92f6ac8301fc15b563f870a0d6ab1ec051009e0612911c3232445065e0a08143032d5896b028b808a1f2e048ee8c3a8a170c7c15f850b0a1e14d409f96250f2958ee290960aac7308449ff550b8406542c15556378f8e19bc15386950d9e0334b1656318ab20334b1856358102031496141978fb220ac0cac19500be065ab19c15326ed58c6350933f07160584a86842307820a241da82a7274549562f388df24aa4a02b17c695108e58b614181ff258558063369600ac57054c8c156298c621e62b13d22f0c722474318925ea7f717c49fd93daac4b45f41835623839656a2b10c7212419587e47b87dd1a8d58763428d468c731de43c8891d0c72246ab0dc5a10c3a380a8c8d191252d58661908b80a4170a9c9055617857a1c849bcc3210d1a08549bc45038fba140ab0ac13f02d9584e92f88b50a01584606686a123fa583e32d8288ac1b15640c4560b8cde1f1c3c55609860a581e8c488c8ac0b)) (q (ReplayFast.packedGroup 6 0x18f496348cf8cd24cec0d988ceaaf314c4aa8c67d22b154ee302921eaa1719a42f2933b27b24b1aa83c12b0fd553962f28c58a9b3192414654918e765732a45c13f02cd50a6157950aa7cb1a742a7536786322b221c3c38725bd4cde3dd91eea64f013402484a6a62719d4ae352eb8c0a16fa93ec0cd02c1488e34186a6a3ef0cc4a83518f8662533a8b3c32d2bc522ae15f88aa9577165c9b394029537054c0c34a5b842a0c024ecc73f2cb924ceabc82e49037310c29c8c268c7b4f64b3b45f7853e543a285c35506e513468bd83d115350f1638e942881f7202ca7e4017863e1c9c26880fb0abe0f1400b922f23ba4bac29c853b1846597c5fb445d8d26109200bc017063e58120dac6e3255903f61968559231d005e48d917b078a005c07d84d1063e0afc54f853901fa59f409f8143028206d44998a88836b2474431891b07a2233442d92af255a1b7423381b481fb005c26883c5153e247418f8727057e1dec07e8ab30b2e1c3492f846315260bc438688cd10c61c9c96382e50e922aec0e2850a81fb247446680fd243e1784b4040fd802e134407d83c5153e14e415f8727063e2474431891b22f60f44466885b1512145495792ad0c7a1b7407e846708b90f1639383c50422459a27cc4310cc61aaa1e2c4d1002e0f1439384f914b90f160a9832d2bf9085e34286a6812f198c54440178e1e005c07d84d10e4e4ccc10b809709a21c9c07d8217123a2334a9d85e110c60c7c15f82f105ca07143a584cd078a13e610a9166878b0bc45838af32a8e4b1c1e24217a45e488c29d962b15e5025e00b891d0e4e0bc428e846d0e3a085a00bc70f01f6134418f8727057e4ccc975891d10c6233400b8afb05e254ec172874b0bc2072c26680971845005e39384d101f64ccc975891b22f62474466886310b6005c117831f057e1dec29c863d2c4e050c0a0846708c606d222ec14303690f1658988d7161906d63938aff05e254ec17382e50e9604a408981eb10362054404810b05ae00ecace81b4812f4cfc5fb401788ba03ec26887270a26005c04b933325d62474466871d0e4e0bc43a584cd17ee11ac10bc8cd23ed025e28980fb09a214e428a922f123a233404b8a5b15d9025e4ed86790e3a571c393821b053a095412880b1036e0bc48f391f6802f134422e80fb063e1c9c3bd801713fa280460e8bcd0b2e199c10b92eb15f61a341788096842f1344393831f01f630741e28c27065a552a00bc4d108ba03ec18f8727057e1dec29c8515245e2f7c4ec89d5123e247448d8597078a2134466917b24be2fac27c846708d20abc3398307041a18bc10c821704a2005c0d7887b2a7617dc2d7445d8a5e117439384d101f64c4c975891b22f602e4993927d15f54c9e15f8727063e03ec29c96150c79117605c851308ba4a9633f83710c570f04201445d8a261c9c26880fb26264bac48d917b123a0c7c15f877b08ba18bc315830724be13e460e83c52baa309a22ec5130e4e134407d931325d6247c426867f01720c7c22e8c1d15f6165c1e28c11184e0ee495252eba45e488c29c8afa88bb144c05c93132baa144c07d84d1063e1c9c9758597078a117458952eb960e49f6b0a94fea3cb1a3c8f25277a30e13d2910c0df0536464e8c98190a39b1c7490f83710bc24bac2444bd18d264c9a24bc0a92c290f165c0891d119a4f942b6940281f7134418f878f0e4e1d0c15f877b078a1a8c5c0891d10b6218c4668aff01f61f4c178870f2a8e5894a9d82e70e9617842fe85fb02522aa461b86790e3a487c2de886f17aa06bc1b782d701ea1fac93b80cf0866125c22f8def267120fe094927c81f72fe438782bf063e0f145c0891b22f60c1c10b863b29fe03ec393891d10c623343bd925f08c60bc4a9d95a505ce0b943a585fd0bf604a40e784d3115e20fa57fc04b00920baa459c71d092212341b788b281f7149c8b583c515fe2f4433c871d063e2e0448d917b123a2334431885b0e4e0afc3bd83070c760bc4387953b26720b9c3a585e10bf6125c07d85bd24ee55f25e8c52722d6134415f831f1702246c8bd83070c7653fc48e88cd10c61c9c3bd82f10e1e551ca9d93392b4a0b9c172874b160e17846288497038a59546004aff8a4e13448b5831f1702246c8bd82bf060e08442a28a9e954b0e5ca02445d857e1dec91194ff123e117448e4a9ba66e141a542c1a129b10f16268831f057e0f146218545184e149c52d8b13150a246c8bd964526662b02542c31f245e477429e8c6308b6301a52dd16b29fd143e2cb86671821116e26c85492cc50f16268831f0e4e0afc1e2845b0a1e2a145818a5b123a218c17882e5038a0cb4b354a8589a2116c1e2831f057e53fc09f870f0e4e488c48e88cd10c61a340b585130a5e2f541dd82f12a764b6c17285e117f607140e588d7187d24ce297816a8a1f134422d83c5063e1c9c15f8aa90422143c61b893316060a9c52d891d1236218c8bd8307027e0cb41a0964502ce0bb429782e526e20714141493384220c7c15f868d2446246c8bd96450a2614bc5ea83bb0cd654cc96d95e9187d143e10884d1063e1c9c15f877b0b2e1c34334850f1606296c48e891b24be45ec231830717f613fc8b186891265296e18f922f23ba14f4b188c3e8a1f0c7c15f877b0a1e488a499d65f187d116e1e284d1063e1c9c3a182bf0fa2) (q (ReplayFast.packedGroup 6 0x704379905f25ee14545f44637a0f631b2138c52f02dd09ae138863704d517369e485cc9893283ca4c8c6c988f1a24108866b2a65310610382b697eb05445fa4c35aa5a2c441918b62982723145b14bd38a7a118cb3484d1060e2e7648d86370f312d3e1e095b296030e9c1c64a0f941e311a288c7812b7e1442507ca0f17c6304a553c7290f31283e623871b160231245078b9d0ef61dd490d8bd318820eec34295790a622a9c3c68211186a504c48f91eb169d50d62d0873f07161a644ec87090bbe2014a1a55f5879a032c21554138b2e57d2580c33116010f96289816e87c30f9431683e0a6ef16842cf8622a3e3213499d51eb863e504a83dc7b5231930f623693769603157434e87ad0f6a311a507ca0f189247c46234a0f82a2283c37983290621283e0a88b4f05760c4c5808a0f187a072c39691eb2c86218c172832902a20c4c5808b4f187a072c9e081e123d641ec1668f02ac8705441898b01169e283c61e81cb23d63084553884911da310490d8c46942308140de4a0f865205449e083131422283c18891e30df60b14328822b2c854b7e9e0831123c61bcc37d82c50c921944115955f25be0d5401a4229858608a418b566b86d212428f5d5630df647aca068c48a3d747ac5808323169d47ae18d822523d5598e1b4955eacc3026c01a52f9a5f21412b2fc6e70dc20c8443b91b6acbb1124a2156558ad6444a8dec7252379594634792dea82b19cca0a43fb8cb60feab22d0a90b5241122ebc5e50be231c4635868f0bad5466a8c82a2ac870e1c01a56379726005c5a456319822247ab14c6930841589e19093d4ab3708fc06d823caa33005c5af52efa3e64bbaa65cb65002e2edaa1fc385084148063e882a724014d56390962126aa500a9f4d33f05454dbe196834091bb084446e52bf86421e5a569cad3063e2b9a22bc457257d4c963968798a603153421152ddac6630aa96bc2eb06ea566a6f9c777057e37cc8df52d1852a10cc35552c98d0a1e5a137c20f052609ba8cbc7bd232d4a661d582050c4d482e35e865ca403113c36a51778da2457e3238420a20f1a5415386d097671c849b796209763179c2f18c5a975f0abc30786d48c0350fc3004badac4210c48b84ba38d3a10825ccc3a907192e3639c876e97070abcafc4ae38f86463253ac8c311820f448ad96670dc21e523d9c3b529950a8e5d882a329322e623d8c3cb24f90a8e1518b8314ea1ec434987b30a6a15742aa8bb3171a1cac23192af0776145496d88b5117247cc34688a3124223045718795019a0c6c5d184a30aea0dd4216858b0cb60a9c1444ba385462e0c3d88bb10cde13345d18bae8f671ec45d8866f0f662e8e3df917696eb15d41ba95ca8f672ec45ba82a317061ecc5d9853b175e1c942668a75255e0eec28a88b511724b6c45189210d1a484c3ca8ae3021a0c6cade47b38f622ec433787b322ed1ec653a8bb105462e0c3d888c307a24abc5ba47b1975a2ec43d88b7597c62e323d8ca7508622ec41518b830a6e4abc28a88b90aea24845918bb30aba1ec42668bae8f631cd43d8915e964714ec395920c94eb2ec45ba8a7517661ed49544a7594ea456c5d88b750cf60a8c5c1853b0e561e44906868d175a111c57187c7241529d65ba8bb105462e0c48392a9253a1ed43e38baf17662eb439084cd28061c3c5d193e90e8d269e2ae9324906b13ac2ca42a385462ec2411c71d0b79205e38e873909ba1f3494c461f8cda0f041b8844725a10a8eb3a82a2897f19bc8bb42a3975a12fc1e08b750cc60f2c5c683b91646463c5d9872d08d60a8c30f88171731187e331871b0a7210c428a8791123e248444a87df07be15d41ae84cb25b912fe5d68b230ab2463c5d9872d0546187c5c684bf175e55e453a866510462b8c8fe842d106a2e6429c8791123e238435385e10be22e8c90f89a6906b2eb4abc8a750cca205e2928816904719943c983230526247c9ea88e117461aa435586750bc2487c5ba843110462e6225fc559175a463c5d982a3097e20d4591872d1732187c5c685390f22247c4708665220e2b8c14986ab08624a745ba5107a53a269e350832d23fa49f4b1b83a7274658d422f4835aaf229d240bcbb10a92463c5d98bad05461f2496b858f0b222e8c26584e3085a2ebc39094030be250221c0c38108451f0619893088ab711ac26e84c285470a8c5d686850d0e2ecc9808ae285471a041518ae30d1a2ecc2ad87bb24010a8e15180cd0d020cb415392c285471f0409f9301176603342ac928916ea1a0431a89a5134e0a8c40b844f173220d4b38828903a60c6c8838b8d0a72145428283d1123623145915107819a15641e5815d070a058241ac0cd0ab226944d38227044654341c28834902f0a8c06684272a32196c0ff96708f831a044d289a70ab20334153832d05120a0c0c781a7044e441ca86458b819a109225fc4d908d6149438d87c10e724b5c948858b0ed212fc1d392c88027205c41c8012ac370ebc021804f01ce48d2afec3c1088e0fea374c779255e118c37448238a4a45620a2c7d910460512907c4470d26483a90ec225243957de07a87eaabe30eec47555e98b3e586a8f2c66d23c9575e39495f6aac70ca4ab155cd8ce2575a99dc669267550ae0d2942a8baf17842f285d718d5567614e9672aafb020431352c7877614541f1463d8bca) (ReplayFast.packedGroup 6 0x16842d2825b03c20bfc6bb86f70dde00742f082ff0ed644fc321864b0d9e0abc94e825b0b3e16840e59687181e314a17fc2ff0f861f34b4442ff8b3e44fc3e3967318e6179462f401da84e007419d8b611b9e0bfc18e8c651ad90bfe17f864b003a0cfc32a942706760a142cf85a12d0a2c3c58487cd0bca2c626e7c2ff0e0a007432a833b061e167c2d08bab054617942f18bbd0f9a2ee2632cdcf16c2072c2d0801d05fe46fc89f8c650f86481a8dfc5a11b9e2d840e586ef243631aa5b0c2ff003a167c2d08b5b16c217942f18b6b0f9a2d9a8dcc31d15ad373e17f864b003a0cfc32a942706760a142cf85a12d0a2c3c58487cd0bca5a1a56bc2a303962baa17fc705003a195419d830f0c960cfca138285237235d46e18d8d1b9e09745758ad712d60bfc1718d1928ee33e200ed1b91c06509c8dc864b0caa167c32185a12d1646fc00e86cf18ca2d9c0e5944f1a8a0944636401da37e5a2c17686550e0a16841478339061e00746328b671772483e398868b063a555200ec207241e04ec17d86ef0c861e1c8dc864b0d9a00741d98a53246546feb4687050caa0ce418786ef0c861e1c9ba91bead1b1bbc32187872372192c3679688ad171bbc3218787240d5a269038c70ad0b167c2d08b0f162a178c584520fa3721bdc3778769241e5a12b43cc6916d6072c58c520f8dde1c0c24791b90c86192c366859f0b460eb49078372ad0b44fc70156839a76336464a93af19e959a6b388ddaa9cb59a4697513fa27e167c2d082d929ca31929afd35f07460e846f4535fa6be37daa1dc59f0b4650eab38cded0b8e35c2b34cd210b8e34f26f2cde51c05509e2d085a5284d37966bb85c71bc955760aa955c9327264c51b81cb12d9481e2cf85a1240d375e7018dd70b523582b21cd2d1a7946e68dc964328821d8c32a86430dde1e1c128966898db31b462c56698b3e59a2929c6550e0a494a8dcc20b2c8651043b1859f0b4216940ee86550e0a190c3778339061e1e1cb388d451ada46e414e967d96da2c6cb3dc31d177d59c637786430f0e2db437786430f0e59c4b39c5a118d559c637786430f0e1c1432a830f039646fe2cf8b1b177e0a748df52458c96194c9225669a3723582b21c5a10416167c311808705f516562938594abaf4cecb0393ecab97082c46155bf84124dda94ec59f0b424a7455a55b38b3e169482f55699a4608d469455338b3e16841059532aacf322c6d883d91b7154ce1d88622a9db25ac4b68154837b09540de54c783de07cc6a554639b4a357c1658dc2a79307cc06f829aa5af0fc41b952b78b42168c25a838ca5631c0c377848ea53b2b1c2f28abca4a705542634d2d9a5a347a397c72f0dd148de28a8c2ea40f55a462f51bfa3722b2418c8d50a373317c0d98ac88b971cbc2e55165871a10828aac133280945466b08d91046e326289fc5a1227e17c42f18c68a27f167c2d0956718b944c63528d90a0bf08040de4c6f9a7a518c6914c6d83662b0a62ac2bd0e2208440d9929724a60b52624c3af091930ce006952a93631db41db923e814303fc05049a3859a0b4482d499585760b92461c3b526ed1efe06c8785825606423a8c3b3246d1c4e81b91490ae644fa30dd0b120d608dc72c45dd8ae215bc89c455189ba1da224fc6190c36022a011c9b9093e267c0118055009e149438d84230b121e1432094c6893f157c0118055009e127c4dd85510cea157c0378055009e01d43a8449f9372157c011807100ea132c389899909ea17744ca87bf0a7601540288f9f226246e424f899b255a14548f988c113611efe2af802300de015402780750f7e1d4622f84228bbb157c03a80710e2613d44cc89b900460154029804f25521efc3a88761135a487c2ee86851646268c151891f0bc6198447095cb0d4d1c4e4dc87751372008c4ca87130a2a4ac44cd4713932a26e4011805109961c4c4cd85391362230c46083d122b64ab4912846113b20a8a4d8c055009e572c2ba471380464ac233ac69d078210aa2a8c07100ea481c27a873d08d6304a011c9b90a9a01c40138075004619d44cd855109ea26c4389846d0a3630ca33ad675135a15344cf8535099619d44cc89b1132a10c428a88b1255d26c62a6807500e24a7427a4675acea26b401189a30a6a132c2ab89bb26aa13744d844ab8d26015402783c122a9008e29880230cea1c643e1878480471c642cf877d0a9a01c4011802500ea13d416384aa8e471c8c8a84c3d8d2e1cecad644098d26191c20486cc986b0ea41d98420984b182cad84c1380a201542644be9888a0fe20b1c16318792ed695b80be96c71ca40e587930646247c48e88d910c64b5caeb4b11aae219e430393e70ff111ce0a98472957f159c8044a3b80aa53b251cc3c107e20d542124869aca60d0231bc3c106ca58fa16cc63705b21554612463798da0b649588c2485b331b42988c6d0f1a315416c9579157d0b6631b8c4918de14e45888bb505b248bc5b142d996222ed431b8c6f147628e411ec91b22f6247442d891f108a21343348211057a0c6438881b3267646fc11e82d52b360b642d7839d03ea21a2588c63718de31b461a878d18aa19a482f8b110d1a083c38d8c6d0f1a31542cb8c490c6e31bc29c877925ee2fa41dd91651825417e63682250f1a315411781b3064e31b43c6863718de30d46249423061e))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc68853c58e8a283c2b99455059a36e29dac9930b3e168c38186ef265a4d3c1b983a528761bdc3b780fb009a37746ed8573276948e607b87eaa3ab47540fa81f703e235ec9ba8d4ca3ab36940f981ef1b1a4dd46af4d5da3aa03ec06c8993265a50ec9af8d5d2942336a6aec993265a50ec6ae91d501f6036401b936726be48e4a758d9a9abb475437b86ef0ede4cb46ae93b519a935768ea80fb0dee1bbc3b7936713264cb4a1d935f247235749dac7450a4e283a6aecd5d1bb948e62cf85a3074a48e28eac0fb26ce264c996943b26be16846fa945d28aa47546cf81f71aba37748b484bb275e33c26aec1f701f6036401b859f0b4a0134a5887e50fea2024a9582d1001a3574a7b80aaa3ab03ec4c9932d28765174a2a8df501b200dc9b3935f008615cc6ce81f723aa4ed46ed804d0fca2024325865329fa33bc02880a108494ed607d89930b4245a425d93af19dd475607d8993265a50ec6fa80d9015251e44938ddb083a4752493c0f729c52496022859f124e17942f7892500d5249e022859f0b42287449385f900d548f61cf8439247a134a9ccc0df01b232126b7c04d009635ba9b3c1330262367a657c0e1195d4a766fb947f1bc534ce1d2929c99db33e41cb8cec907f0b746ea460181f220fa07dcd4101f6264c64f86011a661d8ca994d33932603ec64f8cbf1a4a180416894411a3d18063008d1f197e31be1698d28945b026402785a30b4a010c01a864b0ca61c0c382859f06e631241d28165084205fc08446019a7a013c021864b0ca6167c32185a10b4a168c9b38d310742513c69281f7276a32fc9ba8c49007204b46918c6f0da2100407180e5013200d407993c51a6618043a187eb145a05545104601875e34c469180e318de34f41d080430b424e6426e84f122d2022c69781f9009a539430053c59a4a34f437b86ef09961d143b79398a76b34f4a278d2526ce1bdc37784831a661dbc3a293752733192c3218c6f0da20b629b3d44f0b3e1694a7b8d2503ee10446978397009a167c2d183ad06e60f4c8dd8c7f197e4dd40968d2301b62462996c7030dde1232898d1311c054a76381859f0b461bbc9a7837281f7264c2cf85a3253a34bc1d2837307a603ec8dd94c918fd03ee2cf85a3074a0dcc2d09169017a192c32987030dde109ca1e84bb19c6503c1e98c7f29ea1fd407d8cbea5430534a3a529d93264a749505323824657da96bc64b0ca6109291fc59f0b4248fa950c59f0b4634c41d691bb06e631fc1e994c8a47f1b2491f529d86ea02f432586532659494e2cf85a3076248e6297837298931c0c2cf85a30dde31241b952078d4618828ead43b0086192c32987030e0a168402a91692542109c25d8108a377167c2d183ad25ad2e265c491bb0932126c67651bb9bba128467851b980a203fc5874f7d8ec218723f8c08f0fe136c6329864b084d333e1d492b69327264c6674dad994a283a6ccc04f2645365e09280f9276935de409913e9aaf1b2c9d14cab84c246ea652c59f0b4251325b0c6c50c392c062d085a316012c3e2d285a3007e5982584c1fb04f247524c9c9931b320b346d84ad7a6ea332a51bc9090e8d16ae33385aa946b07d4a584993a89e36c41698d569187082c3b388c290f303840c9478787561082192c04b03d61f92187c0df23260a5a17fc0d301be32920aac5e50bc60b6200ec59f0b42169417f8d77161e07040aa825b061e0c9443c8825003a1e1c6b581dd1a1201ec6558bab14fa28dc17781b31a96347c06f81908f0f055412d8b60803b0c3c0aa8b0f1aee0bfc18d801d0c96195438281c505c60b6c1468a3719ce05c418b430f961e1e1c6bb82ff003a0bf46b6830f05b6365a187cb0f0f0e0bf46b682ff0636055432586551ad634247be41558b4a167c58781c11aee0bfc2d081e102aa3514187831d161105562d2859f161e07046bb82ff003a0b6c6a68b090b42264c6bb82ff0636195438291b903960c5c51a8154861f16842d281e1161e1e1c6bb82ff06361954382830f1ada2b5c6b54b0f9aee0bfc18d801d0e0a16842d28cdf240e078491c8ad71ace36b45878d45059635aa91cc2ff1aee481c3c3831d1635481e17f831b240e1954321829d04a1481e32586550b42467c9ba82849b5b0bfc18d801d06812c3e3c38d7705fe56ccb3d8b0e946f29f42cf8bab003a16940e08a3685ff0bfc6bbc78716d926c637b859f0b421bbc4d8876a9a1316842d281fb03b932ae65580530c961954199923919571c14aae4b09961206cc52f42ff85fe35dc6558dac99d7034c8df80c0995700742d08cab1ad6467c6654cab803a365c17782df19d605cc0be8d091a5232ac0699481237f496489fc825032135de17f8b618caa190c2d087871aee2c6c14e8251233e2d826e7c165092135de32a87051ada4bcca7684c69adb4d9c5df4787803a167c32185a10b4a1bbc8ba87870f8e07043e1861d227e518a5b0c64b0caa5992587d175053a2c6a51bc1b31a990bfe2d085a504b6078417f81cb003a519c6b342ff85fe168451b8a3524a60a8a17fc2ff161e59cc8ba8b60961f2c3c17f8215057e16842d2825b03c2007434581cb2502359c6b688d511b60cf48bd87e11aca3484183827301be31969cc93c496c3167c2d08c532bae2af2587c6430b421bbc58781cb0f0e31aa587c5a10b4a096c0f08d7685ff) (ReplayFast.packedGroup 6 0x31241d780430ca6190c4e1840101de48fc0a58cdb0fee334419281f703d6331ca5c8cc28fef270c4c98005029631e432184831892194c20083d3082230ca192c0fb0296264c00287f7198e04c44e18c7901b200dc1d78643090631243298401247e336c192804d15491fde07d89c3132600140a58c7901b200dc1d78643090631243298401247e336c07783d30086586c91a8c9b00a2011402a94f5197a33443fa8125272d052e4c98005138603ec0a580d901a631dcb0d9375190e0b44640414b8fee052c07d47f7864a190c4c980050906312432989c3080216846578c8f0fee3234493d169088e111426e8dac8fef32bc647892701f604ac3fb8993000a0ebc32184831892194c4e18401247e0f4c0218cf129ea02b40468007001a1fac6598b7f196a014495b855301fe343265acced08223272659c005196632b4a1e8cb4996710442098de0995f1fdc4c98005075e190c2418c490ca6270c200923f07a603ec0218c9719e253d468c8cb7009e104c0508c919bfe2dfc67c4c8f809a03ec0958643132600142418c490ca6270c20080ef07a60ebc0218397124e4c8c3f5800d015a31ec9ba8051190248d41688c86924f190c4c980050906312432989c3080203bc1d7804303ee07c40f58927190e52e46414927932600141d786430906312432989c3080248fc1e980fb29ea4cc411795b31bce2c2465047f7932600141d786430906312432989c3080248fc1e980fb19ae324c6fe8c91025603646ef804d072e1fdca7a80ad266232cc006822f16121facad98de68fef264c0028483138603ec64980d919ae052e095814b064b270c4c98005090631241e980fb191e249c64980d91922377c19287f71a2932464c980050906270c64986431892194c20083d308225324659432581f6264c00284831386249c64980d9075e190c6248653080248fc6fe8c8f025600e41e98397192232cca7a87f524a252c419281f71ae6509c6d04c919326001424183af0c86312432989c3080248fc4938dfd1926323c07d8043009e2c240508d731d8a33ca493c993000a0ebc32184831892194c4e18401247e03ec02185651922013c2088b0926ea379c4938413014237fc6f083972d05249e4c98005075e190c2418c490ca6270c200923f19222c249ba8de7082203ec2b28c8f0256104c6ff8d17192a378406c8397124d32466578c9119a933c606c87f7a7061fdca684cd59326001424189c302d132be07d8565191e264c00284831892194c4e183d3075e192c65a8c9529ea1fd4215880b256e53f467a4c91991e264c00283af0c86120c62486531386100491f80ef01f6010ca1e8175192231dc65b8cad193a0e5c9d781f703d6329ca5c8ca29923323c4c98005075e190c2418c490ca6270c200923f07a603ec06994c9288e325c6468c7b072e4c8c0f58d091905323e3218993000a120c6248653138610041e980fb19ae31e42b28cd9082630cea648c9a945b03dca4149c381d6264c8dd8005075e010c32586531386586c7029234938716942cf93531995173e1c9921689ab0e5c90b41bd9012209c0ca4005a65a264c929800480d7167c2d2945926a6379a00ac6550b3e190c2d281bd1a9500160028d05289e509c6f34005800a34446ee801501f6264c996943b1bd203846fb947319aa00e4a5889c2802b00144c9932d28764d7c07d85a11bea0054648806b22d212ec67893af28a901ae6828015000a32444c9932d28764d7c49280fb13264cb4a1d8df51bd20384a399455275e48e4678817528f1005607d8993265a50ec0028de901c234149af859f0b460fd4a39945506e60e94492923902ca51e2002cd0513264cb4a1d80fb000a37e42b9801501be0cfc6c1401581f600142b98d0513264cb4a1d935f1a22249409985cf00721f940358809112222bc6f5923909aa51e43a1801502ca323a00acddb2a564ebc00a8cef06f64edcb344a07986602b22e7c0fb000a264c996943b28a90016996899328764d7c688800507a6173c68280fb0a4e14c4509892522a9173e4c9943b01f632bc5169460800b4cb44c9943b26be173c6888004938720a40cd80fa924b509c6b7400581f604cc4c9943b0086167c6998db91bd610e444c889d1016497426b8925000a334401c938300d634340239447014232b2002c87d296200141bc85e5140e148c4e14deb81f604cc4c9943b1bb6013424c849d1bd633bc0ba8d0f2472334a6dcc9932876367e07d859f0b4a038406f94611b064d4c6aeccd31ab60b4c6dc4d338266134c45388871a66038406f8caf1bb6360c1be8b092ce134ce26988ad247a521c6ed4d119a66264a2e7c0fb0266264c996943b0b3e16842d18ded28ba03842e783a522d20dcc24a83d32479173e07d813313264cb4a1d945d0b9e325c6f680e126be378c02680372809173e6f1804d01f6264c996943b1bda0384a2e813326be336c01c85ce9a0b264c996943b26be03ec2cf85a326ce47546ae8d051bee37b464b945d01c20fd466d837300720e946f1804d0b9f173c3f2929d101246e49c18d189a0b264c99691d51aba03ec9b3943b26be167c2d18d111b3e36746438cc70ae603841fa803906e60e946cd804d0b9e1f9424e880919ce4e0c8dc8d049a234cb44c991d51aba1bdc377876f01f64d9ca1d935f0a4e4ed49e28de919aa324407081650fd6)) (q (ReplayFast.packedGroup 6 0x1b2c65c4099800a0e9c1ae87030dde4adc247405780aa00141ae87030dde015c95b848880af061c0a68b0e803b00743778165000a0d743818490803b006c0e6801d19b616942cf93531abe0b4c6e1401d8b4a006c2cf93530336104c20880571612001437b864b0caa1c142d08cff19fa3384686949b033a05f42e3888f0f5e0c5c68582a3107a007419093be80af0264027803f0aa607740be805683bb1c0c382810880af03342d2801b0b3e4d4c20984110e0a1bbc37b87030a22192c32a87af062e007402b8cd11ab20b4c6da4057809e00fc04c855301e6006c58485a50b3e4d4c02b81dd19862c242d2859f26a635141698d6a83bb00141a785a10b8e526c151888903ba3554190831f159d0776002803d0b3e16840ce85a90fae050c60c41cd876a48fa0cdc099009e00fc2a987030e0a0434084414b839a044200dc0df01c2033c381870505fe4e646c1804f013200fc2a9801b021a052ca6d8d888297037c9cc82ff01c2360c067801b009e00fc04c855301e6052c2098d8a829715940ca88251026512424a84a11602360200dccc519ca46e4680801b01f706f49c1401b99ca104c6c591b91a02013c01f80990aa6331400286550c8615a42b28d871b1236441d98139256e0fcc0cd801b1b024dc46c6901d1aca4e0ca4d888d101900164c980fb029600149cc91bb1b3d001607d8287025600140c8401583c607d40f880148337167c2d084268013167c2d08b60800b209c4c98005050e03ec40493830012120c62483d300d653f40cd91bb03ba46e4677857119e507760048993000a120c07d8d0f0ae234520cdc0091326001424180fb192631f463d856502ea3252004c0fb050e04ac01c814b132600142418c4907a600248dd939903ba0c940cd8827105201ac6428a351919066e07d8993001246ec0a5939903350c960ee8009132600142418c490b42249a0eec0fb132600248dd814b27320a1c095832503ba1004a5b44278d8a3df2200c0fb13260014241814b27320a1c62483d300d6321c16894411901077607d8993000a120c00491bb02964e64143812b18920f4c0ee432581f6264c0028483001246ec0a59399050e04ac62483d31186077664b94b700d749444048a068013052c4c980050906312432986430802367c192800903ba37b46c6806b03e636920eec0090296109c0ee81f703ea35ea213c3a1072e10dc6ed882900aa109a0eecd9f050e528407d40098c860c946cf8993000a120c624865308021fdc0ee800900d71104026839300d507760a585a10b4a078c0ee945880d703ec143812b24724c8c68c91b919f100263fb87f307260134002813b0c86052c1928d9f1326120c6248653080203ec143812b07a60ebc02180b7234a01ac91c9323001234048dc8ce48fe71fdc3f980050276192c321814b064a1b446cf899309063124329840101f60a1c09583d3075e010c2d08441016e46946d69457001213648b48d8088830a1c4c9800509060ebc07d8dfd1bc650f495b8c90801300e41d086a50882226440580088fef1fcc002813b0c96190c0a583250da2264c2418c490ca610041d780430b42360c6f681f5016e46946b8804b0fee0e5c6ed916909b236b23fbc0fb132600142418d9f0c8631243298401050e04ac91c93231a1e46e467747f3800a1d946f885a11326001426e91690c86120c3b284eb0276192c0a583250da231243298401075e010c8988c3b016e46946f24325800a264c19287672a650c966cf8993000a0ebc2cf85a1064a187431084dd03c608148b487f701f60a1ca5083930fe51fde1438d9d05a2356a192c14b132600141d7864b0b3e190c2d086a30da61d84311807306491fce1438d5905a2366a21bcd9f01f6066e143812b03350c9607d82870256052c4c98005090631241e983251052226421b8d8301be066a192c643132600142418c490ca6100407d82870256010c325880b084e0c9421244279016190c4c9800509063124329840101f60a1c09580430c9650f4213832581324e2c2a942878296264c002848318920f4c1d780fb0b3e168466b8cc501be0a1c8b4943d256e137466c8cbd0aca0494192861d0d46111c66981991af210da192c993000a1684143916909ba136407d848319ae50f466c8565141e052c624864b0c86336caee8ca4850f264c002848318920f4c07d814b198a037c668828719a60e4c66b8571064a110444e882f03290c960a58005198a167c2d086a30d4a33747be8cda850f03ec0a58993000a331406f848318920f4c2cf85a5237631e41438cdb1186331c09883250336209c92880af045e08dc5088cc0864b264c00280fb090646ec63c88c3198e04c41928c9b19ae15942098cd8864b03ec0a58993000a331406f848318920f4c3f994f4850f264c00291bb18f203ec241814b198a037c62483d3064a331ca138287198603a43fe8c9a864b0e5c0a58993000a33140fa91bb18f200dc07d8483009a037c66b8c4907a604c4a5894050fea1594a7a8cd90826326a143c3970296264c0028cc503ea46ec63c80fb0906013406f8c4907a6010c09d82871936013c3a88203198208dc48c8169024a028465e4287932600141d7813b0086469466185c718f2120c0a58cc518920f4c32586550b4202f4a7a825f050e1fd44af883901164efc101819d1981052e4c980050906) (ReplayFast.packedGroup 6 0x19e422f89d70eee00fc0208043128628f4119c68508623964835912d1bde1a9c1ea82332ab524de3fb83f9066e24dcb3a8a24926f27143c7807700f601f43138a1f08be1a14331843122861a9c3e988f10ffa456c4fc892f8a7258823fbc3f900f201dc020804300f601f42f09373138a282451187f7143e117c218897d05f60bc4417d04d1e1e0b4c86147f7808601049b987f714451fce38d87f28fef0a9c19b897d002e472c4d043f9866e1e3c01f804307f21fdcae687d28fef0fe402091810fee17844178a250be228f43388846923317842f885e513d6230e99f93cc905f0fe452347f7807e010cae6804100f601f48c0862707f2109c03c807b05f6439a296c03f0086148e2918be887f301e401f804300fa1c6c29692a9091612441fc846b0b1213d219bc337105e292c48c827700f601f43fb86271482230c5258079008201ec4c882fb05e24144493cf1505a6431a48cc337149d230e03c80770082010c03d807d0bc217c49b98a2a8fef0cdc3fb871b149d1fde19b8a4f0f8a20bc3f9c079008601f43fb846b0fe51fde02187f6913b0104021871d111f19b42e147fd88da010c38d87fc9083147403c804300fa49dc245462b807e010c296867b0c5520be19b8ae3149d15ee2cb9260866f46642bd83370faf01e4021807d0dd61f5a405c4cd0e4a1d2a3fec51b09211fde29884908fe713d4298848a8e33455c957457b80861ef48cb92ab0dd61be438c857b091d1f5e37c873d09ea123a3c4cfc105a63faa38cc0430d7b1bac37c84908c431c1c24745d58a5e0fe2295c1f1073a4eba288c71525fd142e946903488830334a869536886f268413b89b4885325f413b898a884f262c1788a468803149c93a43ef937a14f44df43eb8b2e1f8c420929685ff14ac3e48788851b4cec18c919084ff010c26c848a84ef1c6498941e1843619f4a3641dd80a6013c32d864f0519016602580471f163d8c73c81e104ee016471382ff04fe19c433b91a900ba3d747ce82871ece08dc49e893703ba16a47c883ef1f110a1e07395f284ff07847c5827f0cda0a1c1f58f9100963d8c17f81e104fe19b48d48f5d00b2389c1ec892f138e08dc2d48f670d7a3e721f5c04b1ec60bfc0f0827f0cda46a47ae80591c4e3e2c1d386c30d76142c7b38f9d1f1208dc2d4893684ff011c73c8f8b04fe0fac7ce81dd08010fae1f582ff00b2389c13b81e1008e39e40258f6303fe16c42d98f891eba0f6449782371ece039c15b440187d60bfc02c8e2703c224f44e583d91f1216e47ae823b1efd0fae17f80591c4e012c7b18f8b235201747ae8f9d03ba28844e585a90802142c7c442ff80b2389c0f0804b1ec63e2c33f86730cf201747ce82ff074e10047c881dd13950bfe0f086790cfe011c73c8f8b0a163e2413f8f8b00963d8c0f086730cf201747ce867f00b2389c0ee83d9139501660f080471cf2012c7b18f8b08223e4402c867f049a19cc33c8f5d00ba3e740ee82ff144101760ff83ab0ba6188202ccf8b008e39e42088f9103c219243208cf719ea4dc41e983eb1f363d3c02c805d29dd10061d383a51f220f647c4427780963d8c13b919f1eba3dfc1698ed2864b15c4a41427780963d8c0238e7904f23d9c0f086471f1633dc67a85d31f3a09dc8ff86710cda46a49b88f5d1c4e08dc49b82ff8b520a1e7c48281874a142a13bcf8b00963d8c2e98f9d008e39e414093ab1f0a09e47b382770d4a09fe2088f9084ef2614521831f239626aa0f0c0471cf2012c7b18f8b19ee33d413b827d034e07840ec41dd83ba1a947b341e19f16012c7b181e10ba63e7467b80471cf209dc1c585d519ea09f4106841f08223e440fd8f670da21a944b189ed130a1ccc13f87c1148509fe023804b06461a3413991b50f3107867c5804b1ec609dc67b80471cf233d413e81a703c109de0238e7900963d8c7c58cf719ea09fc13e41dd8d46012c7b180471cf209e40fd80e7056e07747b9833f1f3d07760238e791f1633dc67a827704fa09040ee4277849207767bf82cb1eb9033e01b804728a5028606b94f280af0b44791401d803a00141ae87030dde373c00e801b0e061c142cf85a50212015c65f8c9f01aa348c9a98c6f1a3d0266002835d0e061bbc2484057807e16942d18d98803b007402b80dd003634c202bc01d01b6034400d8c9f1a46104c208801b039a2c24a728d3d1a5e338c002835d0dee1c0c2cf85a11a7613242508bff26ea34b200ecc7f0037018c06c80d300360074a308c77039a2c2464b8c83082232342e3805718f600142088c8d069e104c63c8c95094210a447d405781b2007400d9461039a325c0698c771612320c2088c8d0b8e026402780a100ad0266002859f0b42010450d85a91901015e0b3801d81c2169400d859f26a6357400280d3003a015c656834f0036073465b85a50b3e4d4c65085a9007e018c067809900a2066c1d9813901160d8c0fd887f1946221ca4d419b800a0d74958409981a632b4002801b039a32dc2d486f70e06167c2d085a5193a026403a83b31962131424e8bff0b8e328c13b92a1030902660698c9d000a0d3c00d81cd196e16a4031809919621274a70409981a6327400285a900360184067859f0b423424651949b0b8e223c50e883d246a074465340578036034c00e86f70e062c041d3840d00ae02642618583273e))) (q (q (ReplayFast.packedGroup 6 0x10482e48e7807e010472048c3859a3bfa450c0410ffb414c1698f1687d759d41f5862b8f620c6442089b487d70cdc3d8820f0d4659d41f582e1144a18ac3fe8a3090db0af49bc47fd948e1c84346898b084e0c8c15d955287d759d419b87b1041e1a343bb866903664a5c1f58843110a31841dc803f0082010c82e903f1c7a1b2c36083d507fe275a119c70d008208cc81e85a90e911ec6b3a803f008221b44a14337803e0cdc4b0967512cd0cde00f896704ee257419b81b311850cde3d886a3003e259c03b803f0082010c03e88a10eea253419b8e131dea3bfc1ec83dd1dee3be42c3845e866f007c3ba894d0ffa255413b895d0e22165c02182cd05924f844b29489066e254437489589143007c4508966918755e449448a1803e00fc02080430eea38f482b894d07ba14c482d40578596015a420c03f02a2059a3f9c03f0082087ca0f47c58e421d2a3d8c01f00861c843958965291225423a3c68f18491a6e10f946c8c5719b43154519807e14640b7462b8082010c9754525857615ea291cee91e6e15cc79f4511923e238410b44d1928609dc49a44418082010c33b85c288031a1435443f98082010c28843378a4a49d2170c043144a16ec51e42d58c0e4dca112c39100db0124991401f844a01b419b804329121c5c00f897312f614ec16a848b0922132c230846d12ee0fe44c182e112360f4495689710c56262a1fcc33712e614ec395806d007e010c34a83f9184a25fc912891b07a24ab4ae6897087f325cc01f804306ea128cae688a112e20f4495642d5803e14c44c5401f808601b4a4483370882278c00f8513142a18ac3fe89c113ee0eec96d86850d1228342008a0a803f010c03694890882278c19b872d0e2e122c24884cb08c211b41fc82d51142246c251801f0f220dd434d8c250d0a283216aca1507a2010c0368717092211b44fb833729120fe4230803f0c5627041dd82d488830cdc021806d29121104291891b15c601b438b804311ce010c036948913e60f4419b92af13ae14bc23195b9027e05444da831f057e1342296c2bb24f1148e19b804300da52242208523003d110629d844107f1148e34d83370e5a01b4462920d0636148c51e8c250c160a9c3e688470daa10443af452395c601b2200c60b2cb50896200806c803f0cdc03c8077003e01ec03e919d071a089429a87b107f30fe44f1853913bd089619b872d245e1e54912831b134a0894a9b45178f9a1da2220c7fd13e50fe629d853d13ed0fbe38b84eb0f961da2170c6851646351c4bd82e112ed09fe3968df2846700fc02080432096392411b909680db0cdc119827f088201b437992f280db08cc387827f046601b417089ff07de27cc23183370a7a0fe4390877700f201ec4c5842705f65a0415d8bb3121228f493c87d11b4d11064da801713150fe602180410bc24dcc036827f0466480418b43ef808611ac26c848e862f28942f88a3c85c3010c2368517092109fea4c806c846701b4293806d04fe27bc1198337007e010c523871b0f8a1ff424882d913f6118434283bb0a7a351c48d83d105ab5854283423380da00fc02182330a46273a119c06d046614b44e2827713ad08ce036803f0086148c3868597066e1c8411984cb09b20b54483940313921f144eb42d5937a0cdc3bb915b113e15144df83ef08c6484c3ca883105c225c2119c043091614944eb406d87f201b43f989d680db1fcc03641e185e20aec16a406d80da21044ff406d80f201f4119893703c20c5c27a84cb0cce1c3419b87210b4e01ec4618747121e241c42688d922b616b42208a0b267e189c03681b31261110619b922523ba23e4481853506360dd40e28440918717842f2933f14150c5e19b80430916144c1dd8721142a1c6c24784610e0e11ac4f1853d0a0222e44908795063625ec00b92bd133907860f0831b064e230a0f0c1e1046624dc38683370e42010c18b89190bc2258c4b787470e92132c4be848f0e36109a4bec33708d626424b7c9850465258e95792c52379246646181e1066e08cc49b853912c61c3439085970eee2464b3388b51172228c92f8921244a25f44c984cd24260b8415e896e92fb08cc2d383370f1e25f248cc337126e08cc2d3878f08c6264c48c8997244a25f64be93cc932f47c448f4919926e08cc2d383370f1e17944be89189187078419b8233126e14e44b183bb0e42169c3ca891f123621341e892af11864cec2f085e512fa264e19b933f1323265c00b897291871e3c03d807d0c4e26a44f58c4711850c5e19b8233126e14e44b183170fe628f218bc991044a145419b8539077608cc49b870d0e42169c03c804300fa247448d88cd07a2599c2828461027e0c5c379848f099613d43a385e10bca4cfc4be499183c20cdc29c8233126e1c3439085a700f2010c03e922512fa4af43798707091e132c27a933f0bc21d1c4c2d1f1121d25f603d807d0c46596c51841e1866e08cc49b853912c6078403687f3128507860f0893a92c7199c34285f108624f3cb1041e183c228f24afccbb18c124f62ac818a926f1fcc52347f78dc24832119c7f707f20cdc3c7877700ee00fc020804300fa24dc5078a23139e09dc38e85c3113a1f4c32f867905b2117c119893e926f24dc5048277142924de19b87f707f21e3c03b8041008601f449b82770e3a170c44e87d30cbe) (ReplayFast.packedGroup 6 0x1aa4aac72b17a5254629c8a748cfb156433e44fb8a2a13ea4a6c7832439028602380a0851b08441464947863231524a1c68d2cbd24fe1e0965c92770e44a6b433787520cda143c279050d11d623a963e8c6f11d431b40598092016249bc70f2a8124d634191c892631cc48b048cf8e22233a496c70d27f524ae38793f292531c3c99c49278e1a4f8248cc7212a7d23e63879542822b04a408a46b1a3761ac23fad5390ad6569a13bc3d900161fd40568007002209da2e7c0e10b9d239e14e936e91cb013c02a88a190da124a44ec05500a21ce426e846b098921b632086470849210671a902307b24062400c13302621d2a3f9c56d20491f5e12e81e700251ece00f91948f63007c3d947ad9002223405f801106ed1ea63308b588e6b0d3c1c883628d3711ac39c88e48cff020c0408624866703343508333259519f600f86a10e7e0e2c2ef927d2bea075c8ef8477023a1322315c717091917561d98d568b7f0e641d091288aa3098412f90828a973a7c74b825d1d5d146639c87170aa113ee21892af0a6e47cc460966e89a30aec1788056888304a409390da886f007c37d8707182658fc01a44298252044a213c01f011648d4104876a87f319b430787f887d7007c028927e87ab035c0614337896a50cc018838c862f3aec133908c85c3007cab6834684ef00f41ec839925b108ce74282671fa101ee7308f0104ce3c2201fd12704ce424a00fc01f007e01ec527407d8df6558a03dc3310d3a01ec2a587bd0f5901eeae887350fad01e639a87a880ef4fb40d991891bb1007e83d801e80af1c4499740418e4a1ba200fc277007e28a48c687c314961c343e38a410be2198400f896b0d0e01ec03e86270082251cac9828f067e1aa447a88850b5a010e02b89268083007c03b804100f608bc14981b3056e410a01fc0432af2010c01f807915c624fa03cc33705c208cc021803f00f20a4c0d982d90f8623e2119c07705c2007c03d82b7007e010c0208233127e1f0c164d0451e160b4c8504233866e0b84021803f00f201dc00f807b056e01040d990450f8640fc18c8841135d01e603b801f00f60adc13b8041143e24d451182930f86411421390a0807f010c13b82e1066e007c03c8077007e010403d874305920bec18b82b70466287c49a829305e2425481e823b1c8908ce17083370e1a08ccaa1807b00f21d0c17d803f008224ec0d982f1208e08e471d423380ee0b8400f807b056e0cdc3c9891d119a01e43a182fb06461c849ea893b05e208ca18bc2c9002e0cdc19180430cfa564ca36828f043e0c5c9ea84368593010c16483d50cfa1a6a1eac3d5008601ec170807d04ee1d0c3138721066e1a3400f8077056e0fac1fc8428884f00fc11d82d31c290fe6020870d0cc217c482193f70596427a1f5c2e113050f561708983051e564c19b829312550b2603d82e100fa010c13b87430c4e1c8419b8041062e0b2414782932b261344496870d0be20c84436953f05960b3477e43178e42010c1708337135221b418c957912750b26021957905c20cdc00f807700f60adc16484d12c4e24b2164c07b05c201f402182770e86189c19b82c9086e0c84b1242c9808217c40d9904280870fac1ea82e1147a0cdc346878f0eee007c03b804100f60fe452387210e1e010c4a182b7041e19946a490451dde1f4c81f8317059223d447988f10a32497c8b1915b13fe13ecb10404387f2291c38782e1147a0cdc02080430f62289433c889d0b7d0fe61f583d505c2007c03b803f008201ec21382b707f21104aca867f1dfd0fe603b82e1003e01ec21382b707f228943888a3d0cc20fac1ea83370d1a00fc020898b0e5a1e4c436891f136a213447087f30b5e1aac71e83d913ad110603b82e1003e01ec21382b707d60f5419b803f00820b34aca867f11420ce44c5832320c1109e1f583d5066e01048228eef207e0b3481e833b13160c8c82043eb85c228f41f5833687ab0b8451e833707aa0fae147842687ab0b8451e88e707aa250c1fc8a250cc20fac02185d511e210042d48f3305a643c21eac8e707d60b8451e83370d1a1ddc00f8077007e010c03d822f041e19940d982b7144a42a47238d8f0e2a18ac22088f313ae0f548b148e787d600fc52388e71c8e564c4a1823b2141239e1708a3d066e239c51293d50646262a473c07705c2007c03d82b7147a0cdc02080430cf2170c2df870b113b1784aa0898a87d70b8451e8337003e01dc01f8041008601ec1f5828f056e565433f8a470e421c3c3d88a250cf216fca3685e1043e26d4190886d059654fa3d8c70f2a86262a33fc2e1147a0cdc346803f00861f3c1fc8a15144a175433088f10d5610b421889d70cfe0ffa1f5c2e1147a0cdc1f58427852622721f5c33707d6291c18b842711e10c5e47382e1147a0cdc34686a90f620c5a473c2e1147a199444ed59312851ec638e862a87d71f3c1f58a148c57010402195c70b82197caa745d5866e109e8ad879313150fae1708a3d066e1a3401f804329121c5c4f98b23123e23841f58a250cc21aac21684310baa275a1f5c04100864dccae385e10cbe1002170c3eb0c561ec43518041084e0b843e69246884f0fac3d8842703662274512442787d618ac03c804100f60bec21390468c5718ac1f5c3eb0f6200fc3e388e7123208dc72849198f620fac3e388f991ce)) (q (ReplayFast.packedGroup 6 0x2eb41ef846109960d74298871b0911282e8c68ab28f4f282c3d347ab8a2a2acc3ba8a828f4f157453287a722f22ac23d3c7a7155a286ca0b87ab14e5286e9558a590f4e2ab45578a158bce588c46c890f2d0128361dd85068f571eac505c7b515651eae9558a59066217148f787ab14ca2abc30e8ab1063a179c8934a09838a476a500c5e3267527f6162815b062127ee34595e093e70bc4393874a91ef1a1c3f146358a62145e0a88329145d12a68eb81d88903021c9834471a352128c8cf443b887614c423085170c6a149c625851d185e14bc5f992af116a4a5447b8bbf057a15ec62f88bb2456294c23e848108d611c437c86f116da27cc4558b1b065a12a40669333030a2b2409f88dc89534abc45a88a3116e238429b810d023e484c2548137099a0dd463992e70b761dbc6358c710bc227de3318431244527ce3788d6d0cf2170c0db89c512e123de38395628c6b10ec2358531181918b61cd83628a2f10ec2358531181a1ccc21d853116d910ee28e853108d6149c29786f108c24a5421d8635139e120428b8bef178e1cac31685bb11ee2f7c48d852d167127be15e857a8c5b118428e853108d6149c29786f10e0e1be423e843b0c6a273c28b8bcd0a262f1c39592ef11e22fbc2408beb0d0a483496d961f123e246c31683b911b22ce48bd813f178e1cac94a89ef0ed21dbc19d83110a5a2dec5ef831f27da21bc33c8a8893df2ce43428bc70e564a542f086a7080210b414789ef15da1a842c591ab22cd27be2f0928117ce181c2968bde939f14ec29c8bf68a2f147429885270a5e1bc4230846b087618d4289851713e64ab445c892113de273c8f68b231681273e4e78b6493e72fdc4fe8a01184e1cac33184310d0a483448f892111c21f7c35582170af215d406f81f5074604cc90c45178a3a14c4293852f0de211842359295087618d428b88b92cce2fdc61588f7123614c428e84810b7630742358bf70e5611842968b488a2f11f423586f90de214c4490851711ef1cac97688f68a2f24849128c090a2e301247bd22508fa1be437885310a3a23dc6158c230a2f182c28b48f78e561e5418d8791244a1c1c23086f10a62144c47788b5114623dc3e689eb251e4af4151922f16bd23de395879506361e443468707162e4af45dd922f16d118d62898a0f17f630545ea872b140e0eec4fd88b51172228c49092db244a1a1461f8c430f9a27aa251c6052bf510ee28e85310a4e14bc230870708d627cc503872108fa12042898635123e247448d892111b2228c46683d10fbe27ec26685770aea128c252932701c20e4c09289f7141223dc95689d5141610ec2f792b90e99282ead485e7137a1d32504c4cd0de22f345d68c270e1e46f42f085e52bf63072503c53b0a7a30524fbc72113f613342bb85750946129407089f693ff04940c849fb982a49b45ea46358e4218d460a853d1a8e1e54346831b16064af45cf89f9802e2d4231ac7210a2614ec3c887950d1a0c6c31a8afb257a58da31ac7210a761e4431a9225099a4bbc28088c1116a15dc2ba88a301c24db425289f7872604940c88825104e221c404837929fa0d3c79749f397ee2f1c5fd9667117224844f787f906361a3457992bd170a005c5a049ed8a6e30b24f1c6890d0a2c2a4efc21d2a011fe639085390f21131e26393c10e0a0b144d247978c6a18c4b09414781f2051a0a5c5390d021e543cb88b92685004e33c87f8801f079c00987ff01820034007814a822703e424d8112939f0c8c18f8b132a5a2eda3c5c32126951a0629c89210f2a14e4490879713be157c29c892113964b243c7878b279a4d2416c87370d0256b4395872d139d277e29c892125921e2c346872d15a11e2e4f189ed0f16248429c8795118a1cac4ef49e38f16278a4f6c78b0a7224849a489ed16d11e2e3e3866f0f1627be298853912424d244f788c516d127be29c89212592278c4f689ef13be2d924f7c53912424d124f6c539124223124f5c7370e8e182c1ba87690996128a4f1c5391242231429c892113962d7a4efd2291681275e3968b5e939f19f459e49cb8d122a9a4e4c4532885271e04e80ba938b0884058814f2515270e1da845e8ba317448cf49c1852655ca4dfc7792be126f616f8d9687eb00dc01d803d00723be470983f51de90f8601b803d07c126d607582b6935f0aec98c49178f664a42272c66d0a8e113c48b923b0c2213944be49978ece0d2a1f0c43107c1245601d803d0e2216ba1fcc2af07f2183c0dc86d5122a265c17c8770803f007c9504751803e1d424d5c01f25bd127e00f849e9353007c51d48b3803e22ca4d2c01f17a1268600f952e8713007c1c444e1803e138218ac01f062911e600f8478933b007cab64997803e499a4c9c01f2469057600f815c814b007c0524991803e4f5a4c5c01f2699261600f93589307007c9514477803e11da152c01f054925fe00f929e855b007c1564915803e24524bec01f246525ee00f8d6292ef007c8ef4973803e474a4b8c01f23cd154e00f85529227007c489496f803e469201ac01f0069022e00f808a92d72b4c1918321164d259eb40892b9256241a4b2c77f2bd9258e00f8701058a0b0c10f8bd088f7054419a847a92c3046c0c6495d85165252296c5970e2214b24acc01f076648b2088c1270221173e02685ce8faf0b8c3eb406b81b2) (q (ReplayFast.packedGroup 6 0xc36186816a86132594a6787a32afe0c241978a58835306a4653430b8f1233ca051c7bd075e1ee41988cd9075e121c18586a30f720cc405a835d000a1dfc09d834101463442264c12b1961045e092811703210c2e35187b9061619fc1ae8005075e1dfca9385b119490c2e243847f09061ee455a80eb051621a439e835d000a1dfc0b5810712ca1e9418584c9050252bc39d85bc956b120c4bf467f851647dc33f473b8c820cc43d7469783da07cc7e041a981c6328a051c35d000a121c1d7847f09061dfc8d3833d04121cec34b91a102d625fc9d58627020e090c1258369156a028c20b81a89a2b3b8c7fd82d31f9134461238243049616f4a55869d0cb9343e0fa81ed03e62d848284d0da35a496ca624d0b824e3b6a682cb611a0934262d2870896c3078ca178b609a0b07bc0fb90428a573db478790d7219a41342958e4a99ff04c467f4d0183de0b447678a611e5a3c14024839d26ba546a67fcf591dee38fc8319069009203d406c839d03ee1faa036d01b00da3d2234fc77f0e121a7c32e81ab058d33f6026804b1ebd320e02580471ce5017e02f843399f23fd40f88fc080bf10b480d8c4900be10cc67e4c49885a406c6248cb7025a320c03682771e8d33f67168fc701ba09da219c0dd086a10cc71b8e2f0b522f3a67cc1ef03ee3f3a67bd375040257bca694ce180923382510ca211f8907ee02981fb011533c66788f5505a63daa3c4c789059a0b447e14cf599ea3c540f88ef099eb07bc0fb8efc8087010c77e4cf39dba3b6c1658ed899e30b341688f5699df126c676c49d217a10748554ce586620d0251ec08f017d28ae5158a3c99c3011c7374cd9a99e13d266bc0dd01c238e2618cc31141d33560ee9514995b023ca9c4b3d81c232b2096c12d0256048c7a24b3b967a2cea668c39906c5330e850909b059a3c2a2fac5fd0bea17ac6274a65809e299200cc019017532ee029808a997332c470b8e191c1e38740fb803d073a52b265bcee320363b6c7648e111dd63b8409381f704ed32d64bb8160996732cc65a80dd01ae381a65ace3101a23a1a659c0d901c2034c7044cb1826204947654caf851625fa656c0d31d79329e9b293611d3530c62f38c308d5f1abc85690b28d5f15cc2b790ae8d5b0edc27a46298d5e18a435640a3987a1a5c051803486af0d5c21240a3813a028c0b44c8d82563232652c69d138d328e06a8e869943189461e808a993b01541d2808a8eb3386c7678f2d006e01240928758992f325c2b88573228d325e89e856f226d325609b811e946b011c73b4237846e28d2649d5db104932461cb806c991f155c27a4c8d825e048c7a540bfa37e02fa643c12502663b4226ac04d09a9320e7108e2f073a01b263ec0e9159931ee07f811e98f303543f54007a4a2001c0554c7784ba098472f4c6f81da117a62ad39f286e0ecc2474c499dd601b47a84c478ce257f261dc67918671c544374847908e0a9c3af4c2589ea12549c04c19875212d45ffc13909e90ffe321865307fd2fa6352829a97a703745e8c7db172b4964a624b87848e562a5b0cb61170e07d40f39078970f2d8483781eb21312d860f481f703e641ca59ec1eb03ee3f4a59dcfdd03d23fd2593c1a123612c767ed81e91fe12c3e16682d320912c2e9cd873484f309e4584c1fb03b12c1698b8034862b0c545e54af78a724cac3fc49ab85e2072c51149678622478c4b386fb0ca256b24b3c31321da26aa179c2f305ce04a43a543438b32179c4b3428d857a0c641468343119d003e12f800e95e304b43f54ad3873209da47bc21511ed2b3e1b28034959b0eb422f4acb81a63a9a55ac59f0cf21972559d31d0f2506d63bc843107761aac47983d1036a458a3a8c04f0ea12ac60d181ba8c030e7c3004aaf83ee00e409694b0955b16dca829450954f01249d080bf00021f6a552c13303612a8e2db942b08d61c2254cc0e9009e04ec3d8427b834209ec02983b10b6e46a4a9e89732955293e04296408b171a842c54a1b8d42293a505ca0b14350f7680b83dd1c612a5e7d98ed705a23e9a520c78f151a29020d4c1a90bbd29065208a96951f2bc429e8af6951b2a3c29c853b15192a3e550853715292a0ea81848e94eb1cb4394872b1675286e50d8a7c94e72e1c29b8b9494db15cc79d4a6581ce022a530ca611c3603847084a6181ba03647714a5f86ba4fc400288fc94b306ac1168029058d295e15d872d0c71295602981ff0115293e06692c2949745c49644a47834a070203bc2bd063201da521c211060d290629e8a8e88a305dc1a3444b88a2112c045495f8632257a51ed3a922811ba639986e883b7015c0ed8c60947708ec51ac5a90f4d28c60418089056d156e39c855a945f03343af4a2b8ad615a489c4a1b94ae0c8c5304a0b9416286a514ca2917422d4c18e8b04945328a456f8323163d28a6190831f1599289652a831915950a16a1281c305420a12511c72d05c9257e15e95d727da178443988710ee2213442d82ed12bd288680885a92009287e15d8b1c943b0aec5954a1b94da0c7452f4a0b86420c7c52a49398f660d22282c3bb0a2a1412287c3bb0a1d1f0e34088b92ccd1eae82a90c105a23c623d3c7a7156a24e45328a0b15661f243e387c315462abc5588685002e29cc18a8a990a721fe43d5891f123622541e8877515060eec3318431255a) (ReplayFast.packedGroup 6 0x16c785452b8a56152c2f490a28cff0f048fd4627824e003a1e3c09b0175029e1e380a6812f25cc56780968beb508c4fe8b048bd3099c83845df8e0a1c0c43445cf843a244a007c2df001d16fe0248a348b6704e463d41f1907e343c81e81f121310bee09d82fa8b0302249d24557a02a34945788cbe8aa30824532452b8aa2152a264d43d25ad12be12e82611d05095e321865504ad11f6121824b0cb910d6321865504a909d64b8827487d31c3c93c8a3686b717c42f38bd8825b1324096432f8e9a1b643a742db8b2e1664629427d8346070213bc6610e1a4ff4a0142758e3a59ac01a424d8e3a4ee2122c97708490696126824480b30a2432d842480871ef4021876500b204e417d8089231e13d2057c12b2431025e01a897106b5010e2ae833100b2010c3dc87bd299e04e435684f501120ebca8f94d529a5010e19880970f721a8c9d580430c3a1c743cd85c30a4e190435e87ae80871ee435180af0a4e14bc64280af0a4e1ee404b805918324eac984842329be05c407980a126e6149c18581a501c230c4a418042834b10d42b58a9701ba3c8477d82cb1e2503763c280cfa35e4e0a050c0a1105e3c6c1689058815f025c33f40a385a2434a04bc331299e025a050c82f059a0b2c77b409780b21ee41d78139065d0186332809680bf2ec4ac08c5080b704ac91c40598f72016c02c813b19610166351877f0f72028c02d80590f4a1e740678ce5090a11f40b3834126ea080467b8709020e4e1c1db85b30c4a06949748c3d0482262a02cc7bd06624eac13b805b01461ee43bf852b299e05bc1a084850d460fa42ab85cf035e0a3c9ba820129a6070c0b781a3045e0a74124852f2b1e02840c6827d00be0374264805900c217d40c8882724a202bc16d8ca2815f09d42b58431015e397213aca0f19f62c0c34386a911ea2214b3b8c3680b3132413a84af2432016453080d905b6375471140dd967603747f68ffb059a3b8a06ecc49086a03746188e3687d31c6cabc853103861244044808527b901662df805907d114ae35187b904ee016c19893ab0aae487c2954557876e4852295c6a327561c7443786410c8e1ebc39e80a1186a13d404294d300664592257c039007a00dc70c4287a9a64e1c68442778146033e241816e814316244ae406d8766323a02dc7b90a561604641852b01461ee4351805b04e2155a02fc5e90b7e44bc1c8912a80b714ac3d0879d0f4a160405187b90d4605bc24284830682016c1db91a70c4e4bfc2e1864900be12bc2e995990d3d017e0b78483090a170c32392ff0d46177c143842480b7059c0b7852f090a120c1a08acb00be33c49b9806d083a016c264873b19720644050882b0eb20e8413b80cf1cc91ceea5d85b080db52440bc8cf100da016e02d806911f901b62648cf1032202844138829101252c439d85b100923b3202fc6a3156a12bc653841d00be189ca4692ff0b86536434f405fa6e6017c65b8fed19f201b255ac6a3156a0edc8d386270bbe4bfc2e1828710d92ad69b9805f292232dc55a806c959705e46594a35809a28d22abc5810aae2572096c12d1a163b22313c3b70c4e4b940428ca68a571ee42958ad30f7a2b2a55cc5f115712b4e19d852b8f7a14aa41fcd0f1a091cee2fa85e90fd114ae39d80a30f721a8c19893ab0c3a339429784830682175441f84c919b214ac0708191104e20242d88cf51e622b4c70e452b8a563ce41689068814313246598191104e20ac40485b119ea3ce40508f3099b313241a08cf10d464eac30e8c310bea17a466c822f053a466c02c852b1a0233fa02cc0e10ad6016490c4cd986821a8c66c818c907f017c8048fed1e9220fc7714cf1807200ec01b8e1299cb028c0b74cd9a31e033434f4c85a99e2572127c005049e32146bf8d8d1476352a39dc7bd0d461ee4198879b09061cea3cdd3ab0e3a4dcc2e193a70c824c1239dc6a30f720cc49d5871d0e761e6c9b9849108d64e9a3cdc6a32756460438e859f0efe4e3ca67879b12ba45a49d3915f0b791cee9d5871d0df6533c39d93a70b7932c610182fa994f0ea49534ca587821092651cf931baa3ce2641c557189f04ec27a85f381120bea2dfc3930b7d17a62f985fb0bd2313a47ec4c92432064467a88fd104d1f06231834285b70b6c8658f8305be41fa16dc7c11eda0b6c7b047c185ba0b8c83b47a385ba0b8c7e940a38aba028c3d181650d7a1f023d1c7bd0f721e8c19d8acb82760bec0448cd887f719241fd4ab58d46187467c85f51fe9296609281311ed91e8e3d18ce492cb024c05f48fd901216c2434c1090aa51e8e19e81888f3f038406983091d220b4c73347898b4623f234fca31149e13d233fc6bd2611173ea1283c5236502860508e6a8b6353f467844878092320a23fc42307920e321fbc0e12b6d0fa60708193105220ac3f485cf0b7d09d60248cfc8147028c05c80b306ba00143bf82750f4255fc243847f0f3a1c240d58483061a08b41fb83e90efe1c242d8869e8657037c6534275814602e424383af08fe1ee413a813b0656533c197c7bd09e909d63de827486130384565427581460fdc1f480b906ba001424383af08fe1ee43bf86a3061213d4042832b065e02dc05c834104ea0ada197d3ab22d219d2195c35d000a1dfc3d1879f06560cbcabf8a590e110c261ae80050efe0c222d8c10502d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c0a8967d1a76116429a862b091611844b883a5043a21b412893e729460b6e4f18d7312360f4416d42a988b205ec0ba85dd0fa60d04154816f1ad618ac24583b127a50d5e1268d5685b70b6c190924e85b72becb338aec84eb0c848db424d8ce60abcac4824d08b2131c0bd814f029a05e4999834105b6479413a81ab03be277a16dc2af0d26543c24593f105020d5a126cb5d078a35240a89589027e0b6c56586c5067609342b0954b2cfa273caa582ed02de122c05a83ad050233ca16dc2ed2b1204fc29a840d02f64ccc22684532bfe1b14126816f09164e746799439277a594450e846f05b61234385871299e705bc245939d28724ef4b28846f091a1c2c53a8d2f251e35cc48e891b119a45ec3a584cd170a2bcc46f8b40878b56241e24713985e31cc606804117e50f160fe824d283605ec389424d878a09341b481b7029e053401a4713a83605dc389848b075a52aa389c48b050233ca2b0c5610e251abe357935b1afe3f8a6c0c3a1074644ca6bfc56d1fc9144628892c89af3020cabe4d7394ea1e426a5d65312fd142628491e89a77352c69d856d0ade40226b8c6492abd35ae05a813d0115359672b8e330ae2396a64bcc97204e40d42b6902e9ac71dd43e940d581aa037c0698e9c81ab3f9406a8e889abf034c05f45619abe15a42b0900c9abf44742b2900a9abb03b41e34d5b824e3d2a6accc6f02dd355e6aa816e822f127408b4d55a86e122a6a4c453089a1f346a44d4b9a76444c2b8900a9a931ecc3b881fd8d8a1b241a540f1816a03c20ecc1fd03b135165bd8bef002e2ce269dd11d222a15cc8064d2f97762c5ca7f8b689a5b1c343a4482f88da123222cc4591a5d19be8ac866f0eea191c320882f285a31ba4f7c77b13dd345e237848b261e25fa688cd171a751c4e807911f0ade448a2eec5dd0e252b2e6888d2c88832b2c2208f4c9a7744047ff857321f534ce37886f90ed134be6978d330ad215ac8994d2fa05640cc2b390228fe73f9c11a8fcc88b334bc3f9445588b211540454d179a2e15bc2b890f89a6744ec2b991449a5b40dc8a48569229d17762ee90310ada40a23f9cd2d0fe640b268cc781240934466888d189a5f15842b28563204134b62b785712269259606989648f37337c7de8ebf0f363e5a66fc1330ae63eec4b28eba8e0b03b44e344c78f06087c3398705098e05ec66f4d19a07215bc8a64a41a55e22e434049cf939e29046064d179ffa15b47fd4a418a6e2902688c5610aca40c24fcc9f9173d343e33991e09a1715ac2b891229737191c32786d296e336b4af44b2f96e2005c5974b9798722e5c00b8b4a93f327e46254b4d988a2e6c00b8b4c9a13342412e82611cf93426740825f1f5531de63b8f0304be398a682c32903113406b3c8c6099ff4fb48be9348907f20fc5764cfd8262464c9e44cfb8f2a246c8bd8b9f27da2aa267cc3b707661b425a9cba115562d4c6078c3899eb33d45f54cf79cf6097c7b24cf58a2a309a679c6930855339628a8cd9985658dc6174cb985061a540eb81d3258532de002839d0722378a4c0c5c7130132c602780550845329e349917699471ddc39492cd2449323e5cf8b0329fe2d42338c6712bbd27264e486472481321e97788c0990b181c61d4a5ba2fa1e2a4ebc2bd0642296c91589231396275c3c540778cd201da641cbb7063e2d92628cee71f9a0b447f84427809e109a624c2dd27412f96758825d04c23a623fac0930fe903a607485e897b315ac0c94baf91f61eb440c4ba381f2512255ac3c11745258e9c9882a8e0b1c144b14aad81a6064a3fac0e10fe920be38d8ab482b7056c4174a1d857a28724e4c6931391044e099811293831f345d741e58cca27020e8c1e503a113262648db08c2f04ac64343c3840a2ab21b3c3c306cd17562c485d48027185c0094475879211d25d8c68726292dae2ac943495771c3455d44e18fa213821c4c73f0711195e7a4800f1fad1936326865708552d86130829781aa030c937829683e32d840f84b3b8ab2108a582c785032204c47884aaf904a20a492c80c31d4639a47618aaf1d692bc64128784828f024c0a3487981c2520a3d1c57110f10bd67738f4d1fe203d43d182f4951b3a2ca648e349483273c61740598d42016223cd60f08f116b69f185ac92e729045468aaa8d2f1a5c7df81ef1fc125ae4b58973177a0c745b5497392d62c620b0d4ab050205821adc35b12e52b4e00b8b428803473c8e8840090831c6c97d877526e205b21eec84107af0f5c1ee4acf83720932565c131024a3dc255ac77525f64dc23cdc12512c90b1e1e0879a835752bc16381ab04a128de51b9022952f3c7c78882cb1df1298638791bc946f38c480b937b1d0d004e0dc8012946b4f44355498b8cc219943d3497397ca2f722e1c1b70b8502b606c80ac8b23149c2c846d987661b624aec0430aba0cc499448fd8256049476a486f825604c478b43d787b60f5c71745b9956216e432e486981a60364706483f8a2a2bea417c15f058600d23cecff71ea60b7c7ef41d9834e07623cdd57508491dfe1e0951486570cac85f4759824a04c47ba432ba0ea171c85541a9865606a23a7c2fb06891d3650b89db0a2a280a39ec515153d1cee03a807109e91b6624084f48d5b07cc90c469fac8a42fa2f4c3b308bd028e83380a31e69109e07384268a97) (ReplayFast.packedGroup 6 0x1e343ba91590cbe075c5cb8b4d0e1a17c434296211766247c17688e127d60d020ebcbfd1742305c5eb8c390e4a118c1dd89ef116a141a0d1c4631419016602c816a822b19e42e140bf86821b041a2409b973e2aa41088b9f1896310c5a886851209016602c816e81072e7c08a8c4a80b3026c09f853502a2020c0a9817b02ea05e40a6800f026a03542458059017e0d9401a81a314521dfc111916903ae54da0d1cff91eee3c6418494b4817f312c5cf899d05c21f4c181862b16061c4c4b8405989160354351805907a60d9433f8035017e28a41538cb8817f03547fc90e921d6244405f8b5280b3312c5cf899d052201641818b02826b4ccc6258b9f1606045619082bd182a25545fd40d595520c645cf40bf8e4233ea041c151001e35546a489f9141d003e0b7800f08b219bc04140a3aa7a49a2007c00f06ae177419f833d0106582c3c6877d04c6035408a8047014605b405f849301d6408c8158fa31fe21904323867b10da035c1cf813503460a049b183a51f9a1ffc0f787e881471774131833d1a760cfc3c68175029a07ec16d8d1118a20c3c2b980a281ab05ac00783570bba0cfc19e80830f1a1df40ba88a1082e106c3ba828105ea32cc12685710ade296406a8eb885eb03ac23e83c6849b28dc1eb856d04990b6e1239268855304a41d841a3840254f482f91a9056e068ca9b4003a7422a9c3ed87ff000610f214bc0012431035651e82a880bb07dca58400f81060d5c007817502d5003e688878d00ba098c35781a9022a003c69d826101861ffc92c882501aa40ac7a681290fae3f6c8d98fcd0fe607b414b40d5898e0642007c5dd02f60cb419d800e80bb017406a826382f2210206ac5dd067634ec3578d112c162b8c3c681a9114203541319299192e07d416d856d1d0e3d2413080c3052e04a43ff822f0fae46a47eb42db83ea3a24810826101861a9442a880284c70b6c2b68e8704c63f2216dce891f96098e13081ed046a0a5a06ac1a90d5e15c430b856f0322098c75c405d8d5e3444b05878d06824dbc0bd8183062e228406a805d192e4f9c34b82db0ada3fb41658fc885b73f2c11a82da81ab06a406a856d1fda3a1c17a865685b73a2481086a505b50ec609a8f44874b00f401d8fc681ab03547f28e891fde3d2c3138fd886db04c40928f6e86af020cb058d56817f034c05f8cdf01263ef205fc0d3017e337c09890da862f15c42b78eb91f7243440698c6485eb3fb409a9020822b045475f4083810605aa007c4410f363e8c811902b1e9a3fc4745839f03e6003c9b18fdb0ffe4f9ca8e803b1f990b7636182af0e090b6e06a8fa11fca0a6c937936283f711041d88d37204638d4546902b1d1633847f8839f006e0f745e981f708dd045675d85731d1503c64638a72810705bc078808308b20fc424540f1810603c435c816f078205e40ba814d029e05ec0a880b70b72177408a82dd0fa61d0c16d833f027a0c5c0fd838f074a264493480a306ae0c2a0fdc12d027a34ec04581fb03c60804104848707ea325c17a879f1b02486218bc12d027a34ec3bf85bf14620adc0fd81e3040208241fa8c9705ea1e7c5829219155e0e8418b42db8bba1f4c69d8d110d5e0d040d482350f661d8c3ad82db06da50441e242dd8bba0f043498c47084a28e48b480350e160f0434984251a763444357867123ca08d42e98cb90a564fd4512903b05c63d6a08acd3b0bba0f0408a87d305ba0cfc09e8a0b0efe1a84152838f074a0eac1fd8991050a1e9c05083570a1504563498c47147200d408a870b867e04f438546b9810603c435c816e8dff509455895368553382c71282a901a64e8489f46b982f205d40a6814f02f6054405b85b90bba34ec37f86b9067e04f438587d309164e7438b836b0ede0824045470b87821a4c62382b3193a109235ccd110bba1abc1a082350d721f4c17b87630eb61ecc1b681c30e151ae62ee83c10d2619c435c842512161814a08870b8e1634542b68fca8e1715c42b790648dff122c1b2836b006a045419f813d054a282a08ac341022a282c65c87d28b73111c6aa408381e2020c38584588107020c0b7446f83de2c7464b827b1f99045617b87b31416016435083832585020e0bd80f10e1605e40ba814f02a204fcac583c70106020408a43c58fe615cc83342dba0563afc30b819104c70984649411596ba17746888d3b0d5e06a408a85350916098c3e982dd0c5608d423086ff08de0dcc16d841b082e16e41e242db9ada016497382da84c7122c35785dd1a76344434987cd052221b421280590da20ee41e18d6d04c608d41e2c7f320ce15cc836426394ba0c841318a6f15ee29e208ac3c5091608d408a87d319ea18ac1498971107e1c4e11186a1051104563e6829100b2045441f831d064633945be4291850247948b441158d2621b402c86d1107e0f0c13082911d1e3a4c08a8e708e1735740b744c7826604947cb43c58e7a2a221d8c441196606444129259076215cc7c78ebb1892434a1d8cd65298a3afa1abc79f0ae62c1486d8f9712c641b2187d0db059a3cf216ecd3b0bba1abc1a081a90ec6325c0fa82dd16c23a2a16ec1f50c2e0644187882b04c2214c5f48eba8553393472982dd1c49093671994c91d1103c65ae824d06ae574c22c81790bba0aa419f80f10fa60bdc17c808b0ec61d4c0bd8d3b2666)) (q (ReplayFast.packedGroup 6 0x81466541bf92e60c64463401b837e006c0cd82570ec20ab4029842100aa014443b93750b4632dc21088771a4a074468f45a380aa32dc002803d008a014400e9218899300146a885a91b85108621081f703d6359a210cda503d235d2156c2ad003e05aa156c257037e066c156852f0ba90ab604c852f033600141ae81bf0c96194c2d085a3291213bc2788b99055a13242109371107e059a12bc1bf0dee1bbc00d876b039a491412b458b8166109e0b285de84af066c27881bf0dee1bbc00d876b03360edc4be89b084a7095c4d0401b813206fc9ba820703361d9c09d8005007a0d743298643003650744d48925196e094c21383b307e6509c1f5890b1bce00744c84427833606fc103813b000a0d743298643283a26a43b387650c961b342c582b684a706fc00d93750172095a00dc1bf26ea081c0cd876702761d94002803d06ba1bdc2d085a30dde094ca4484ef1732109c4928cb71306242c4cb801b01de509c1f58de71323264490c49a1800a167c6e38e03193228ec6b049978992066a4c1c0eb0031094e0df819b0ece04ec3b286f70c961bbca0a823909de109c26442398766160c9d141f99b8e33741698d60837f02642978099033608e40df83b30b3e169412981c1086a1f34a324131800a00f400d81312a0e470c66241bf833608e43b0800506ba374c4888765007a167c2d085a50b461bbc0f894891732094c0e081bf250e07e411784351ade02c401a80f30aae541c0988cc519b651f466943c5800a00f44c14253833608e43b28cca8473190c0cd864b13420ecc4cb86cf0472356411c819b0dee1bbc4cb876b0276190c4d086530caa138c2bf816b02de357412883c504061d4211cc99703361bdc377876b13420ecc321864b0d9e19542c18c6f04a508d611a8239190126864cb86f70dde1dac32186551342094e12a891304a526860cd89970dee1bbc3b5944f0c861954128899da6e213224cbc9970335264609581251979260e90c8131825604c241fc179099104c60988cc684a719543218253000a0d742cf883e80b7350466e805b1a39258e68f96432ad21e9a485c257000a167c4854237800a167c6458d51046e370a49cc01b1a46036c63f49138b4a0b82488c01b1a62038c69148d391a6531c0f68d4c9217347c6948c7f147634f2306d2490c1a4992469d4c71af5228603a806f08bd20fe6eb91510f4d20f63258643107d1f9e03a807326ed07466908ce3003a001401e94470fce20f4a7281d090ef21dc692812719c521de092813119cd21b66558c9e90ab0eec97c4853a23615cc89046b38d66482a420c12702623d4a41fc4b3107d12364b8848c907f33e45ff4021805600840148221134917ce04385f290071e941a0436d9a8a2fca154c2a906da356c7f7415f8bea057c01a47f3807200f479947d790d20c0c71c44e1856601444d084e08f3f19246fd4489898a0a04244470b89be04f22e9cb1b0ba62ba2376c2db243d02760cd848f0dda027235bd36b0e161ada30bc411031904a630b812882b7056c4c1430993c6477439491c68253323418481291d910aa609982a88f37181c619478d8092011c73a476d961e3bcc1658f0c8e7b08140dd47198ae61802385c5690ace3fea378d103093a3dfa2e3d0111442401c7ea85c718991b5e0d98669047d1b2629b84310e311b0e15f82e48d7313344f946b7a1fa15cc800428d851a575a357c6190f9a24e202fc5e100bd1a5e2f389f68cf71c3c4f946718eee1a3410788e280831c34020466f893212847bd45ad8cc216b230ac61506de30ea285c5e70a15195e2cc868b137d184651891a686671cac30842a18652472c19982a122ba4af2327c7330a49017e90f805e8c231cb4308428d86360a3213bc5f104ed191e2cc8ca280bf017cac1460da49659f21c1c69907061834ad84627831a31ec0c5415d82ba244a309c137278516e619085b88c231c8459f45dd95a6306a2e9cad5002e2c5a2e7c01714d5170e09f80bd021a063a2dfd0f521e6126c7bc43e9857a0fa22dcc31f15a115b65e280171659100619184008a57234cac3451b857e4c6228bc331266d143638e95fa8a17588c46981e48a131a64ab745078df61db2263c32906221bcc90d44878be24cea237c0cd145e58ba220c7cd298510f61b48d70884b0cb4ade441b81ae53a2204c733057e497a1ffc32114b624021fac78b22fa09d21eec72d0d1a21dc45543d7991e312a1e2c64b160210aa141c6470c9e1b320e9c1d305050ec637886f90ed50e9628d850c86af102422e4317945243ba187ca0f1862512a184c617191a3b92181c86901a23a3217ac00506ba0ffa170c20303750b763658acc84470b74515822285bb28ac81842db8c26184404540a7844e029a04bd3c123c608ac04b4263888e1a4ca609438849b03bc36489c2844740e42b3902883af2e1c123802b2a49053635b82dc828f051c36b9362826b1e041e585cf1a1d026e075847d138d003e996800f2aa21dd43c68d1723d1020e0a8816a80b325c49858034801f05ac0a8816b027e003c09a81d700b2088c0a68c4b0136020c547832d2b7a0a9c64a83408447035409f9001032a209492c8b9f189603541818b03019a3aac06980c2826b075c09f800f0269075e981805980b2145c0eb816a83f70af450f41d7801e14d402c850902f604fc5718a0f2c16) (ReplayFast.packedGroup 6 0x391c06c81730baa3da2195c1e321360204044808512de41d40258203208a00ec7f48e4701b2190c90c419d9fd2391c101904500760204044808512de41d40ce820b217e078c853832b1d4217742d086548bbb0e841cb85dc8cab036483a804b2431194e09983a30ad25012195c0d920ea012c85f808f04ce52743ff8839278e073c17185c506563da419b90b7026659b2325c93b215516962d28f0a8bbb177485846438b423fa20dec1bd1ed22fe47d88173068d18e60be83468c67034ca7844d583ee1352309c0d901a6391c9b88ea08bef04ac3fa45df8abe520a0decfe90abe3c2c09281bd2711177620890aa8bab3c2c2e3c785104e16fe40494fc8b53038406990b10ea23a822d2c2cd2141168e20690aa8b4304ac78542c99b2603b41f883ad0b3e591c16483c928a24e52164cd9301da0fc41d6859f1b260694164459f85ba19b4a93458f94da3d022c6c57321b9162e2b5856921a109c605c82708adb083c1498bb08a5720942698063032513fe1308cea89d33a6416f8e7a894f310c26682d8887313b4274897c8733149c2c743158a56588a13bcb9306322a7a10bc4ff282501f603e940c821f0dc429792e280172b8c263872b0eee15b400589d1139a274ca4c871b2af22be4507921b150e2f7429d82d9241a247411e864f16f2118c18a400b801659d400b863516ed002e00584cd021e5264abc95451501043ea4c810e80171cac0059499021e14ec906891d119a19ea087caf9179d002e342872b125a19842f8827726aa500c29d890f120e238444f82170d520e6407181ed08722264441800b06be043c1a8834f094d15b659b94990e362be4598921b166614ec26693551669155e37f94250402578a2a9c5270b19131e5e3907b17922f1c5718bc5165a154c5b78151065245b42638af914fe2f0caa28bc08aa715b45718bc68a6748949e645078e721c5c2358262895f1cac6a3853d08c645ca1c6d5c9299e0e32119c4af046513961db8283186913264bb943f006910ae107842a88fb1c9c9a044798bc2179c9f444358cc619ac561442b8b321a2c3f744278b7e19bc3784421abb223c2010c5dd17150016002802087f3001435943c5800a184a04dc005013504d60028134829b00140a643ab800a11f21d3c0050e090d6e0028d1886af001468740a3800a028a181c0052785069600281a484f7001413d42f3800a2a8a16ec005138d0ab6002894c820f0014083429b800a525a12cc00504b10a1e0028804850b00143aa427d800a1972131c0050e11095eb4088d1042d094e17889ae849f1a542fb415fa846057a11bcb35002e2dda11acc29168a005c5c741f9aa3231aa0f8c6f30a0d074608d870a839b145436441b586ae108a0cdc2630da9007e15d801e82ab02a4181413181de0b7204cc0d10fe102363af847880db1c9c179405b8cc606d2021c01b0c71007e19189aa803b09f4142401b8c661e5a00ac717150500263e583f8800f1f442724005813200142938007003601c403a806d0335001e00d87e700aa014c02886f70e06167c2d08c130e762e244f889e513ce27a42f2947b29c900160028ad7003a0014003833f00124dd412940098036192c32981cd0f0e56fa003c0050b3e16949a98ccb0b3e16949a9833f03f10016002803d0caa167c3218009003e095449c808d00b6093c11b82350f4e4d441ce801502aa16a43518c8119820a6c0958851000e511200fc009003e149c002835d0dee1c0c37e859f0dde07440f882ad011a0a1c8d9822f22ea02240b280b10aa6177c0cd80f3199e32dc6b780430d4604c412b4043996e066c00d800506ba1f4c9cf8043122204c42ab42ad99960746a27801d02ca002400f864b0caa190c12881d10da20fcc9b8833b0315074632a864304a2007c00e864b0ca60744a3283f3074e4dc421541d1803e19543218251003a1bdc293801b0c960cec3d787d30a660ab2004c01f003a006c004835b0b4a167c32a864304aa28440e88cca86b7006c2cf85a106b6081431183b703350d6e32a864304a2007400d801f001214bc15641d18036167c2d094a70756517a00fc01d0a4e192c38186430dde007c0e886cf03f2023462a843483a3006c2cf85a103a2187200fc64b0c861b4c00d8b711c0237c42b58d40803b007456b801d067e167c2d281f926a6007c0b342f582761d420aac01b0b3e16843d3815515722ada0e8d5cb03f9016e32a864304a200141ae859f12c50076298819b0a4e006c02d883d003a023421a80b1084d02362cf85a5038100760cd85270036016c41e86430c96074467c943d288e007465b808d11a60f1412bcd29197e0b34692408d803604ec036c55909e9016e02d852700360bd4a27801b0a4e066c02d87d305ea04ec03681d10caa167c3218251011a093c12b823500361f4c0218ac0811b066c293835b0caa190c128819b287a006c293805b05ea24943e987a503a232dc002803d06ba167c2d08911084212cc9db852f00860a2ca2c93710176023426480af1a4621b42e344c9998a33346558c9a8843162c4ce405b86960744321864b0d9e066ca1e8cb70a4e195449281f9122610d48fa80b502ca17a4a38891128b2016a1adc3b3273d07460cd801b0b3e16841db9377294e074217ac8030fa50ab69b88db084af0bd400d800506ba167c2d095670992370c1ad8bda83a3))) (q (q (ReplayFast.packedGroup 6 0x14dc9578515116a47cc45188c116ea4db20aed07b00bd04d62358483098501e6345807880fb579c8ed838b0706075465d811b09cd01e639881cb0b99017e03e855d0d3a145c198854f231e01e4ae895c90df2017c50796332536310c5fd8b51187e1f0460a405f8aba0cc4ae8871f2b921a7403c918f0a9e145c03e813505b2017c0ae834f05762c4ca948c0718c6129c0e582f1126619ea02fc18f026a0cc4ae481df00bd0d3e2ae8517026a2d9202fc3310d3a01e42ae85172ba21c7cae4918f0a9e01f45898bb72a522d946038c630396129c34583592102172c02f86d8862b2edc18c8ac0831f0cc434e855d0a2e574437c86eb2b92463c2a780cd2b7a062c31385b3031d04d609a855d0662463cae4815d019a2574ae886f90dd61a742a785170c4e063e240867522d2123a0aec0cd23fa11fc0438626826b0cc4ae4869d00f201f40ae8665069e0a4c09a82a316520c545dd413586621a7403c918f026a30240c78b40826b157428b83310d3a01e4ae495d112ba05741a781350df24b740c796331691063e0c7834e826b0a4c117853706c20c7488f90a5099a466c63381cb02690d865af8b69099a179c85a861122950d3e8c783312ba21be4ae4869d00f201f41a7415da31e0cc4ae886f92b921a7403c807d02ba0d3e56a8ae915e62c3458b877b068658cc2318afa82bb0cc4ae4834f16be0cc434e807916d2463c198869d2ba21be4343895d0aba1bec2f38a6b1682263c2668a61121e236447083c32b52567c4fb87a9038a0dd459c89df156a57d41b383c1085a05743148b4904ba0d821e1c5e711b22384acf89f70d4e0dd459c842d15690d3e19895c900fa0d3c1e18a1505450f0e1a7818fa31e25742ae83312ba21be4ae4831d031e58cc6028c23099a0d8629b911e86b30afc18e821511aa236c8bd87e110ce237c13985c305d5063e15f831d042a1a1c92a85e72c46072c09f93cb11b604343f09549031d0d3e4ae855d0662572434e807900fa2eec633831d039604d40efc1df23360d0209acfd5210a15a484040058ce61e040028134865714bcaea42ab817214bc9524283857e1cb41fa424d86ca16241fd42258a7222dc48f87f70a01081605c917e83d713b424541c390a6404a0ded1db267e35e452a40b388d61222053c0b3014d06ee1ac84c4833b14bc02c40038092035c001406b9d5a01ac74641559616042a035c0551d6e014c74c802500e6055474a81bb250e08bc2d381bd1c1a21a4736816f033a3acc1a781c303d6079c1b08ec700760f4c1ec8ebd00d609342c18ec08387015475b8eb3072201449d78e7a833b014c74c85b71d8e07ac0ce41bd82aa3a549438073004a06ec0298e99048e00ec0f380df1cda014473d80551d6e06741128eb2833b015475b80511cf616dc6488ec682ab0b4c736406b876a078c03581e71d4a00ec07783eb1cf612741da80ef07d64e0473d406b872a07a425c81551d1a04ac01b87e51102494416887eb00d63a5400683d3040a02ac11783c303863acc2d3873483371a4ca1b4169850658a2067c81d102622bc295403b85563a840cd90b1082200ec85b80cf1ed20aac750819d1f6205e485e849b1fd215a40b48e4701b206f4855419d85563a840cd90b11fd205a472380d9007642dc0678f69024a03e420890ab1aee523a0cdc03b216e033c7b482ab1d423fa40ce8fb10e32066c676419d807642dc1cf8fe90ae605a472380d9019e3da41558ea102f242f424d8aa482d3168401d90b71fd2033c7b481250656204c412816905563a841958819111a0674208864b21510cae067832b1ed116860678f69007642dc1558cef1d4105a685880e129b900ee7f4803b2162033c7b4812502d2209c070819082d320241558ea10b423fa401d90b10ad642f40bc81691f6100ee1558ea10076168a2d0c2ab1d4200ec2d090b10b471d4409d8cc28b43033c7b48f0b01ea21e47f440cf819e3c2a24cc4991549033e1558ea102fe42f47f480cf0b42168c85b85690329168e7f4803b027216a22d0c0cf0f0a3fa2067cfe905563a840b880cf1f610aae7f482ab1f620d1c0b98f6901a617522a5cd7711f50cae47d8f0a859304944b242ab9e163fa4101c12b12c906f61ca8aa48337126c2b3860082d34e0c785403b8b4a00ea040c04d007a0e44a02403ba1363fa40de90b101c2082c0b4819b0406411401d8081011202144b790750096078c2d0921710560aac0b2854b1f610aae3d190ba837b426c101820b02d2067434f90a903363fa485f8081011202144b79075037a0aac22f83d3059242ac1a792e129350b2684d820b02d206741018089010206f47f482ab273e42ec0cd9045007602144b790750096078c2068411217a3a842b280d30b425012155c20304161a7c854819b208a00ec0408089010a25bc83a804b217e078c0de86a3250a1a4c15583c70c264dc47d88ea126c61ffc43e888b0fd2526c3018125026642ac3a18f69183242da0cec1bd286e1a4c164419ba17e06f41d0839d072e42c485490ab286e0d540cd4169a1363fa4101904500760204044808512de41d4025820b217e391c0ce864302d242f40c18ea106560e841cb85a321610cae06c81e317a105a684d8fe91c8e0364101904500760204044808512de41d4025820b217e078c32990b706560e7485485dd090605a22eec19d1fd2) (ReplayFast.packedGroup 6 0x342c807403f807e3fbc7f685671fe50516a0a83b52ab1025604a8215042605121e6c863144507fe1c581fe822f0ad408b41c78272071a1e5c60b0e6e0fba1e4c68d257d0f0e18c83fe86cf15f42c385850aa50d861b4803485c752141fb86aa800b1f4422b40038006001216dc00308710676001819c8593000c26442c78006245a0afc00302bd09160018244856f000c24642a580061bb20adc00302b50a5e00186ae812f000c04b426980060b6a02cc00300b1003e001800e84cb000c22a408d8006023210cc0030be907760018cb4839b000c225400980060022003c003000d071e00189588347000c33e412780061ec208bc003093d029600188b28117000c4c9407580060292039c003079d01c6001898480df000c23b406b80060a9202fc00312f9016e001897a80a7000c4bb4051800625c201ac0030069013e001808a808b000c3d9403f8b16163486a4027804e447c2b99116804f15a4b2a4025a22a342c80640239f323d4c2b98f9480331a1451a40038006008c196854d2ac9000e0118003088a0064013872b007e0094027805112d2276c34684230f32246c1e8854d06c2061c501813f034500fea4c8022804f008c2a6805306ce26640128019007e559409f832d12ea0a0c4a9402580a6006429a80250a7a00fc09f81512aca2664196897529fe254a012c5350032013c028806b06ce061cab2813f065a0f32011c053003201ac0378027004601ac0228ae31405008e00c80730e5601c4231805b09560064395806f008a2b8c0118777004a017c48e82bd0af6289c33b8371055656d202dc07100de01145718019000622844ed92ad11722484340878b0636016a039c04515c6014c4fa407186ce011457189b880df01145718a1680d7013c02881530aaa061a02fc53b0f1e2c8c29940558a72321c2ba4053913a0154022c04500a6006202ac05500a2156400c95172932014e1b3805280b70f0c4b44045800601bc03a804480a7263c4dc80171491011638d921b25ee117a01fc04f00a2061a013c53b0a722782011c69900aa014c9904019804600641e48023004e2b8c52940278046006401387c714a5009e0118019000601bc03a8d6308bd008e00c87b500bd00660ae918d14a5000e00c81dd000629141b389ad130e005c16c8ae3147d000e171804f00a201ac00180231ea63e5459e83d524b2209447e81908047008c00182e303ba32c4027806b00e201540288075004e4c042aa8b3b065a255c4a9895b259e073427a894f0eea0b1a013cb3d192627fa001c02305c632c4027806b00a6009c001817b1fbe0b247d64003804e0b8c027806b00aa014c028825f00760ce401f901f20521e747fb839303d2049c001403f85c6013c0358055008a2cf409281911abe209400093a1038e0b7c90c90cf07264362013c2e3009e01ac02a8053008a01447ca8f651f1a33dc06b839300760ce47a98f750eb207a414b8d5e80470b8c027806b00a60144013826500463e1c1338f64804f009c17181dd196214d4027806b003201bc02a805300e625b41b393010aaa1a1c5f289bb1432281401d821500b60adca6489dd017239541338e428047099434282e3009e01ac02a805106ce4c04b1e813f007e0c8c10c90130046214c4cf403f85c6013c0298265068a015459d930106ce01ac0388075022e008c27a87670642142401f91111302422208bc2e3009e01ac02a8053022e099c190908b212212744cc411785c6015402790132222448459e811684cb1a1401382e3009e01ac0288367129658f409f894904330c7c4828f87202608640928d5e83bb1574658402780aa013c66a4019804e0b8c25f804f00aa32c422e81dd12d20064211855d14a50066027805508ba0f2c501877903ba25a41dc84ab13b61a4c658853500d601c4037805300a201cc03a8f8722363744844911101ae09a413283932ab2251400c866b1caa1fbc1ed88b90a02118c5d78f2a88470c841b389b887eb149c41a43d9841e195a013c055009e009c29a8422804f009c17184bf0662294a013c2e3009e0c6c02a8027196212ac22e83b9079612fc524934912360f442a68a03142e1d34477855913e9009e25580550e8e0c6c1718027009e01d40da860f06e62b8c44e83f512360f441ec852724990fd691287950e5627a21ecc3d913b50f364cd897929fe255a1e1c053009e495a171c3c319620f3447282e307ea0d9e194836685c7285c3a1807100de014c028807300ea28fc3e98c3d0f4a1e846508a3308fe179c8478f9322320b8c4c743f593721eec5298017131d0f3647283cd14921ee41fa447f80aa013c2188ca513b50fd61e18a3f058f294c50b8055009e22744fa8b23123e246c42683d107b2276c29782c7078219fc1ae92f1144e31844a243d9913a27d450b92af16ba280a1e6c3c3196214d402a804f0f8e292450b87b70e8e294c519922512360f4444e89f50956276c9578a03079611721e4c7c914a50f0e2a68cb086cf0544b1e4361809e014454d42878e6227ea0ffc45b267e0edc8ed81ff0e7e1a64ad6846b13b204e4045954d08d6276409c933f09ba1cfc34c95ad076e476c0ff808b08a611243a8933d0eba193438e83c9079a098c143803505862daa1accbef18124abc615434f899a14dc231867b1b4624aa0efd2af0ef20eec10791c083ab03b405d418f899a)) (q (ReplayFast.packedGroup 6 0x28e039800119d2126c24e8dbf081a36ca039c0391b6e349c070800119d201cc6df856b296a3322039c0a302f201ca051c0731b6e00046748ca9199203d4060808f191205946de800119d203d46938db701c20c92039cdb7000233a468380f900e632a404980c080e7349c0008ce91a0e36dc07084770c6218ec06b882100e615c43d1927b104a22f40518db3083a36fc27b854127fe0522051cdb71a4e11dc3d18825110e166c2cc839306f101ce01b8daf00e6028c6dd40d7904e349c0008ce91b6e03844ff407380e6349a060c0d7000233a402480af8b3a166c5da40739b6e03842b98cc9000252d46744037806e127c693800119d2332407a80370b36165c039855f2906018c1b14073999201cc6db83b3000233a40578d95027630943b28dc4815f332401b800119d2166c2cb83630e6a37549c0839d1b660b7c24a8dc1235635a2039c0370b36165c66840698b3616641bc403790f620440008ce929fa3322000c0011b5e00f42ce859b1a4e332401b8dbf02fe05d46548d07008e034c04980f70faa2bc201bc03700d2157c6938c750ad615a46db8dbb1b8a0ecc09c8bff04b2047a01bc0691a4e00046d7859b0b32165c24a811d00e636fc2b48dbb286600da039ccc9000236bc23b859702ea12ec6838db301ee0552034c0731a0e05c465480011b5e01a46dd839b1a4e11dc2448881104e2ab2039c0011b5e01a46dd839b1a4e3324244939b270501a609c806918f6341c6938cc9023e03cc0008daf08ee01cc6d986331952104443c8db680e711dc2cb815480d300046d7859b0b32165c24a84b5006f36cc1c89492800300dc6be80011b6e038c23b807300d205c40b981751a4e32a46d586b704c2569c1ea407380e601a66838069199101ce0008db7006e35f42cd80ff02e616cc0b894331b5612546548db304c2533420283d480d3349c01b8d7d000236dc07180f700d2024c039406981ee349c01b8d7d000236dc071806900e732a40bf8dbf0ad6520a034c0011b6e00dc6be84770bee13fc6df81811b55000669380011b7604e41d68c7500d2157c057811f00e62ffa057c0011b7612cc6df85650147120c6de4069999201a46d980371afa037c0008dbb08ee064c41288870272166c2cc948301e6047c24a837e80d300dc6be80df000236ec09c83ad18ea50cc25a833701e6040c08093910bbe3322000c0390001012e293816e800300046e083a3006e35f40fa8d2701be028c6d9840d1b7e15a423b84111952011ca0240019a4e00dc6be8c75009600046b480691b6600e405181f303da36546a78137034216d42e882f3060500e601c8cc88147013406f8477242e20ac3c28cc880d30d5420793b1015d00060f38000809700dc6be8d2701be11dc63a8069072a36cc1aa840d081e4ec46df8569015e35a402580a2815f50040d3840704f9028e2ce8599039e097412f8dab02fa32a2000c0df08ee16742cc8001195205fc0be8dbf1b5615a412e81cf009720ec0cc4001809616742cc825f039e20dc41c87db0ffe00040604037806e349a039c2591b8900de01b80af1b2a33240398dbb038e08040514073806e02bc6ca8cc901d60b446a78dc50d9606c445f848d1b8201cc9c2874302bd06c66648477105a203c5569513195205c46834073999201cc6ca415f88ee166c2cc84d7114e4974443882906f22ab46d98131882232a2075c55f0ade36f46e283ed026102be10380ee80e731d41ca8db300e6028e1688d4e80e70d5420785b728a20f9c0514037806e01cc24a8d271b6e36ec2b9839f01c236ec6938477036101ce6938db7006e36ec2b980e108ee16742cd8cc9007202bc654804701d603cc07f8d07012601ca075c0af1952011c66480391a4e36dc01b8dbb0ae60e7c070847f1b2a11dc938847718ea54443f48dc103de07a46a7827b1ad102be6648d271b6e00dc6dd8573073e038423f8d9502fa36ac057811f010e129c0bf8db30aa60d541c6815f019a28a2057c039005e09e46b4804b03d202ba039c7d52c0500de693847f1b2a36dc23b859d0b3604e41d7837b1b8208242a88073195203ac0238c89006e023c1d0811f01e610e466443a18b36125425a8db3195a1014a66437b8272038423b859d0b3607dc1d084ab1a9e08040278a6501d632a46448047006e4ecc047837b0faa03cc08f44ab85a23322253cdbb1b6e15cc070817f093236fa077c3ad01de0faa24fcdbb0b36165c316448d8b32165c3a281f7074617fa244c59b0b2e0d8a240c0e117b10dee25a8db3009a11dc1bd839729cd11fe19f8dc486f7166c2cc8495096a36cc1cb837a88ef349c0958cc887930f244a1850288af15641c581a32a9a01f222ac0e1290d112e2f881b30b590efe4fe815e877b0ef41df87d488731f64a3744238a7210c400c4401852610021fbc22b02ae478a1edc42307b60a8c56d83f715be133429d843915ba2ba4b3a8ae509f64d5456c852115c110e621c8ae52c762ba221cc3f715be0a8c56d853b07b613349aa8ae12a622ba2151c2a308472bac83d8ae885472ba4151960b0a622ba2151c2a307ef526457442a395ca0a8c56f8ae907b60fdc48f892f17c62b721fbcae907b6179c56f88e127de1dd456c42a395d21df4151846b0e362daa1f7c52723b10f6e5748ae315cd0f3e231853d0c8d0e1e34c8386820f041c0b34213a22e) (q (ReplayFast.packedGroup 6 0x3cc29d8aee8247156434d41178776145421895c30449042e6848fae8207268c82782d3218904060a8816c81ff1f3c1cc40fb96920bc461540f7989648dc5f94025804a084c2b18565201103d626f84db00bd009e013900b157e403a079cafd0a6e2bd2077c7d3002102062ac8080806f482401b4081871607fc2604075a37a4f6496a4015802a14bc04040158f9a0ad41598075002a045c051877080671834b3e4015810e1f3415a82b300ea0abc1538645014600543b881f10c1e0dcca55802d00660fe4ab1822c81db1dec20440eb8ef623da033c71d00cd0136044804c81d31c3c0f040e58e1a1c8a071c033070d035e0ff940681a31e3c0df40c38ef60fa2060c5c5061102363c0808c80a7014c21b40ad89d23a92040c2b505660204051c4ef09e2013a040c7cd00ea540c31540758f9a0ad4022861909de34cc38b807505f20acc2478c9d06d60abc0da816902f2570203ac2b5089a0112039cb7b07fe2bb2034ca6b06322ca2033c36f04d257ea032cbbd06322b1a031c1f918cd013638e836f29a64dca024c6f30c4100e63b687aa8063173c53d4011806243fc0088f811e4a400c07085c6806300447c08f25024600c47db80392006059c1f9808112ca3ab201cc16b006300c40088f811e4a03d40919003007252f2018c03102ca394488680111f023c9407a8123009243dc0858411100e2e547564049a00600447c08f2501ea1284a248813104a1efa018d10d00223e0402490f7094200c2024d10b1e4a00447c090030aca52d406980d080633c9400893811f0100460248f25200600448828133006201343fd8eac809b400c0188f25009228b40b88fb68093004480180e101b2034c87f8e511d5a02041f883f3091500460188011200616cc79280fb1f6d00c680180c1221a15948858569220a15ac87f83b30022157c09c8f250256120c3f98bff0e2e01a46e485b3023e0c0c7db8031050a1d5c9c194a9221e432440684d521ed004602490f1002243fc060910d20060134882856901c212541cd8aa480230134882900302661254060910d0ad20124878839b09a64974414801121ee10445568eac809303048869003009a44142b4849500920f4c03190ff07e25422031c13301c248f2024d003009a441409980c1221a15a424a804921fe0e7c269925d1052400c09980c109024432024c01121ee0d54140871d200601348828133018244342b484111d5a01244128aac80930304071910d2006013488285691d5a034c00890f7097a125492c88bd26c6030c2a18fb704b61e3c0b9815b062d0046801804d220a04cc060910d0ad2038c24a8375072a134c45388a9110e494449d837721e2004403190ff00ca012434d8a0e80cb400c1e983f1015a3942024c06321fe12540269105072a400c09980c1221a15a426988a7110e0ddc1a6893b21e20df44568049290e037c06c80d3214239440398eac8093078c2f7804901de443c01d945103da4172031c495009a44141ca900302660304886856909a6229c443837d0b8a24ec87888ad11360dd42588dc901c2115421f81e30bd61a8c887850722dd013680180a320060304886804d21fe15ac0708063096a43dc24a806520060304886817109023edc413880927063c92032d0031d5a1eb44158aac809b137409c80e320060304032804d01be0364069806921423944756926b03fe01d4039910f088e00dc18740658146400a026c063096a43dc02684ad096e125480180c1221a372403385652216120c2428f2521e21fcc131893b1112221c44087db0e6a078c03285a7270e4172033c4b521ee125409c900301ae064c88588250906221c49d90f080c712d487b8139092a400c060910d00c6019c1c9839121fe43c4241910b0aca035a034c0d900d23942071c0c12421035e80180c1221a064c412882b24b222f429f84f71f6e05cc0b890ef1d5a1eb4061839704c2443c03a90a081a3104475640c182fe05d47db90031d5a080c7924049a19207bc024905c815f037c356408180e600ec9b884151b92102c0d2905d03da104487b8413221a400c06f80d1015e43c4060855f0102049431c8f80818303a4060910481a300ec80180df0826443420a822f0d46591c0609105153233f486440c18ad20e5424c40af81ca104c566839901ca2b34039858308a205aa051c12b1e4901ce9b88dc900e501a66e480e101be034c87f90a11d5a01a49b880738486092c14d406981a63ab407090ff07e6442c2b284132219012686481e903ee41f4542910e8073038406990ff08263ab201bc6770e3a0dc4a10921f078214bc30f840322a603b41da8625009e13c42454001806e36ec051800119d2332407a8429102a000467485bf199100de0398037195202bc6d9800119d233242cd8599082636fc250837f1122207447d4037806e32240008ce9199203d401c804900d102be01b8c89000233a466480f5007201cc0248411195201a6068808f015d00de0008ce9199203d401b8daf00e60eb423b8c7507e203b40718c6f0336167c339810b01ae201c6e0888700d236cc14080c11045038e07180371b5e120c6de807319920004674857f1a4e36fc2508b7f1b66034c09840e3800233a49c08cc880d30e5c03440d780e600dc6d780ed199231d43588d4f05a2365409d8126818303b41f88355293e103c20381a505b9) (ReplayFast.packedGroup 6 0x46b644058002175a201c00110350ffe000929287f3000494743f580024a521f8c0010fa50fb60008c3687d3000452843e78002317a1f1c00114990f66000898c87ab00044c443d380022d7a1e4c00116510ef60008b48876b00045a043b380022bea1d7c00115e50eb60008c5a874b000456243a380022fba1d0c00118110e7e0008bba873700046214397800230521cac00114250e4e0008b84872300044db438d800226ca1c5c00118550e1e0008b9286ff00045fb437d8002308a1bdc00116a10de60008c3e86ef0004625437380022b521b7c00116d90dae0008b9e86c700045fd435f8002319a1aac00116d10d4e0008b16869b0004639432580022f5218ec00116050c5e0008b1a861f0004602430980023032182c001177d0bfe0008c6a85e7000460342dd80022d92169c00118ad0b460008b12858300045f942a3800231c2144c00115910a160008bb684fb0004617427b8002309a13cc00118c5099e0008bea84c30004576425f80022f3212ec001167109660008b7a849700045f342438002275211ec001151108de0008a5c846b000454f423180022a4a116c0011551089e0008a7a84270004560420780023072101c001160d07fe0008bde83ef000460041f180022ea20f4c55503d107be76e8f1d0ae63c6a0f4c33b0ea61d6c0a987810312460c1e241e79e4e3ca42b48ede83c707d40f390868207040c54b41e1800229aa0eec0cd167501062cb8040839f19ac1ec412f8ab20b22095c12b025e402a0c9d121224a15a4809410b8326042a071c73701c507262cc872e837f054c9bf41bd8d1a083c0d986690b2e1ddc15d872d06461e6448f891d124621344df88eb10c6149448a933b18c20d4c57f8469073a0d7c43f83bd03921fb20dac72914024a0c90641a7863e54d48be88c4822f198c08b41a5910a3402000d4990001032634284210d4d029e0a780c9014d0686466885b2d0255ac0744199889e0fd2098c8df24625062072c4750069029612389b480cb0144052403da99631c2010c2bd0e1e497a00ec68725a1002e90f9268800301943c78ae3000218d4abc800b0e3606642988af924362e5c5a6803d2a8a2c7a005cbe30eea18d4abc800100ca1c84571877d0e36124c2988af92436190432f8021003a002c2358237125e247c48e884d119a4f6c0618b72803b14e439083bb0a2a0394098846b03421b8c0d2801714ee2e940d9867105e20a8c196801d1a96413a0d2cb2502aa299c67f83190b7206cc18d801d20b5068629c878f255a22e4490922516d60b02098c78f195e003a072c5150a721e3c08b8bad06ba132c09840218e421e3c3bb8235034207ec01085970e1a17c49f788f5110a233447f40c3802e0552021c6e30dca010a032c1b520f618d4000957915f214c4a4c81bf00ca30e401e8aaa80cb000431a81a520f606d4abc8af9037e14c438d8ae30efa01943d382bd0632084406181a718060e94266813f060a21c4466867b02a9030e2359187183e14545b586a30c3a314c2f3910880cb06940da800120f655e457c85310e362b8c03280c30be21c3421886a3230e2a841dd85150b560d7497184cb09be136c0de8abd13ee234407240c3a0f655e403281b5000217c42cb863515f206fc298871b152a1c9426680c3125a1184b3c4065836a000431a907b2af22be403281bf94fa2eac243884d121e551c59541b5acea1c6c83d81a50c6a00045dc957905fe2be424985310e1e0af45618435188a3164636864104220c640da81bf185106d6561831918da145482d9411036a2d9a0dfc71b08da0e94248813f06ba0c14b0385ae836b2b0c18c8c6d18b2303c178831b063a411c00e8b14834f307c27d8c02834b41ec3ba81a515f22f820d2c635034a41ec3ba8b7c834b1dd483d81a52cea2fb20d2d07b000255e454580658a6200f68b582bd090e084418c960880032f8c571803d00ca00040d2831f168d00060328ae3231a1f2450787c705b200f43da93690c6a55e42498af90eea197c0da868508620eec28a8225112a23841f184f9034e00041189413174d000618c8001152106d65bc831f166d069e53c831f14d10196571918d0f92283c3da8c2d0eea2fc428a86352af22b1c01e831b0a622be462e80650366416ca089269068100f68c687b515c618d43e382d90f92283c01e8c2d2af21dd40d38bf083634abc29b88b0834f0eec5de8ac700ca4fb4000887310ea2a4445c86870d064abc58c8c690346302a01ec63515c600f40d387751795069eabc918d15c61f1c16c87c9141e14e496481a715c62be43ba8bdd139a274411e8b78834f2b8c3ba8a86807b2b8c8c687c705b21a143e48a0f0cc610c40d385390d02045c1dd89510a2a144445c8897007a0e7496d822507c614042ba918b11c202a437180d9026613e44df828f03ea083411893471d5225020d3cae3231a1f1c16c81a52af2069c8f58b46834f581454e41a595c618d45c841a1965e2f2a0ccca0f14c6005c53841939a123ea41338e7e82d3478c4fe865104560e2408f415f823a1a840ee8289096a12f4113807082ab2d640aa967516a905560aa815d16b505565ac815516421a14abc87a71316084418c8ae317c600440008b5716861f245a587f9123e1dd44df8b3282b7138c07f41558c6a2d620a4c16d027e0f22098d2e3001d049e06d829881e7))))) (q (q (q (ReplayFast.packedGroup 6 0x23a014c2b3056a00341db86c70689008e3dd874e800b0574002812f0052017c002843b0a5e0abc153800d004605949b8958b013e0614015813716121a4c1a2941b017e1b1c01e845d013a1bd4a52402380be048415782a705660ad400681670046506c36583eb091200cc0c9808b081a404c7958f870fae039c2a54023855e02640ba817905b604f419f802281330abc1538015001a024e16d803f8d6e009c20d8409091e01a419183da8053001404380930d961ad4360803f005231ec0b34029887614bc15782b3056a4dc4ac5802b0052027464e8244807f024c002851d0a4e0264365833f055e00340c4815105b61adc01f840901a20b34291409981261b1c365833f055e021c15a806724d20e3c002851d0a5e149c28982a7002a003429a812f091a086409f809908361024247806904ee1c9c1ed82590646215204cc2a9078e05e467881ef19661e342d8880d1012485c41387850865024e00a800d0be60d12002c2af056a00344bf939d29f60014007408fa8360c2c0508571020500be13a8307042208da008c327000100360068173014a004412381668023003405280110272023c017811e811f003405282010022071c0be84b5167500460068181067a0e640b98329014a004406a822302ce04a40eb402f805e5492006c0d3014a02a4123829d045e0cf404988410672033c3eb800d1c720264746400d848e08bc4ff8825001a38349d082df029900364139251104a204c055800d011e04449f380ac819f0294054824701260cf400880cf022603641668e1e82270cf405280a9048e033c66b82410492350c14d9028819f05dc06980a50152091c14e822f01260cf419c8113019e38e47d280f928d2490c0884113822638ac4de814da7ce390a089c9ff104e49444128813015651ac006811105be4f9c7d640d3814a02a4123822f067a024c4208f531c5203640c8882724a202aca35808f1e8605dc73d40a981260cf405480d3002102a6196833d01260294008811305be4f9c0544113867a0044194806881a70b3476a40cf964e1e72052c093067a0294461801081530b3478340a585960042049c339067a3fdc049817702e63a943ac80d31ee9024e19e83391fee3ed40528f7502fa3a94049886f1abd029619c833d1f6a3fdc09280a50306259475240a5867a0ce47fb8125021a3ed4052832d065202a47278da921ca061c0678113104a204c5d184950942433c208841f083243641d5856b05b626d422a858082270ce419e80a91c9e36a47fb81950902159486c90e307e6053411c40cfa1ca3fdc09290df022615a424d80ce81a7034c0c88827101253f478b40a986720cf4054823b08de059a11dc33d06723fdc4378d0c814b0ce419e8ff7065a004400a80a51c9e036411d886f032108ee7fb8e4f01b22094413925924a211d4117823b149e28c4829820114ca53147524475a8d202ac7da808f08df05dc75240a5802a0cf419c832d002202943fe40ff8a9a03fa052c2010149039e9609110811705e4073808b03250cd635183f085870ca43e68015068d04be0a88329184204bc10cc1850a5e5702097c1510652558c37d82c30432478c115812f0cb61bcc3c1846f078a0d040b3852f007904be038848308e9032e34980cb025d0c3e1f381b3051107de1d783b507420bcc2588151066a07dc18743358a16461411841f783ee0c243c98323123e05446109563065208c437d91e30cca19442b641f7896205441d782f30d0e0ed41d095c5066a08c4149945b12ce07da258c3b507420e4c00b84ad82ba0c22255d2c926920b62253c0310749127e349844d09ca088a24ec36b06ee0c7c1bd4499941e0e2c28a83a289270e4c18c823089230bfc1b78317241e0c1212ac29d043619e4ace8255036e06e4032c527016a02c403241cd839a1652131c51d0c55012638b804904c50456608891f0f15039608a80e4870311341c0412982ce0fcc0b54023804604a47768e39271a3a32094c023025232cca5f858e891f102400b806888ab15342c8441b88aa0e9216dc489091e0b6c20d448f802a0574246c415141d122622780d50d960042242c443169d11de34c8b1088df1e0cab186f30df60f141a2424d8a7214ec1bf40598dc61b84471402d874a00b41498352805b057411786a308ee1224242848d07e211bc1df802d284627f40a895630202478c37996530176093402c448d845e11dc351803b2ca63102244c33b067200ea242c15d12d611dc11786a308aa594c0088c41213911de351815d08ee11bc041835508fe1a141a9839f041e0c649ff447f82ba0d3223bc34500220ca422a446f86ce0fc222ac319073d077e33581de88a302d45c14441802a1f3419680cd08de182c423443f802a110221cc32d143510de2a4964883a701ac0e9815e886b155c15b91f903590e26114958523c60c44328822b058a0e2220dc7d10b29011e023841a876f0edc09d804e81370a1415f82dc807b1ad4360809a8003000401e40fb800203ea077c00101dd018e0008062806300040184073800201ca034c00100d10d660008358862b000418a4277800209da214c001299507e600081f886db00041b644218002336220ec0010ba50f5e00083d6806700040194415800227e206ac00101a9104e0008c82881f00044eb40f7800203da030c00100c1102e0008a068813) (ReplayFast.packedGroup 6 0xd0203dc1850636508c0ae952d02a243b41888163013a478c32886490df61bcc04f85bd00f62c242ec810b06de0bfc1f3830f0e22232a085c32307a60ef40aa810b06f501ee18d815123c654b40ae90ed013e0d1c1a0833503b21d9403d410b8a7206d203dc31b0622478c379809d04560b14a11819d02ce07549b881a90466042c06e807a830b0574a968151063643b404f8169068e0d043b1833482d3508c8f1822b06220b1401a86490de6082c10182090aa206140b49663240d0b6618183c505b1027e18d8151013d0b66105834083d30d1c0f4834084c7041413181ba85a703bc002401f84ba007c12542d182ba0cd2161c2c305710b3639b85e129450b2eb1c837a858700b420e829300610ae61448293062d0ad640082e284c7103405241c788da098a0a6c0ab029902ce0e2919f120617840e340a18166111419a40018142000204dc6a301350ace24f8000825f04bc00041f78d4607da158c2c3000100160028000855f114400042a988820002127c24f00010a9e47480008127024c00040ef8d4603ba152c3cb00010a8e2c98000809b01340004145828a0002001c00300010a861958000853f480c000429d8a1a000214bc79f00010a461528000850b57e4000427ba20e0002041c083000109e6a9d800084eb10fc000426984d20002135c6a318f9099ea0a800084cb0a440004249973600020fec1fd0001091e1ad8000848b2e0c000424186ae000211dc88f000108e61328000845327240004223aaae000210ccca70001084e35185e884171a8c52742038d4628c2004c0090001001e00380008403270400041ef93d600020f5c4a30001075e238800083a3595c00041c7a9f200020ddc7470001066630f80008327205c0004191abca00020c1d67f000106062ed800082ff4794000417d91ae00020bcd429000105d6b00800082db530c0004157856200020a6d23b000104f62dd800082734904000411fa512000208dd2850001044e322800082231814000410f8c1e0002082c60b0001040e3e6800081ff1b1400040f58d7e0002078c6bb0001039e34a800081b31a4c00040d38d1e0002068c6730001033e33680008197186400040c18d46117a05fc29f000102f62298000816b113400040b3888e0002056c44f000102ae3e8800081531b4400040a58daa0002050c00506521f441a3409d82a20274097816a813b558c37986fb02c62fd404e409fa3c6558c293830c813b054419491e30c920efc876822902ba000404f832902a208a41fb809d09ba01c204fc31d07ea03ccb3183b3062e0dcc1d7820323da118c327891c813b05741f8809ba2da0d14b298c41068d026617e848e80871b7c02140938f960662047c55f01e101ee63b807a8117198c21140238ab2008a041c005052d01f638e810e803b198c00e40678a4e07aa02fc54902b501360438066807f082c1db403d8d0a477448f88e1109609b4317826b017a096c351964f018100a6178834e8047068c03e4013808a002a008c55901ad002e1a5800d0689000601e831b00460a140148b5d04f6002c198832d05460b4416e80010d1a0b64992891f09ba1c5c00982d30a1e099c29792e30026008c01e833100020b6438b800b09ba1ce4151828505ba00a419682d1050604fc006803f00220e6c0b69437062a49cc22c81810165004e011803d0662000416c87170016137415182dd00520c6c19682d10d1a4c9448f8285050604fc008839b16ba09ec34088b9042a043c13396670dc626fc33582130c2a004c0b380b5008a0744027403f807a0c6c011828500520cc419682a305a20f7416e403d807a0b64011800b299e000201ec9a70546008c209800b09ba002c4d382a300220e6c5ae827b0d0222e4014846b0e2e00f429782670a0a04fc0b38c550ab2009a01ec00b00220e6c2ac8560804700a45ae827b0016054416e831306523084ab182d108f6508c1df91e304261bcc1518649037a008a008c03d0f7a0a8c3e782d908520b7401e87bd054600a43e7803f09562474466886305b20d9c005804d05a2004495e831328461bcc37d8707020a055c23e867b006a043426581ba809b00f43de82a300521f3c01f84ab123a218c16c800b05e20aec00f8a23141209e201fc03d0f7a0a8ca9682dd06460b4201ec00b0a8e0e6426c800a80532d7401e8403005100f629a800b02b60b649f282a305ba10a497a827905420b443c99263003d00e62a6818880571824026400b85ba002c014c15d0545002e005952d001605441798b5d04f614f423187770e660b4434683230f32247461083292ac608a48f183bf0de60ae4324857b0047598c169400b85e605741518285063e002c1338023073629045ae827a8047057400082d9002b13ac07f400b82ba0a8c179852f050a0c7c04d851f04f645ac4aa400580460034002800b00be046cb06400b80460014006960d0052001400a800d09c204740bf85f32836002ca1180ca8017003400a85f32836001400580f5055e0a9c01f848c8053008c006893d0009008e00280f5001a008c2ac89610702017a011c00d00160abc153801502e205e42608411070a0efc049400b8f761a42002c005025e020a002c00500520034159801500460bec00584830a1a0abc934800d054e00cc01c400b855e0b6c00a82b3000a0bec0028029055e0ad4006897f0016)) (q (ReplayFast.packedGroup 6 0x174176837b0576043c1bb8c2126660dac24e831d08ee47ac1bc891d03960f3202ec15d06f60aec1bb810f0d0a0e5461088e706d6127418e83d723d6085448f891d10962364431847706f2072c5598287238a288c139829505de0174a59410f82ba036413a810d941e011c20a40f1872e0dec15e83ed06c603c439685970e22118cad18b9d04fd03c61b185352576102a001c1530aaa000a075c2f10e4e072c4ca40e184e2006a06bc2710001032e1088215046d02d62068616815f105c12040a5859608b203cc3871a8e0e4a03ac09d07b5019e184800100ce01e41a6851d091620bc9ce870f06ba1c741f382810cce101403a4079838e019e18283090036000413e92af117648ac03383050552040c00f8317006610244804067800209f495791f3118222d445184630a6e157c07b834d099a1c940498577094a10bc0708125119a1dec1f183e9000a48640338d850041019e0fa80af065d006e00d803902ba0c14b158079069a000413e83bb0cc611ac00882ff00ce1a5a03cc7170ab2156c000815d00720294b15827d07760c141b782bf021a156439c866308d6048c06b837505fe1a0c03389f709f21784147876f016a0bdc50d803300f20c5a033c6830b321dec47988f122c603ac03340a58036137401c855f000210c40ae834d066a03bc00584092ca64eb417d821322862b3c2f883e68127157c000827d01ee06c200dc15d06122d7400080390abe0574182827d01ee006c10a806784220c5c99982888037198c1dd8431255e22dc44a83df06ba13ec1a683050ef6006c4df94130b320f9c17f8715190a181c3cd85c10c825094ab8401b8cc60eec21892af116e22541ef835d09f60d34231853706de1ccc18282bf0d061a1c00d82ff062e4ccc19685570e220b541f3403982ba0ddc01c8687062e592c0ae837700721a0c17f845b00cd00e60ae8377007205740008015069a1c3c1b782f10cc6153403392f507de0bfc21685e728125692033c54d02ba000409f80150a4e0d340a7836f0a8a09f41dd83050ef60c24231834305fe024c19680cd2666109431385570b66021c03391f902c206b438e82b681270c141b782bf00660c5c09891b710e2218c466847d093619ea01cc15d06ee00540ae830506de0ddc01c810d0a4e151413e83e307d20004331834d2c9600cc18b847d042a219443089bf22f6024c06588de80730ddc0008015069a1c3c178872706ee149c15f854504fa0eec3bd83e307d2198cb258039062e085496982ff086e0c242318833014a024c065833b1a05032e2ce859b06ee151413e83e307d2050c0a084f70faa20940ca854d1a7102962ce859b1a7e346a049c59d0b36344c0cb8d34800300040ae82c080e7149c055818280db040c00f405381b209d2024c1510f0654b4ab18c21065234149e086f30df60b141fb91e303160b64029865104d60b22023c1510e3a308419493c1077e10f48f1401f800a03641118157028a099c02281fc80271c842668b23123a23343a5800d85da002a000c25d014a0034192800100921f3c342801f264a247448d886322f6004c130952d04b24fb4a91823c803f000400683250a6a15140ad825f0a7a131a009c25d001a0c9400087cf0026002c17b82f9275a0732009c7cf014a1cb400582ed132a07140e581c08003003412e80a504861e3c1d1836d184254b411e82610d1a00045c08061052606a448f891d1096238443188cd04de1aac2fe85fb05761c3c036804680031e3c1b6800d00020c92006c25d014a1e3c00983a306da3084a9682610d1a1e4c48f884b11b22384006825d0f26247446688630e5a1c3c00f96810d720bc406985e1098e56444ca400d8abe0cd4030823d0746157c1309623052623b412586ab00760714216800d0416080c8ed84f50385004e2af825d014a1cb40248013239e247c42588e10412024c03940b58ed20cec3b74093984254b411e809d03ca17840ea407384ba029412f87170e5a473c48d917b123a218c48f88d9057614e4342855f04b24fb411e80730126043417582e7038a0bb45c688e70bc2098494081b480e745ec12e80a504b24fb411e872d0f1e1ddc263800f08c6144c2968a5703fe01cc99984770495024e23585592af5012604983250abe004c12f82b104ba1c5c0818113016a131c39c851909ba064c2358a5f009102d605287170d02229429c82bb02061cb43bb846303de092c2cc89cb123a246c431925f22f601ca052c07b063e0962009c22b000a040c00980cf021e0a9a009c1ff020600143c0832504ba004c052829704921784082824b0d1208cc263853b051a090411e40138206001405a80cb01e204e400940b5820602f405a8045076258ca146d33b051a232412c915b00f64c92119c24908e508ae0e382098996137419284c7164624743428209049608ac5ae825e8457097415d83251646246c8bd891d10c6247c425872b0a760f3c0398c2100f654b411e95ab013901ce15d8259063e4fb411e933304c201cc0e582cf1445082612e84c70eee2d7412f8463095e193c1ba92e703fd075611e88ed2b5607140e0c509049506d68ed824a83531cb4200419d874214ec4f641858ad237320b3c791244a1cb41e9410b854e033c0e0407b80f6027e0a8812f02d501ee18d942302a243b404f952d02ba027403d81e106460a2204fc2e12a4a) (q (ReplayFast.packedGroup 6 0x85c2bd40458a720f2403a8227037a07c201cc2bd01960c02018c01318420ca40a89563077e478c1fb89fd008e038c106898b07fe26fc000852f00b6025c1b283fb066e02d200ac015002500ae0158031007201fc04280a726660cb400987170a5e028c21a4039802600c40428087005655dc02e8539266600e401b898a807300b421c828f14ea03341968019085a1dfc8d191692a6e14bc1fd4031805600b4abb80cd006201ac221877f075214bc0074031865a004c01880890706286a018c02b0062004c022936e806302dc22495a0805b0334350832d0ab225840c6893f090a074c027402b8d0a004c000802b00be068c07e805d027e14e428287dd02cd00ae00083bb26660184a968685005a017428a92db00560e4c1088230805b033419680130f9e15341cc84f30c4d00ae1dd87770a72145402c92db0f8600861da831f0725004e0108355002600845fa839f00720c7c8f582bf123645ec015802d074a0cb4ab08a42805700e40098bf500420e7c8f5891b22f6149c01583ad04aa0d4c8b588de8057004c0108529000200e45fa839f23d6247c2a2838b0a1e4ccc1a9402180262fd401c802b00421994018402180261c3c01580390d0a149c032801703c2012c01083b507de10b422581550e3a4c32010c04b0072019400b83d907aa004c5fa85270e1e15140ad87210abe1a143bb853d2c3a118c48f891d11c2233401095bb1a7217ec2fe82b480cb004c2a6801317ea0f241788391071a1c3c2a2815b0abe00e4342877700ca0e4c03c853d08c6247c48e8bb311c2233449485fb0bfa19ec69c84cf05c501960098bf5079200e41f7842d04ae004c5fa847880971534009402b80721c8400986850e1e149c29480010cc60194b10891f123a2384466802b0a9a56ea015c0390056005c00985e10be2012c0aa4065807200ac00b801317ea15140ad852900020eec33185350a7a0ed497a933302c2053c2cc81b0805700e40098bf5079200ac49b9333029d00ae0098bf50bc217c402581f080270b4404d805d0072004c1cf802b0a5e147c1c5853900ca0e9420d965906a90196a9181ad017205241a9402b80560174000866305a2026c009839f00721a143bb83a504222d741c584990a720eec11288eb00871b6c021402b80ba0004218866305a2026c009839f00721a143bb800b2a460d4c10a85f32ca60d5406091eb1bde247c4df88eb021a0e2a009c2d10136017401c802b00160bb4a91806506362e0448e870f119a004c48c95a503ee178499f816080cb0b440158347051e035c168802b2a4600e4390809b00ba1a143318431011613e400c88f10a6a456c95d8b81070e0c841d9402b85a2026c02e803900ca000421880c90bc2179c074803b0342062c031832d00620ff41a2802b05c2594c41180c10ebe4dc430d40e985a2026c032805d00021c3c01c8721051e065c045801304ee58ac24940c980ba0194000843100c200e439082d127de032447a831b119a0d14176870f0e91019628f80650e1e03a407741a1807217c406140e985a2026c02e803904ee002c29c82ed176617c40f883190f4d019628f82d10136017401c921f0bc2019413b800b0a720bb43878bb280cb019448e805d0072233490f85e10e3a19dc29787210e1e46f48e6846b03420ed2032c51f05a2026c02e8039125e056a01cc47f0e1e045417882bb036a12b401c805d05a2202c04d89090036019442c82ab2302050caf54039836a12b408a847f0abe2fd401c80650a52487c8c081430bc206bcb4093f901d106d623f811505e21c9c0da855f17ea136401c807d0a5204c40b48926836b58ac23582d1036a004407841b58136043c052814108fe0454178870f0d064b4c1a195a50226243c484832d263e45ec06a81432b9e2372032c01b08fe043c3bd82bd0262147c05285970e1e1c94231883115762324266848700ba14a406a404b8e3a2b3c9dd80650095026ea9683290135030e06181f0836358c4b0c41ad81720f920d4c4271e424e047bf415d84d20a72033c15d00cd024e0ae8092833b05740ce419782ba0b4a0cac15d057102860ae80a081df0574077418b82ba0b0a0c1c15d092105a60ae830e8133057404c40f382ba03ca047c15d011d018e0ae806282c305740fc415b82ba10820a7c15d083900ce0ae8032801f057400740f782ba03da0a1c15d081105060ae83f4827305741f4413182ba0f9a092c15d07c5048e0ae8740822b05741b7411382ba0c5a087c15d060903c60ae82fe81ab057414440a582ba09f203bc1e904ed017602e8077013e0daa04ec31b068d017603b836b02ba0ca40a891e30ca201742d38c212ac6291ca11952d013a01ec1bb837b045a1c440d988f90526232c507904106f205a4584956e80ef2d741cb815d06ee0dec00b8a0f05fa017403b810323d61a1448f80a504e2000428780d480ef05741bd8017141e01dc138800107760174388872d063e0afc5ae83f50b2e007c330868501e20c7410a850f022a20cc43984fd060d03c6999807681ab4ccc18e407786f6005c5078717063e0bf45ae805d0b4e08b406a80770e7203c2086c3b9037d0136026804e80bb0fb40ae810d02ba0ddc1bd872d021e1a1402e822d0cca029403d952d239e0c7448f81a90526083c42585e104da56ac0e2850906f102960ae837706d60354052405d82ba) (ReplayFast.packedGroup 6 0x58c087401b8026002406a800b06e20004335835d000a033c06c80072c5602a40a080a501ee10b41dd83df112e10ac006c01902250026009800b019e0034004846b0e3a0014acb8245055e094405881b9009a137c3b982b706d2059401a811902121c0437d9357015e1312004c013001a002c256800901a60444155801b08fe0014133817f015610b402e82470045006e009800b0012044456782ab01a6033c58881bb054a093c203805d055a02f405180668013004c256800d0016033c00480bf2b3a467c00ac32d053d0026005800d002a004c09e800504ea0804004819b0509005600980f102261a2c08a81cb00160aec399800d019e04e423f8c210e1e0bc40878033000a060c28d86c30ef6085412882af03ea17b443288612a4206bc0dc804d10962164232812104e631e416b400d8026002c08a86590ca2196c10f821b0442087408980330e3a0034028801501e209d423f812304a61e242f0803526fa041a00ac013001a12b400580cf043a086c38e84a90556000423b811103d611fc0c0800505460994206841100ba4aec0c780a4801b004c00581910026045410d811301e2002c328821f0e3a043c019865b0cb2064c23f825301d61784430937d22f6522c46f400b802604c400d80010cce002c081847f0e1a04543938015001a001406882f1005609440d791b30c7a03c4069931b0bc24f7a015c013022a003400581031842043c15f847f002a04c410d821d022600c449895e701e1006e00982a10019002e00a800d0026002c0bc800501a2036400f82a702ae051431183eb01010056009800d000602940368013001a0a8c02e8115002a043c15f84ad026211fc020801c802b3084006c013001a12b400a81032622004c00a8103001a12b409885190026045415d80d50bc2041446780f1028654b403d93190225005600684ad022a0aec0b4813101aa11fc17887270036050c03d802b038a0b94432884d002a4cea015c013022a11fc178801b028654b408982bb00f624c407880d30e4e035498d85e1267621344878d2c8037004c08a847f0e4e0bc438882bb01aa19a42cb8139024a13440ed88cf10ba215c2f085f90bca211442f918901e205f40e282e905ca01ec018810f0036096c3bd8211128e03e441886d72b36067c14c8351012250c2006c169026200ac016800d0026045406a847f09a2215c8c4885d108a0aec17888cf0bf20294388859702c6043c00d877b042222ac4a3940b0dae049c2328091103e213a016c02b014a058c0a1400d802604c40b4802b014a03540028103005a00343bd810f02b2354c9e0873d021500b60098103000a0454230851d0e2e058c0d2810f10e2237445593ed027e044c18d886b01ce02340e880c5010500360098103022a1c4415d85972816215c00680568057004c08a87110576035433485970ef2118ca0588c910ae4cec63085e106ba00ac23f81030e2e00b402b8dd905da1cdc35e92b301e214bc02e81c9000100b600982b1028500ae00984d1013e050a011c4cd0125007615080008037043c06a814325f900562f085e5267e03c2009c015002602940b180150026029428f801a8027005400980d501c20054011801301aa1c4400e84ad0b2e2fd4138811500ba000415d86e88027005400e84ad08c61de401187110b2e004c0d9802b021e54b403d81150226193c465940b109203c446488ed26760714166402b8046005400e84ad08c61c442cb82fd003614bc01580ed022900ae18c8211004606cc330884310e208fc24b92fc803b004c38b801d0046005400d952d00f604540898c210652054406a81950712083c49a80f080470054011801b005e04c2011c015008e04c200cc32d019a156400c818c803b1374235934e80331c4c0af401596ba013c00a802b004609341bf872b00920ecc00e82350cca0a4c00c401d809200c401583b3077a0054011837f16462474431891f11c21cac126801318420e1c15f828304e200049f7801d007a17841be8509038a00b44864049a66600aca968387065a0ef4011837f0e560054126804f0d0a004c11a86652c7200641478076804700ac1de80130e7200542af86850ab2008c0008049070e47ac48f88e127de13e42f0828f267e0df401e83b3065a0334350964d2c221c4cb1a821300e100f68f5891b22f62474431891f11c2212c15f831f0e5a00ac342801d11be08540e58273005b051c17540238ab200ac1de80130e7200b401183b300620df455981cb0bc2178c01e8207052656bc11a81b71842271403781fb16c5013e00a802b002610b42188001009e01642ac802d08ae0ecc1be83bd00622acc0e586a500790166027802b077a013c015805900f60c7c1c34059802a013c015837f1646246c8bd891f109a10c400083c1085a14bc978867f046a081c9f68c61070e0d74194815107f6478a027c0150862147c0004015802a0172025c3b3078608d201bc515000100be01b8012805700ac018802e8047156434c893f004500c603d8032805f005402e85390d0a004c3a1868125921f7c44b891f123a2384431802f0002198c52084310a2a045c3e192c707c213e49f7857914960e7437086e701b607d4099934715fe0f62017c6850056005402e85392592247c018891b22f6004c1388037008a0af40658039005e01a4396891d123e1a143bb83190f4e)))) (q (q (ReplayFast.packedGroup 5 0x4c004810300ba001c29c8033029e011499a917d001500b6009800902060014097832902020fdc1a083bf2ca618dc05d402580260024081838b004a08d40ad8329008e054407d8389040e542c1be4025802600240818c2102b5008e00980d90012040c02e8783025e0ca46108101004a03d405083a6803f004c0028018802b0ef452083b480230e1c520839280174fb401c8099074900265ae805d0012001c005837f0e560934017815b002600bc1c38007003e0aa4025400b802600bc1c380d9000a0064018800b0716007c0b68235040e13744af400b8e86056a004c013000a046c000802f000e017429c80090ab2006401886810f8622e423086dd0dc21b9c282801107f2005400587f902c2053c48f891d007640e40e788d910b6233406f88012442037495c81ed05ad005600980050032001c29c811b0002036401787c308c21b8400883f90f32247c48d88d922f6002c1cf835306be4fb41aa83a525021784133400b802600142ac82b304520b1a004c01300ba001c29c80050236000406c802d001229040054009802600b4002811b0002002402e8515000e14e400a8023229d00b600980070e420174002811b0002145429c802d1482118c18d92ef0692241c176870f101500b6016802f802600141948346805b001c015c393002e0ed2011c013000e04bc006c3a1073e290418f83548013004c5ae805d000e0934002800d0716007c1548263001209dc1d9840f070d003600980050236000402e8b5d000e0934006809d1481005600982a90061003600980d9000a001c005c3a1003e0aa40b68009076a124c11881a70089002600982b0800f004c0058053002a001c006802b0002004c002800b019e0534256805d0046004c07880050012035400580cf03be044c06c80cd065a58b413d402b80260664005402396ba0292006c013000e11fc0058199002610b400680ad00b9003625684cd001900560098007095a001423f800b02ea05fc055842d00ba133413c800d96ba024a003c0130016033c38e800700fa0dc429784df28420a4411c958c800f008c006811508fe002406a800b000219ac0158007022600c400d801501e1006e0098190802b166434580eb10ce18fa003c01308fe002c00a835d000e064407840158026002c38e8005001208ec0eb80150026002c38e80090476033ca108ab0800f004c08a87270016033c00385e100364ad2003c007001b002406a820f0422044ca96810e800f004c000802b0046001400580072c5603dc016868b001900b600480d50cd6166408a87e322c6224c46a83df0b924a04216837503ba044a015c3bb2c560292011c77b0282) (ReplayFast.packedGroup 4 0x1ec011401d8792004c0a0800b0012040c02e815b072600a41cf4019802600141a08013001600240818005003600641458581027600fc17a89a904310066005801b003200740b881292b81007600c800b00360624009800b02a610b4004800f0a26040c02e8411019a00740d484930286106c13b84cd0e4a118c02a401d8026002c004810300ba03cc0ce808f0132585c003401b8c4e04dc0c640198026001402e80272c2200c2005d62b00260024081805d004a002c610801f0066053c00c802d003606b401b401b8026001c02e8539266a247c34088b91842010c00d92270039006e003813f040a00043e18467000e1f0c28784690722006a016c00701860eb200dc0070d1a199c28789bf071a025200cc013000e002402e85390206308400f8033029e4cd448f88d90d0222e415580010a0a004c09f871d0012040c610800708d6001400d8063016615644e28019023a04240c3816b0df64d5c063813509be057200cc0130e3a03440d580e513be0d82005c009001600b40008047002600240818019005d00b6009852f00fa487c1b884df01fe563413440198026017400385390012040c0028515077619ac00c891b07a2599c37086e3005900be25380068033004c02e8007000a052c00c8030805b19c400c814e8017004c002802d0032)) (q (ReplayFast.packedGroup 3 0xc6c005810300ba14bc0128001000e0ccc3ca891b07a200741ac80170029003628a815a8007004c00580090206017400c8c4f001e14bc28e8001025e000c003815b001a13340154003800e004c00481030032002c627800f00061474097852f0002144c17685350026002c0048103066601740ad83bb001a1c3c3e28909120e0f448ad88ef00421e52006c01300160024081800d00b9006600980050681000e001801f00324ccc01840038026001400f80190682002c00d80d1045e0024081805d189e009c07f93330006008c14d81d903ce04ac012900f214a078c91040258016017412680068047372c0c28d2a803f) (q (ReplayFast.packedGroup 2 0x4194800706661e5448d83d1002a004400b8358801b05ac001817b000b004c004800306760ca495d801902de05ac0bb8173025a047c00980090206002c001800f05160cec00083c7045e00340128004801b004c0048103001a0172002c013000a42e4870903303e6488200cc0132576000c19480090676) (ReplayFast.packedGroup 0 0x400980728003004c001831b00160024081805d000a14d4006852f0a3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31458 : (runProg 6 (evenMask 217) (s31458,get4 s31458 0) p31458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 29] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h26 h62 h64 h74 h78 h79 h91 h94 h96 h103 h106
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31458 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3386,(R (R Z7450 u80 80) u94 94),(R u1 Z4 1)⟩,⟨(R u68 Z1008 68),(R Z4643 u62 62),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1974,(R Z5805 u62 62),Z1974,Z1974⟩,⟨Z2691,(R Z6706 u64 64),Z2691,Z2691⟩⟩,⟨⟨(R u68 Z169 68),Z3633,Z7600,(R u68 Z169 68)⟩,⟨Z1172,Z5131,Z1172,Z1172⟩,⟨(R u106 Z2167 106),Z5974,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2806,Z6923,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z427 65),Z3839,(R Z7759 u94 94),(R u65 Z427 65)⟩,⟨Z1469,Z5295,Z1469,Z1469⟩,⟨Z2316,Z6246,Z2316,Z2316⟩,⟨(R u121 Z2941 121),(R Z7095 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4352 u91 91),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u103 Z1796 103),Z5552,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2486,Z6466,Z2486,Z2486⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7256 u64 64) u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3443,(R Z7474 u80 80),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),Z4679,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2024 103),Z5828,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2715,(R Z6749 u80 80),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z212 65),Z3718,(R (R Z7651 u64 64) u94 94),(R u65 Z212 65)⟩,⟨(R u96 Z1213 96),Z5171,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2207,Z6046,Z2207,Z2207⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6981 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z546,Z3885,(R Z7790 u64 64),Z546⟩,⟨Z1568,(R Z5425 u91 91),Z1568,Z1568⟩,⟨(R u78 Z2384 78),(R Z6298 u80 80),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 Z3000 57),(R (R Z7134 u74 74) u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4398,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),Z5571,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6518,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3245,(R Z7302 u80 80),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3527,Z7503,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1103,Z4718,Z1103,Z1103⟩,⟨Z2056,Z5847,Z2056,Z2056⟩,⟨(R u117 Z2737 117),(R Z6805 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z304 u39 39),Z3758,(R Z7688 u94 94),(R Z304 u39 39)⟩,⟨(R u57 Z1254 57),(R Z5188 u62 62),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2237,(R Z6114 u74 74),Z2237,Z2237⟩,⟨Z2900,(R Z7030 u64 64),Z2900,Z2900⟩⟩,⟨⟨Z618,Z4179,(R Z7841 u64 64),Z618⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R (R Z5479 u62 62) u91 91),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨(R (R Z2425 u15 15) u39 39),(R (R Z6346 u64 64) u80 80),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨(R Z3050 u91 91),(R (R Z7166 u64 64) u74 74),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R Z915 u90 90),Z4486,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5674,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2610,(R Z6561 u94 94),Z2610,Z2610⟩,⟨Z3302,(R Z7400 u80 80),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3574,(R Z7538 u64 64),(R u4 Z153 4)⟩,⟨Z1137,(R Z5088 u91 91),Z1137,Z1137⟩,⟨Z2083,Z5863,Z2083,Z2083⟩,⟨(R u53 Z2754 53),(R Z6889 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3799,Z7727,(R u4 Z352 4)⟩,⟨Z1353,Z5229,Z1353,Z1353⟩,⟨Z2273,Z6170,Z2273,Z2273⟩,⟨(R u57 Z2921 57),(R (R Z7074 u74 74) u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4238,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1735,(R Z5502 u91 91),Z1735,Z1735⟩,⟨Z2455,(R Z6398 u64 64),Z2455,Z2455⟩,⟨Z3095,Z7221,Z3095,Z3095⟩⟩,⟨⟨(R Z969 u91 91),Z4592,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1946,Z5697,Z1946,Z1946⟩,⟨Z2666,Z6642,Z2666,Z2666⟩,⟨Z3339,(R Z7423 u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R Z7455 u80 80),(R u1 Z9 1)⟩,⟨(R u68 Z1015 68),Z4650,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2005 103),(R Z5814 u62 62),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2695,Z6725,Z2695,Z2695⟩⟩,⟨⟨(R u68 Z173 68),Z3644,(R Z7604 u64 64),(R u68 Z173 68)⟩,⟨Z1179,(R Z5136 u62 62),Z1179,Z1179⟩,⟨(R u106 Z2183 106),(R Z5989 u94 94),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u53 Z2817 53),(R Z6941 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z436 u74 74),Z3859,(R Z7764 u94 94),(R Z436 u74 74)⟩,⟨Z1484,Z5302,Z1484,Z1484⟩,⟨Z2334,(R Z6254 u94 94),Z2334,Z2334⟩,⟨(R u121 Z2945 121),(R Z7109 u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R Z4361 u62 62) u91 91),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1805,Z5559,Z1805,Z1805⟩,⟨Z2497,Z6478,Z2497,Z2497⟩,⟨(R Z3207 u94 94),Z7269,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3471,(R (R Z7478 u64 64) u80 80),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),Z4690,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2028 103),Z5834,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2721 53),(R Z6763 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z228,Z3726,(R Z7666 u64 64),Z228⟩,⟨(R u96 Z1219 96),(R Z5176 u62 62),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2215,(R Z6061 u94 94),Z2215,Z2215⟩,⟨(R Z2881 u64 64),(R Z6997 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4122,Z7801,(R u4 Z555 4)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z5429 u62 62) u91 91),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u78 Z2389 78),(R (R Z6310 u80 80) u94 94),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u57 Z3010 57),(R Z7142 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4406,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),(R Z5575 u62 62),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2576,(R Z6532 u64 64),Z2576,Z2576⟩,⟨Z3259,Z7320,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3539,Z7513,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1115,(R Z4724 u62 62),Z1115,Z1115⟩,⟨(R u103 Z2060 103),Z5851,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2741 117),Z6831,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3775,(R (R Z7696 u64 64) u94 94),(R u79 Z321 79)⟩,⟨(R u26 Z1294 26),(R Z5192 u62 62),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2241,(R (R Z6129 u74 74) u94 94),Z2241,Z2241⟩,⟨Z2904,(R (R Z7038 u74 74) u80 80),Z2904,Z2904⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4196 u91 91),(R Z7845 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 (R Z1657 u80 80) 96),(R (R Z5486 u62 62) u91 91),(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R u79 Z2434 79),Z6353,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R Z3074 u64 64),(R Z7196 u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z928,Z4498,Z928,Z928⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5679,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2634,(R (R Z6568 u64 64) u94 94),Z2634,Z2634⟩,⟨(R u96 Z3306 96),(R Z7405 u80 80),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3585,Z7555,(R u4 Z157 4)⟩,⟨Z1148,(R Z5099 u91 91),Z1148,Z1148⟩,⟨(R u57 Z2102 57),Z5867,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2760 53),(R Z6897 u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3806,(R Z7735 u94 94),(R u68 Z367 68)⟩,⟨Z1365,(R Z5233 u62 62),Z1365,Z1365⟩,⟨(R u106 Z2279 106),(R Z6193 u94 94),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z2929 57),(R (R Z7079 u74 74) u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u80 80),(R Z4248 u62 62),(R (R u78 (R Z700 u74 74) 78) u80 80),(R (R u78 (R Z700 u74 74) 78) u80 80)⟩,⟨(R u106 Z1746 106),(R (R Z5506 u62 62) u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2461,(R Z6409 u94 94),Z2461,Z2461⟩,⟨Z3099,(R Z7237 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u4 Z978 4),Z4604,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1957,Z5702,Z1957,Z1957⟩,⟨Z2672,Z6654,Z2672,Z2672⟩,⟨Z3353,(R (R Z7433 u64 64) u80 80),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3420,(R Z7459 u80 80),(R u1 Z14 1)⟩,⟨(R u53 Z1032 53),Z4664,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2010 103),Z5819,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2704,(R (R Z6733 u74 74) u80 80),Z2704,Z2704⟩⟩,⟨⟨(R u1 Z180 1),Z3651,(R Z7626 u64 64),(R u1 Z180 1)⟩,⟨Z1183,Z5161,Z1183,Z1183⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6010,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u117 Z2834 117),Z6953,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3866,(R Z7781 u64 64),(R Z514 u15 15)⟩,⟨(R Z1496 u94 94),Z5307,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2347,Z6274,Z2347,Z2347⟩,⟨(R u57 (R u26 Z2955 26) 57),(R Z7124 u74 74),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4366 u91 91),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1822 4),Z5563,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2504 u80 80),(R Z6490 u64 64),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R Z3232 u64 64),Z7280,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3483,(R (R Z7482 u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z1079,(R Z4702 u62 62),Z1079,Z1079⟩,⟨Z2044,Z5838,Z2044,Z2044⟩,⟨(R u53 Z2726 53),(R Z6787 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3733,(R Z7677 u64 64),(R u78 Z262 78)⟩,⟨Z1224,Z5180,Z1224,Z1224⟩,⟨Z2221,Z6082,Z2221,Z2221⟩,⟨Z2891,(R Z7008 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z563 4),Z4162,(R Z7831 u64 64),(R u4 Z563 4)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5447 u91 91),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6326 u80 80),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u57 Z3014 57),(R Z7150 u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u26 Z879 26),Z4412,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u68 Z1860 68),(R Z5579 u62 62),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2598,(R Z6538 u94 94),Z2598,Z2598⟩,⟨Z3291,(R Z7342 u64 64),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3546,Z7520,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1124 u94 94),(R Z4731 u62 62),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2065 103),(R Z5855 u62 62),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2745 117),(R (R Z6847 u64 64) u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3782,Z7718,(R u4 Z335 4)⟩,⟨(R u26 Z1302 26),(R Z5218 u91 91),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2261,(R Z6142 u74 74),Z2261,Z2261⟩,⟨Z2908,(R Z7048 u74 74),Z2908,Z2908⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4218,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u1 Z1668 1),(R (R Z5492 u62 62) u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u103 Z2438 103),(R Z6362 u94 94),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3084,(R Z7200 u80 80),Z3084,Z3084⟩⟩,⟨⟨Z941,Z4503,Z941,Z941⟩,⟨(R u117 Z1917 117),Z5689,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2648,(R Z6597 u64 64),Z2648,Z2648⟩,⟨(R u96 Z3310 96),(R Z7411 u80 80),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3593,Z7574,(R u68 Z161 68)⟩,⟨Z1154,Z5108,Z1154,Z1154⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5871 u62 62),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2782 117),Z6903,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z384 u80 80),Z3826,(R (R Z7747 u64 64) u94 94),(R Z384 u80 80)⟩,⟨(R u26 Z1398 26),Z5278,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u106 Z2284 106),Z6214,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z2933 121),(R Z7084 u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4322 u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1755 106),Z5524,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2469,Z6426,Z2469,Z2469⟩,⟨Z3103,Z7244,Z3103,Z3103⟩⟩,⟨⟨(R u4 Z986 4),Z4612,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1963,Z5706,Z1963,Z1963⟩,⟨Z2677,(R Z6670 u64 64),Z2677,Z2677⟩,⟨Z3372,(R Z7440 u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,(R Z7464 u80 80),(R u65 Z20 65)⟩,⟨(R u53 Z1043 53),Z4672,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2016 103),Z5823,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2709,(R Z6740 u74 74),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z202 65),Z3691,Z7641,(R u65 Z202 65)⟩,⟨(R Z1207 u32 32),Z5166,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2194,(R Z6026 u64 64),Z2194,Z2194⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6970 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z523,Z3881,Z7785,Z523⟩,⟨(R u26 Z1505 26),Z5311,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u78 Z2378 78),Z6286,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 Z2977 121),(R (R Z7128 u74 74) u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4388,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1831 4),Z5567,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6502,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3237,(R Z7286 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3501,(R (R Z7487 u64 64) u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1090,Z4709,Z1090,Z1090⟩,⟨(R Z2052 u39 39),Z5842,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2731 53),(R (R Z6792 u64 64) u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3739,Z7682,(R u78 Z274 78)⟩,⟨Z1235,Z5184,Z1235,Z1235⟩,⟨Z2230,(R Z6098 u64 64),Z2230,Z2230⟩,⟨Z2896,Z7022,Z2896,Z2896⟩⟩,⟨⟨(R u68 Z581 68),Z4168,(R Z7836 u64 64),(R u68 Z581 68)⟩,⟨(R u96 Z1637 96),(R (R Z5452 u62 62) u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2404,(R Z6337 u80 80),Z2404,Z2404⟩,⟨(R u121 Z3028 121),(R Z7161 u74 74),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z903,(R Z4416 u62 62),Z903,Z903⟩,⟨Z1871,Z5583,Z1871,Z1871⟩,⟨Z2605,(R Z6546 u94 94),Z2605,Z2605⟩,⟨(R u96 Z3297 96),Z7383,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3564,(R Z7525 u94 94),(R u4 Z145 4)⟩,⟨(R Z1128 u94 94),Z5067,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2072,Z5859,Z2072,Z2072⟩,⟨(R u117 Z2750 117),(R Z6873 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3789,(R Z7722 u64 64),(R u4 Z345 4)⟩,⟨(R u26 Z1313 26),Z5223,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u106 Z2269 106),(R Z6158 u74 74),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z2914 57),(R (R Z7068 u74 74) u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4226,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1700 65),(R (R Z5497 u62 62) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6374,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3090,Z7209,Z3090,Z3090⟩⟩,⟨⟨(R Z964 u91 91),(R Z4507 u62 62),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1937,Z5693,Z1937,Z1937⟩,⟨Z2661,(R Z6628 u64 64),Z2661,Z2661⟩,⟨Z3323,(R Z7418 u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3606,Z7586,(R u68 Z165 68)⟩,⟨Z1161,Z5112,Z1161,Z1161⟩,⟨(R u121 Z2126 121),(R Z5958 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2786 117),Z6914,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3830,(R Z7754 u94 94),(R u1 Z398 1)⟩,⟨(R u96 Z1439 96),Z5288,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2302,Z6226,Z2302,Z2302⟩,⟨(R u121 Z2937 121),(R Z7091 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4340 u91 91),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1788 u39 39),Z5529,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2478 u64 64),(R Z6448 u64 64),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7250 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z999 68),Z4626,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1970,Z5798,Z1970,Z1970⟩,⟨Z2681,(R Z6686 u64 64),Z2681,Z2681⟩,⟨Z3380,(R (R Z7444 u80 80) u94 94),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3388,(R (R (R Z7452 u64 64) u80 80) u94 94),(R u1 Z5 1)⟩,⟨(R u68 Z1010 68),(R Z4644 u62 62),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1975,Z5806,Z1975,Z1975⟩,⟨Z2692,(R Z6710 u64 64),Z2692,Z2692⟩⟩,⟨⟨(R u68 Z170 68),Z3635,Z7601,(R u68 Z170 68)⟩,⟨Z1176,Z5132,Z1176,Z1176⟩,⟨(R u106 Z2173 106),Z5978,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u53 Z2807 53),(R Z6933 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3840,(R Z7760 u94 94),(R u65 Z428 65)⟩,⟨Z1471,(R Z5296 u62 62),Z1471,Z1471⟩,⟨Z2318,Z6249,Z2318,Z2318⟩,⟨(R u121 Z2942 121),(R Z7098 u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4354 u91 91),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u103 Z1797 103),Z5554,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2491,Z6470,Z2491,Z2491⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7259,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3446,(R Z7475 u80 80),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),Z4682,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2025 103),(R Z5830 u62 62),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2716,Z6758,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z218 65),Z3719,Z7656,(R u65 Z218 65)⟩,⟨Z1215,Z5172,Z1215,Z1215⟩,⟨Z2210,Z6050,Z2210,Z2210⟩,⟨Z2859,Z6988,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z548 4),Z3886,Z7791,(R u4 Z548 4)⟩,⟨Z1571,(R Z5426 u91 91),Z1571,Z1571⟩,⟨(R u106 Z2385 106),(R Z6302 u80 80),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u57 Z3001 57),(R (R Z7135 u74 74) u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4400,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),Z5572,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6521,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3246,(R Z7303 u80 80),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3530,Z7510,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1105,Z4719,Z1105,Z1105⟩,⟨(R u103 Z2057 103),(R Z5848 u62 62),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2738 117),(R Z6817 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3759,(R Z7691 u94 94),(R (R Z306 u15 15) u39 39)⟩,⟨(R u121 Z1279 121),Z5189,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2238,(R Z6118 u74 74),Z2238,Z2238⟩,⟨Z2901,Z7032,Z2901,Z2901⟩⟩,⟨⟨Z619,(R Z4182 u62 62),(R Z7842 u64 64),Z619⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5482 u91 91),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R (R Z2426 u15 15) u39 39),(R (R Z6348 u64 64) u80 80),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3052,(R Z7187 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R Z916 u90 90),Z4489,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u117 Z1903 117),Z5676,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2611,(R Z6562 u94 94),Z2611,Z2611⟩,⟨(R u96 Z3303 96),(R (R Z7401 u80 80) u94 94),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3575,Z7540,(R u4 Z154 4)⟩,⟨Z1138,(R Z5095 u91 91),Z1138,Z1138⟩,⟨(R u57 Z2095 57),(R Z5864 u62 62),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2756 53),(R Z6892 u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3801,(R Z7729 u64 64),(R u4 Z353 4)⟩,⟨Z1358,Z5230,Z1358,Z1358⟩,⟨Z2274,(R Z6174 u80 80),Z2274,Z2274⟩,⟨(R u57 Z2926 57),(R (R Z7076 u74 74) u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4239,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1736 u42 42),(R Z5503 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2456,(R Z6400 u64 64),Z2456,Z2456⟩,⟨Z3096,Z7224,Z3096,Z3096⟩⟩,⟨⟨Z970,Z4594,Z970,Z970⟩,⟨Z1948,Z5698,Z1948,Z1948⟩,⟨Z2667,Z6646,Z2667,Z2667⟩,⟨Z3341,(R Z7428 u80 80),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3415,(R Z7456 u80 80),(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),Z4654,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2007 103),Z5815,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2697,Z6726,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z174 68),Z3645,(R Z7617 u64 64),(R u68 Z174 68)⟩,⟨Z1180,Z5137,Z1180,Z1180⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z5990 u94 94),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u53 Z2819 53),(R Z6942 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3860,(R (R Z7765 u64 64) u94 94),(R (R Z462 u14 14) u42 42)⟩,⟨Z1485,Z5303,Z1485,Z1485⟩,⟨Z2342,Z6258,Z2342,Z2342⟩,⟨Z2946,(R (R Z7117 u64 64) u74 74),Z2946,Z2946⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R (R Z4362 u62 62) u91 91),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u103 Z1808 103),Z5560,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2501,Z6482,Z2501,Z2501⟩,⟨(R Z3208 u94 94),Z7275,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3472,(R Z7479 u80 80),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),Z4692,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2029 103),(R Z5835 u62 62),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2722 53),(R Z6778 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3727,(R Z7672 u64 64),(R Z249 u14 14)⟩,⟨Z1221,Z5177,Z1221,Z1221⟩,⟨Z2216,(R Z6062 u94 94),Z2216,Z2216⟩,⟨(R Z2883 u64 64),(R Z6998 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4130 u91 91),Z7806,(R u4 Z557 4)⟩,⟨(R u96 Z1583 96),(R Z5430 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u78 Z2390 78),(R Z6316 u80 80),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u57 Z3011 57),(R (R Z7144 u64 64) u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4407,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1854 68),Z5576,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2581,(R Z6533 u94 94),Z2581,Z2581⟩,⟨Z3260,Z7323,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3540,Z7514,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1118,Z4726,Z1118,Z1118⟩,⟨(R u103 Z2061 103),(R Z5852 u62 62),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2742 117),Z6833,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3776,Z7699,(R u103 (R u79 Z322 79) 103)⟩,⟨(R u26 Z1299 26),(R Z5208 u91 91),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2242,(R (R Z6130 u74 74) u94 94),Z2242,Z2242⟩,⟨Z2905,(R Z7042 u74 74),Z2905,Z2905⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4200,Z7846,(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),(R Z5488 u91 91),(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨(R u103 Z2435 103),Z6354,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R Z3075 u64 64),(R Z7197 u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z935,Z4499,Z935,Z935⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5684,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2635,Z6584,Z2635,Z2635⟩,⟨Z3307,(R Z7406 u80 80),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3586,(R Z7556 u64 64),(R u4 Z158 4)⟩,⟨Z1150,(R (R Z5100 u62 62) u91 91),Z1150,Z1150⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5868 u62 62),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2763 53),(R Z6899 u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3808,(R Z7736 u94 94),(R u68 Z372 68)⟩,⟨Z1367,Z5234,Z1367,Z1367⟩,⟨(R u106 Z2280 106),(R Z6194 u94 94),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z2930 121),(R (R Z7080 u74 74) u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R u78 (R Z701 u74 74) 78) u80 80) u94 94),Z4250,(R (R (R u78 (R Z701 u74 74) 78) u80 80) u94 94),(R (R (R u78 (R Z701 u74 74) 78) u80 80) u94 94)⟩,⟨(R u106 Z1749 106),(R Z5507 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2463,(R Z6410 u94 94),Z2463,Z2463⟩,⟨Z3100,(R Z7238 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u4 Z980 4),Z4606,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1959,(R Z5703 u62 62),Z1959,Z1959⟩,⟨Z2673,Z6662,Z2673,Z2673⟩,⟨Z3355,(R (R Z7434 u80 80) u94 94),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3422,(R (R Z7460 u64 64) u80 80),(R u1 Z15 1)⟩,⟨(R u53 Z1036 53),(R Z4665 u62 62),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2012 103),Z5820,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2705,(R Z6734 u74 74),Z2705,Z2705⟩⟩,⟨⟨(R u1 Z186 1),Z3671,(R Z7632 u64 64),(R u1 Z186 1)⟩,⟨Z1186,(R Z5163 u62 62),Z1186,Z1186⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6014,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6954,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3868,Z7782,(R Z515 u15 15)⟩,⟨(R Z1497 u94 94),(R Z5308 u62 62),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2348,Z6277,Z2348,Z2348⟩,⟨(R u121 Z2973 121),(R Z7125 u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4368 u91 91),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u4 Z1825 4),(R Z5564 u62 62),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2505 u80 80),(R Z6492 u64 64),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨(R Z3233 u64 64),Z7281,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3486,(R Z7483 u80 80),(R u65 Z33 65)⟩,⟨Z1082,(R Z4704 u62 62),Z1082,Z1082⟩,⟨Z2046,Z5839,Z2046,Z2046⟩,⟨(R u53 Z2727 53),(R Z6788 u80 80),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3735,Z7678,(R u78 Z263 78)⟩,⟨(R u96 Z1226 96),(R Z5181 u62 62),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2222,Z6086,Z2222,Z2222⟩,⟨Z2892,(R Z7015 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z564 4),Z4165,Z7833,(R u4 Z564 4)⟩,⟨(R u79 Z1593 79),(R Z5448 u91 91),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u78 Z2394 78),(R Z6330 u80 80),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u57 Z3015 57),(R (R Z7151 u64 64) u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u26 Z882 26),(R Z4413 u62 62),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u68 Z1862 68),Z5580,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2599,(R Z6541 u94 94),Z2599,Z2599⟩,⟨Z3292,Z7350,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3548,(R Z7521 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1125,(R Z4732 u62 62),Z1125,Z1125⟩,⟨(R u103 Z2066 103),Z5856,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2747 117),Z6851,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3784,Z7719,(R u4 Z339 4)⟩,⟨(R u26 Z1305 26),(R Z5219 u91 91),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2264 u42 42),(R Z6146 u74 74),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z2909,(R Z7050 u74 74),Z2909,Z2909⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4220,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u1 Z1677 1),(R Z5493 u91 91),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u79 Z2440 79),(R Z6363 u94 94),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3085,(R (R Z7201 u64 64) u80 80),Z3085,Z3085⟩⟩,⟨⟨Z944,Z4504,Z944,Z944⟩,⟨Z1924,Z5690,Z1924,Z1924⟩,⟨Z2649,Z6606,Z2649,Z2649⟩,⟨Z3311,(R Z7412 u80 80),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3594,Z7576,(R u68 Z162 68)⟩,⟨Z1155,Z5109,Z1155,Z1155⟩,⟨(R u121 Z2121 121),(R Z5872 u62 62),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2783 117),Z6904,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z387,Z3827,(R Z7749 u94 94),Z387⟩,⟨Z1404,(R Z5283 u62 62),Z1404,Z1404⟩,⟨Z2287,Z6218,Z2287,Z2287⟩,⟨(R u121 Z2934 121),(R Z7086 u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4334 u91 91),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1761,Z5526,Z1761,Z1761⟩,⟨Z2472,Z6434,Z2472,Z2472⟩,⟨Z3104,Z7245,Z3104,Z3104⟩⟩,⟨⟨(R u4 Z987 4),(R Z4614 u62 62),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1965,(R Z5707 u62 62),Z1965,Z1965⟩,⟨Z2678,(R Z6672 u64 64),Z2678,Z2678⟩,⟨Z3373,(R Z7441 u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3428,(R Z7466 u80 80),(R u65 Z21 65)⟩,⟨(R u117 Z1053 117),Z4674,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2020 103),Z5825,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2710,(R Z6742 u74 74),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z206 65),Z3692,(R Z7642 u64 64),(R u65 Z206 65)⟩,⟨(R Z1208 u32 32),Z5168,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2196,(R Z6030 u74 74),Z2196,Z2196⟩,⟨(R u117 Z2845 117),Z6976,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z526 79),Z3882,(R Z7786 u64 64),(R u79 Z526 79)⟩,⟨Z1553,(R Z5312 u62 62),Z1553,Z1553⟩,⟨(R u106 Z2380 106),(R Z6289 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7131 u74 74) u94 94),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4392,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1833 4),Z5568,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6506,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3242,Z7287,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3503,Z7497,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1093,Z4711,Z1093,Z1093⟩,⟨(R Z2053 u39 39),Z5843,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2732 53),Z6795,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z277,Z3741,(R Z7684 u64 64),Z277⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5185 u62 62),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2233,(R Z6100 u64 64),Z2233,Z2233⟩,⟨Z2897,Z7023,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z592 68),Z4174,Z7837,(R u68 Z592 68)⟩,⟨(R u96 Z1639 96),(R Z5476 u91 91),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2407,(R Z6338 u80 80),Z2407,Z2407⟩,⟨(R u121 Z3036 121),(R (R Z7162 u64 64) u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z911 u90 90),Z4420,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u53 Z1879 53),(R Z5584 u62 62),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2607,(R Z6549 u94 94),Z2607,Z2607⟩,⟨(R u96 Z3299 96),Z7384,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3566,(R Z7527 u94 94),(R u4 Z146 4)⟩,⟨Z1129,Z5069,Z1129,Z1129⟩,⟨Z2073,(R Z5860 u62 62),Z2073,Z2073⟩,⟨(R u117 Z2751 117),Z6874,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3792,Z7723,(R u4 Z346 4)⟩,⟨Z1346,Z5226,Z1346,Z1346⟩,⟨(R u106 Z2270 106),(R Z6162 u74 74),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z2916 57),(R (R Z7071 u74 74) u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4228,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1706,(R Z5498 u91 91),Z1706,Z1706⟩,⟨(R u79 Z2446 79),Z6378,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3091,Z7211,Z3091,Z3091⟩⟩,⟨⟨Z966,(R Z4508 u62 62),Z966,Z966⟩,⟨Z1939,Z5694,Z1939,Z1939⟩,⟨Z2662,Z6630,Z2662,Z2662⟩,⟨Z3327,(R Z7419 u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3613,(R Z7588 u94 94),(R u68 Z166 68)⟩,⟨Z1162,(R Z5113 u62 62),Z1162,Z1162⟩,⟨(R u121 Z2128 121),Z5962,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2787 117),(R Z6916 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3833,(R Z7755 u94 94),(R u1 Z402 1)⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5290 u62 62),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2306,(R Z6232 u64 64),Z2306,Z2306⟩,⟨(R u121 Z2938 121),(R Z7092 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4342 u91 91),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1789,(R Z5530 u62 62),Z1789,Z1789⟩,⟨Z2481,Z6450,Z2481,Z2481⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7252 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z1002 68),Z4638,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1971,(R Z5800 u62 62),Z1971,Z1971⟩,⟨Z2683,(R Z6688 u64 64),Z2683,Z2683⟩,⟨Z3382,(R (R Z7447 u80 80) u94 94),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3390,(R Z7453 u80 80),(R u1 Z7 1)⟩,⟨(R u68 Z1012 68),Z4648,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1976,(R Z5809 u62 62),Z1976,Z1976⟩,⟨Z2693,(R Z6712 u64 64),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z171 68),Z3641,Z7602,(R u68 Z171 68)⟩,⟨Z1177,Z5134,Z1177,Z1177⟩,⟨(R u106 Z2174 106),Z5982,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u53 Z2808 53),(R Z6934 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3854,(R (R Z7762 u64 64) u94 94),(R u65 Z430 65)⟩,⟨Z1472,Z5297,Z1472,Z1472⟩,⟨Z2319,Z6250,Z2319,Z2319⟩,⟨(R u121 Z2943 121),(R Z7101 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z4355 u91 91),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u103 Z1802 103),(R Z5557 u62 62),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2492,Z6473,Z2492,Z2492⟩,⟨Z3205,Z7262,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3469,(R Z7476 u80 80),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),(R Z4686 u62 62),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2026 103),Z5832,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2717,Z6759,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z219 65),Z3722,Z7657,(R u65 Z219 65)⟩,⟨(R u96 Z1216 96),Z5174,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2212,Z6054,Z2212,Z2212⟩,⟨Z2878,(R Z6991 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z551 4),Z3950,(R Z7795 u64 64),(R u4 Z551 4)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5427 u91 91),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u106 Z2386 106),(R Z6306 u80 80),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u57 Z3002 57),(R (R (R Z7136 u64 64) u74 74) u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4402,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),Z5573,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6526,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3247,(R (R Z7306 u64 64) u80 80),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z88,Z3531,(R Z7511 u64 64),Z88⟩,⟨Z1108,Z4720,Z1108,Z1108⟩,⟨(R u103 Z2058 103),Z5849,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2739 117),Z6818,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3762,(R Z7693 u94 94),(R u79 Z315 79)⟩,⟨(R u121 Z1280 121),(R Z5190 u62 62),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,(R Z6122 u74 74),Z2239,Z2239⟩,⟨Z2902,(R Z7035 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4184 u62 62),Z7843,(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),(R Z5484 u91 91),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨(R u103 Z2429 103),Z6350,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3072,(R Z7191 u80 80),Z3072,Z3072⟩⟩,⟨⟨Z917,Z4490,Z917,Z917⟩,⟨(R u117 Z1905 117),Z5677,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2613,(R (R Z6565 u64 64) u94 94),Z2613,Z2613⟩,⟨Z3304,(R Z7402 u80 80),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3577,Z7552,(R u4 Z155 4)⟩,⟨Z1141,(R Z5096 u91 91),Z1141,Z1141⟩,⟨(R u57 Z2099 57),Z5865,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2757 53),(R Z6893 u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3803,(R Z7731 u64 64),(R u68 Z361 68)⟩,⟨Z1363,Z5231,Z1363,Z1363⟩,⟨Z2275,Z6186,Z2275,Z2275⟩,⟨(R u57 Z2927 57),(R (R Z7077 u74 74) u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4242,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u106 Z1743 106),(R (R Z5504 u62 62) u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2458,Z6402,Z2458,Z2458⟩,⟨Z3097,(R Z7226 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u4 Z973 4),Z4596,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1950,Z5699,Z1950,Z1950⟩,⟨Z2668,(R Z6650 u64 64),Z2668,Z2668⟩,⟨Z3351,(R Z7429 u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,(R Z7457 u80 80),(R u1 Z12 1)⟩,⟨Z1023,Z4658,Z1023,Z1023⟩,⟨(R u103 Z2008 103),(R Z5816 u62 62),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2700,(R Z6730 u64 64),Z2700,Z2700⟩⟩,⟨⟨Z175,Z3647,Z7619,Z175⟩,⟨Z1181,Z5157,Z1181,Z1181⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6002,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u53 Z2821 53),(R (R Z6945 u64 64) u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z493,Z3861,(R (R Z7767 u64 64) u94 94),Z493⟩,⟨Z1490,(R Z5305 u62 62),Z1490,Z1490⟩,⟨Z2345,Z6266,Z2345,Z2345⟩,⟨(R u57 Z2948 57),(R Z7119 u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R (R Z4363 u62 62) u91 91),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨Z1815,Z5561,Z1815,Z1815⟩,⟨(R Z2502 u80 80),Z6486,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨(R Z3209 u94 94),(R Z7277 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3473,(R Z7480 u80 80),(R u65 Z30 65)⟩,⟨Z1070,Z4695,Z1070,Z1070⟩,⟨Z2030,Z5836,Z2030,Z2030⟩,⟨(R u53 Z2724 53),(R Z6779 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3729,Z7673,(R Z250 u14 14)⟩,⟨(R u96 Z1222 96),Z5178,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2219,Z6074,Z2219,Z2219⟩,⟨(R Z2884 u64 64),(R (R Z7000 u64 64) u94 94),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4134,(R Z7807 u64 64),(R u4 Z560 4)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5445 u91 91),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u106 Z2391 106),(R Z6318 u80 80),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u57 Z3012 57),(R Z7146 u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z859,Z4408,Z859,Z859⟩,⟨(R u68 Z1857 68),Z5577,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2582,(R Z6534 u94 94),Z2582,Z2582⟩,⟨Z3261,(R Z7331 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3543,Z7516,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1121,(R Z4729 u62 62),Z1121,Z1121⟩,⟨(R u103 Z2062 103),Z5853,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2743 117),Z6834,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3778,Z7706,(R u103 (R u79 Z327 79) 103)⟩,⟨(R u26 Z1300 26),(R Z5215 u91 91),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2248,(R Z6134 u74 74),Z2248,Z2248⟩,⟨Z2906,(R Z7046 u74 74),Z2906,Z2906⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4206,(R Z7847 u64 64),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1659,(R Z5490 u91 91),Z1659,Z1659⟩,⟨(R u103 (R u79 Z2436 79) 103),Z6358,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨(R Z3077 u64 64),(R Z7198 u80 80),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z938,Z4501,Z938,Z938⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5685 u62 62),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2639,Z6592,Z2639,Z2639⟩,⟨(R u96 Z3308 96),(R Z7407 u80 80),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3589,Z7557,(R u68 Z159 68)⟩,⟨Z1151,(R Z5101 u91 91),Z1151,Z1151⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5869 u62 62),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2780 117),(R (R Z6900 u64 64) u74 74),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3809,(R Z7737 u94 94),(R u68 Z373 68)⟩,⟨Z1394,(R Z5256 u62 62),Z1394,Z1394⟩,⟨(R u106 Z2281 106),Z6206,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z2931 121),(R (R (R Z7081 u64 64) u74 74) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z4252,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1750,(R (R Z5508 u62 62) u91 91),Z1750,Z1750⟩,⟨Z2465,Z6414,Z2465,Z2465⟩,⟨Z3101,Z7242,Z3101,Z3101⟩⟩,⟨⟨(R u4 Z982 4),Z4607,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1961,Z5704,Z1961,Z1961⟩,⟨Z2674,Z6666,Z2674,Z2674⟩,⟨Z3357,(R Z7438 u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R Z7461 u80 80),(R u1 Z16 1)⟩,⟨(R u53 Z1038 53),(R Z4666 u62 62),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2013 103),(R Z5821 u62 62),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2706,(R Z6736 u74 74),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z192 1),Z3675,(R Z7633 u94 94),(R u1 Z192 1)⟩,⟨Z1192,Z5164,Z1192,Z1192⟩,⟨Z2189,Z6018,Z2189,Z2189⟩,⟨(R u117 Z2836 117),(R Z6958 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z517,Z3875,Z7783,Z517⟩,⟨(R Z1498 u94 94),Z5309,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2350,Z6278,Z2350,Z2350⟩,⟨(R u121 Z2974 121),(R Z7126 u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4376,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1827 4),Z5565,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2506 u80 80),(R Z6493 u94 94),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨(R Z3234 u64 64),(R Z7282 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R Z7484 u80 80),(R u65 Z34 65)⟩,⟨Z1087,Z4706,Z1087,Z1087⟩,⟨Z2050,Z5840,Z2050,Z2050⟩,⟨(R u53 Z2728 53),(R Z6789 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3737,Z7679,(R u78 Z268 78)⟩,⟨(R u96 Z1228 96),Z5182,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2224,Z6090,Z2224,Z2224⟩,⟨Z2894,Z7018,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z566 4),Z4166,Z7834,(R u4 Z566 4)⟩,⟨(R u79 Z1595 79),(R Z5450 u91 91),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2401,(R Z6333 u80 80),Z2401,Z2401⟩,⟨(R u121 Z3026 121),(R Z7159 u74 74),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z887,(R Z4414 u62 62),Z887,Z887⟩,⟨(R u68 Z1863 68),Z5581,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2601,(R Z6542 u94 94),Z2601,Z2601⟩,⟨(R u96 Z3294 96),(R Z7352 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3550,(R Z7522 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1126 u94 94),(R Z5058 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2068,Z5857,Z2068,Z2068⟩,⟨(R u117 Z2748 117),(R Z6855 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3786,Z7720,(R u4 Z340 4)⟩,⟨(R u26 Z1310 26),(R (R Z5220 u62 62) u91 91),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2266 u42 42),(R Z6150 u74 74),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z2910,(R (R Z7052 u64 64) u74 74),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z631 78),Z4222,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1689 65),(R Z5495 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 (R u79 Z2442 79) 103),Z6366,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3086,Z7204,Z3086,Z3086⟩⟩,⟨⟨Z947,(R Z4505 u62 62),Z947,Z947⟩,⟨Z1931,(R Z5691 u62 62),Z1931,Z1931⟩,⟨Z2659,Z6622,Z2659,Z2659⟩,⟨Z3317,(R Z7414 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3595,(R Z7577 u64 64),(R u68 Z163 68)⟩,⟨Z1158,Z5110,Z1158,Z1158⟩,⟨(R u121 Z2123 121),(R Z5914 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2784 117),(R Z6907 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3828,(R Z7751 u94 94),(R u1 Z389 1)⟩,⟨(R Z1419 u32 32),Z5284,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2293,Z6222,Z2293,Z2293⟩,⟨(R u121 Z2935 121),(R Z7087 u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4336 u91 91),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,Z5527,Z1765,Z1765⟩,⟨(R Z2475 u64 64),Z6442,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3105,(R Z7247 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u4 Z989 4),(R Z4616 u62 62),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1968,Z5792,Z1968,Z1968⟩,⟨Z2679,Z6678,Z2679,Z2679⟩,⟨Z3375,(R Z7442 u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3430,(R Z7472 u80 80),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),Z4676,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2021 103),(R Z5826 u62 62),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2713,(R Z6746 u74 74),Z2713,Z2713⟩⟩,⟨⟨(R u65 Z207 65),Z3696,(R Z7643 u94 94),(R u65 Z207 65)⟩,⟨(R u96 Z1210 96),Z5169,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2198,Z6034,Z2198,Z2198⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6977,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3883,Z7787,(R u79 Z532 79)⟩,⟨Z1564,(R Z5423 u91 91),Z1564,Z1564⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6290 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7132 u74 74) u94 94),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4394,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1834 4),Z5569,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6510,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3243,Z7290,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3505,Z7501,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1098,(R Z4714 u62 62),Z1098,Z1098⟩,⟨(R Z2054 u39 39),Z5844,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u53 Z2735 53),(R Z6796 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z281,Z3750,(R Z7686 u64 64),Z281⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5186,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2235,(R Z6102 u74 74),Z2235,Z2235⟩,⟨Z2898,(R Z7026 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),Z4175,Z7838,(R (R Z595 u74 74) u80 80)⟩,⟨(R u96 Z1641 96),(R Z5477 u91 91),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2413,(R Z6342 u80 80),Z2413,Z2413⟩,⟨(R u121 Z3037 121),(R Z7163 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z913,Z4478,Z913,Z913⟩,⟨(R u53 Z1888 53),Z5585,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2608,(R Z6553 u94 94),Z2608,Z2608⟩,⟨(R u96 Z3300 96),Z7388,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3568,(R (R Z7530 u64 64) u94 94),(R u4 Z147 4)⟩,⟨Z1134,(R Z5071 u62 62),Z1134,Z1134⟩,⟨Z2076,Z5861,Z2076,Z2076⟩,⟨(R u117 Z2752 117),Z6881,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3795,Z7724,(R u4 Z347 4)⟩,⟨Z1347,Z5227,Z1347,Z1347⟩,⟨(R u106 Z2271 106),(R (R Z6166 u64 64) u74 74),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z2917 57),(R (R (R Z7072 u74 74) u80 80) u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4230,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1712,(R Z5499 u91 91),Z1712,Z1712⟩,⟨(R u103 (R u79 Z2447 79) 103),Z6382,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3092,Z7212,Z3092,Z3092⟩⟩,⟨⟨(R Z967 u91 91),Z4512,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1942,Z5695,Z1942,Z1942⟩,⟨Z2663,Z6634,Z2663,Z2663⟩,⟨Z3331,(R Z7421 u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3620,(R (R Z7596 u64 64) u94 94),(R u68 Z167 68)⟩,⟨Z1165,Z5114,Z1165,Z1165⟩,⟨(R u106 Z2163 106),Z5966,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u117 Z2788 117),Z6919,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3835,(R Z7756 u94 94),(R u1 Z405 1)⟩,⟨Z1447,Z5291,Z1447,Z1447⟩,⟨Z2308,Z6238,Z2308,Z2308⟩,⟨(R u121 Z2939 121),(R Z7093 u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4346 u91 91),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1790 u39 39),Z5531,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2483,(R Z6453 u94 94),Z2483,Z2483⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7253 u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4641 u62 62),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1972,Z5801,Z1972,Z1972⟩,⟨Z2684,Z6694,Z2684,Z2684⟩,⟨Z3384,(R (R Z7448 u80 80) u94 94),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,(R Z7454 u80 80),(R u1 Z8 1)⟩,⟨(R u68 Z1013 68),Z4649,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2004 103),(R Z5812 u62 62),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2694,(R Z6716 u80 80),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z172 68),Z3642,Z7603,(R u68 Z172 68)⟩,⟨Z1178,Z5135,Z1178,Z1178⟩,⟨(R u106 Z2176 106),Z5986,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u53 Z2810 53),(R Z6940 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3858,(R Z7763 u94 94),(R u65 Z431 65)⟩,⟨Z1473,(R Z5301 u62 62),Z1473,Z1473⟩,⟨Z2321,(R Z6253 u94 94),Z2321,Z2321⟩,⟨(R u121 Z2944 121),(R (R Z7106 u64 64) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z4356 u91 91),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u103 Z1803 103),Z5558,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2494,Z6474,Z2494,Z2494⟩,⟨(R Z3206 u94 94),(R Z7264 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3470,(R Z7477 u80 80),(R u65 Z27 65)⟩,⟨(R u117 Z1065 117),(R Z4688 u62 62),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2027 103),(R Z5833 u62 62),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2718,Z6761,Z2718,Z2718⟩⟩,⟨⟨Z225,Z3725,(R Z7659 u64 64),Z225⟩,⟨(R u96 Z1217 96),Z5175,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2213,Z6058,Z2213,Z2213⟩,⟨(R Z2880 u64 64),(R Z6995 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z3954,(R Z7796 u64 64),(R u4 Z554 4)⟩,⟨(R u96 Z1581 96),(R Z5428 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u106 (R u78 Z2387 78) 106),(R (R Z6309 u80 80) u94 94),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R u57 Z3003 57),(R Z7140 u74 74),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4404,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1851 68),Z5574,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2560,(R Z6529 u64 64),Z2560,Z2560⟩,⟨Z3258,Z7317,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3538,(R Z7512 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1114,(R Z4722 u62 62),Z1114,Z1114⟩,⟨(R u103 Z2059 103),(R Z5850 u62 62),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2740 117),(R Z6828 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3763,(R Z7695 u94 94),(R u103 (R u79 Z316 79) 103)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5191,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2240,(R Z6126 u74 74),Z2240,Z2240⟩,⟨Z2903,(R Z7036 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4186,Z7844,(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),(R Z5485 u91 91),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨(R u103 Z2432 103),Z6351,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3073 u64 64),(R Z7194 u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z922,Z4491,Z922,Z922⟩,⟨(R u117 Z1907 117),(R Z5678 u62 62),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2623,(R (R Z6566 u64 64) u94 94),Z2623,Z2623⟩,⟨(R u96 Z3305 96),(R Z7403 u80 80),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3579,Z7553,(R u4 Z156 4)⟩,⟨Z1146,(R Z5098 u91 91),Z1146,Z1146⟩,⟨(R u57 Z2100 57),(R Z5866 u62 62),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2759 53),(R Z6895 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3805,(R Z7732 u64 64),(R u68 Z366 68)⟩,⟨Z1364,Z5232,Z1364,Z1364⟩,⟨Z2278,Z6190,Z2278,Z2278⟩,⟨(R u57 Z2928 57),(R (R Z7078 u74 74) u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R (R u78 (R Z699 u74 74) 78) u80 80) u94 94),(R Z4246 u62 62),(R (R (R u78 (R Z699 u74 74) 78) u80 80) u94 94),(R (R (R u78 (R Z699 u74 74) 78) u80 80) u94 94)⟩,⟨Z1744,(R Z5505 u91 91),Z1744,Z1744⟩,⟨Z2459,Z6406,Z2459,Z2459⟩,⟨Z3098,Z7235,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z976 4),Z4600,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1951,(R Z5700 u62 62),Z1951,Z1951⟩,⟨Z2671,(R Z6652 u64 64),Z2671,Z2671⟩,⟨Z3352,(R Z7430 u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3418,(R Z7458 u80 80),(R u1 Z13 1)⟩,⟨(R u53 Z1027 53),Z4662,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2009 103),Z5817,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2703,(R Z6731 u74 74),Z2703,Z2703⟩⟩,⟨⟨(R u1 Z176 1),Z3649,Z7621,(R u1 Z176 1)⟩,⟨Z1182,Z5158,Z1182,Z1182⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6006,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u117 Z2833 117),Z6952,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z503,Z3862,(R (R Z7768 u64 64) u94 94),Z503⟩,⟨(R Z1495 u94 94),Z5306,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2346,Z6270,Z2346,Z2346⟩,⟨(R u57 (R u26 Z2950 26) 57),(R Z7122 u74 74),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4364 u62 62) u91 91),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1818,Z5562,Z1818,Z1818⟩,⟨(R Z2503 u80 80),(R Z6489 u64 64),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3211,Z7279,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3475,(R Z7481 u80 80),(R u65 Z31 65)⟩,⟨Z1076,Z4696,Z1076,Z1076⟩,⟨Z2041,(R Z5837 u62 62),Z2041,Z2041⟩,⟨(R u53 Z2725 53),(R Z6785 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3732,Z7674,(R Z254 u14 14)⟩,⟨(R u96 Z1223 96),Z5179,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2220,Z6078,Z2220,Z2220⟩,⟨(R Z2885 u64 64),Z7005,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4143,Z7821,(R u4 Z561 4)⟩,⟨(R u96 Z1588 96),(R Z5446 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6322 u80 80),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R u57 Z3013 57),(R Z7147 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z864,Z4410,Z864,Z864⟩,⟨(R u68 Z1859 68),Z5578,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2585,(R Z6537 u94 94),Z2585,Z2585⟩,⟨Z3263,Z7334,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3545,Z7518,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1123 u94 94),(R Z4730 u62 62),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2064 103),Z5854,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2744 117),(R Z6838 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z334,Z3780,(R Z7717 u64 64),Z334⟩,⟨(R u26 Z1301 26),(R Z5217 u91 91),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2252,(R Z6138 u74 74),Z2252,Z2252⟩,⟨Z2907,(R Z7047 u74 74),Z2907,Z2907⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4208,(R Z7850 u64 64),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u1 Z1663 1),(R Z5491 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u79 Z2437 79),(R Z6361 u94 94),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R Z3078 u64 64),(R Z7199 u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z940,Z4502,Z940,Z940⟩,⟨(R u117 Z1914 117),Z5687,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2646,Z6594,Z2646,Z2646⟩,⟨(R u96 Z3309 96),(R Z7409 u80 80),(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3591,Z7567,(R u68 Z160 68)⟩,⟨Z1153,Z5107,Z1153,Z1153⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5870,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2781 117),(R Z6902 u80 80),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3823,(R (R Z7740 u64 64) u94 94),(R u68 Z379 68)⟩,⟨(R u26 Z1397 26),Z5277,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u106 Z2282 106),Z6210,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z2932 121),(R Z7083 u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R u78 (R Z704 u74 74) 78) u80 80) u94 94),(R Z4314 u91 91),(R (R (R u78 (R Z704 u74 74) 78) u80 80) u94 94),(R (R (R u78 (R Z704 u74 74) 78) u80 80) u94 94)⟩,⟨(R u106 Z1752 106),Z5523,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2467,Z6422,Z2467,Z2467⟩,⟨Z3102,Z7243,Z3102,Z3102⟩⟩,⟨⟨(R u4 Z984 4),Z4610,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1962,(R Z5705 u62 62),Z1962,Z1962⟩,⟨Z2675,(R Z6669 u64 64),Z2675,Z2675⟩,⟨Z3359,(R Z7439 u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3425,(R Z7462 u80 80),(R u1 Z18 1)⟩,⟨(R u53 Z1041 53),(R Z4668 u62 62),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2014 103),Z5822,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2707,(R Z6737 u74 74),Z2707,Z2707⟩⟩,⟨⟨(R u1 Z193 1),Z3677,Z7635,(R u1 Z193 1)⟩,⟨(R Z1203 u32 32),Z5165,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2193,Z6022,Z2193,Z2193⟩,⟨(R u117 Z2843 117),Z6967,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3880,Z7784,(R Z518 u15 15)⟩,⟨Z1499,(R Z5310 u62 62),Z1499,Z1499⟩,⟨(R u106 Z2375 106),Z6282,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7127 u64 64) u74 74),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4386,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1828 4),Z5566,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6494 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3235 u64 64),Z7283,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3498,(R (R Z7485 u64 64) u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,Z4708,Z1088,Z1088⟩,⟨(R Z2051 u39 39),(R Z5841 u62 62),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u53 Z2729 53),(R Z6791 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3738,(R Z7681 u64 64),(R u78 Z269 78)⟩,⟨Z1231,Z5183,Z1231,Z1231⟩,⟨Z2225,Z6094,Z2225,Z2225⟩,⟨Z2895,(R Z7021 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z580 68),Z4167,Z7835,(R u68 Z580 68)⟩,⟨(R u79 Z1599 79),(R Z5451 u91 91),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2402,(R Z6336 u80 80),Z2402,Z2402⟩,⟨(R u121 Z3027 121),(R Z7160 u74 74),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z897,(R Z4415 u62 62),Z897,Z897⟩,⟨(R u68 Z1864 68),(R Z5582 u62 62),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2602,(R Z6545 u94 94),Z2602,Z2602⟩,⟨Z3295,(R (R Z7361 u64 64) u94 94),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3563,(R Z7523 u94 94),(R u4 Z144 4)⟩,⟨(R Z1127 u94 94),Z5059,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2070,(R Z5858 u62 62),Z2070,Z2070⟩,⟨(R u117 Z2749 117),Z6869,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3787,Z7721,(R u4 Z341 4)⟩,⟨(R u26 Z1312 26),(R Z5221 u91 91),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2268 u42 42),(R Z6154 u74 74),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z2911,(R Z7065 u74 74),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z633 78),Z4224,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1692 65),(R Z5496 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u103 Z2444 103),Z6370,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3088,(R Z7205 u94 94),Z3088,Z3088⟩⟩,⟨⟨Z956,(R Z4506 u62 62),Z956,Z956⟩,⟨Z1935,Z5692,Z1935,Z1935⟩,⟨Z2660,(R Z6626 u64 64),Z2660,Z2660⟩,⟨Z3319,(R Z7417 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3596,Z7582,(R u68 Z164 68)⟩,⟨Z1160,Z5111,Z1160,Z1160⟩,⟨(R u121 Z2125 121),Z5954,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2785 117),Z6910,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3829,(R (R Z7753 u64 64) u94 94),(R u1 Z392 1)⟩,⟨(R u96 Z1438 96),Z5285,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2299,Z6224,Z2299,Z2299⟩,⟨(R u121 Z2936 121),(R Z7089 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4338 u91 91),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1787 u39 39),Z5528,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2477 u64 64),(R Z6446 u64 64),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7248 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z990 4),Z4622,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1969,(R Z5794 u62 62),Z1969,Z1969⟩,⟨Z2680,Z6682,Z2680,Z2680⟩,⟨Z3376,(R (R Z7443 u64 64) u80 80),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3441,(R (R Z7473 u64 64) u80 80),(R u65 Z23 65)⟩,⟨(R u117 Z1058 117),Z4678,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2022 103),Z5827,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2714,(R (R Z6747 u64 64) u74 74),Z2714,Z2714⟩⟩,⟨⟨(R u65 Z208 65),Z3716,(R Z7650 u94 94),(R u65 Z208 65)⟩,⟨Z1212,(R Z5170 u62 62),Z1212,Z1212⟩,⟨Z2204,(R Z6042 u80 80),Z2204,Z2204⟩,⟨(R u117 Z2847 117),Z6978,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3884,Z7788,(R Z543 u91 91)⟩,⟨Z1566,(R Z5424 u91 91),Z1566,Z1566⟩,⟨(R u78 Z2383 78),(R Z6294 u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z2999,(R (R Z7133 u74 74) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z833,Z4396,Z833,Z833⟩,⟨(R u4 Z1836 4),(R Z5570 u62 62),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6514,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3244,(R Z7291 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3506,(R Z7502 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1101,(R Z4716 u62 62),Z1101,Z1101⟩,⟨(R Z2055 u39 39),(R Z5845 u62 62),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2736 53),Z6800,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3756,(R Z7687 u64 64),(R (R Z303 u15 15) u39 39)⟩,⟨(R u57 Z1248 57),Z5187,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2236,(R (R Z6110 u74 74) u80 80),Z2236,Z2236⟩,⟨Z2899,Z7027,Z2899,Z2899⟩⟩,⟨⟨Z599,Z4178,(R Z7839 u64 64),Z599⟩,⟨(R u96 Z1650 96),(R Z5478 u91 91),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2423 u15 15) u39 39),(R (R Z6345 u64 64) u80 80),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨(R u121 Z3039 121),(R Z7164 u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z914 u90 90),Z4482,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u53 Z1891 53),(R Z5586 u62 62),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2609,(R Z6557 u94 94),Z2609,Z2609⟩,⟨Z3301,(R Z7399 u80 80),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3572,Z7535,(R u4 Z152 4)⟩,⟨Z1135,Z5072,Z1135,Z1135⟩,⟨Z2082,(R Z5862 u62 62),Z2082,Z2082⟩,⟨Z2753,(R Z6888 u74 74),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z351 4),Z3797,(R Z7726 u64 64),(R u4 Z351 4)⟩,⟨Z1349,Z5228,Z1349,Z1349⟩,⟨(R u106 Z2272 106),(R (R Z6168 u64 64) u74 74),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z2920 57),(R (R Z7073 u74 74) u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4236,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1734 u42 42),(R (R Z5501 u62 62) u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2454,Z6394,Z2454,Z2454⟩,⟨Z3094,Z7220,Z3094,Z3094⟩⟩,⟨⟨(R Z968 u91 91),Z4590,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1945,(R Z5696 u62 62),Z1945,Z1945⟩,⟨Z2665,Z6638,Z2665,Z2665⟩,⟨Z3337,(R (R Z7422 u64 64) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3632,Z7599,(R u68 Z168 68)⟩,⟨Z1167,Z5129,Z1167,Z1167⟩,⟨(R u106 Z2164 106),(R Z5970 u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u117 Z2789 117),Z6920,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3837,(R (R Z7758 u64 64) u94 94),(R u65 Z424 65)⟩,⟨Z1450,Z5294,Z1450,Z1450⟩,⟨Z2313,Z6242,Z2313,Z2313⟩,⟨(R u121 Z2940 121),(R (R Z7094 u64 64) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4350 u91 91),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1791 u39 39),Z5551,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2485,(R Z6454 u94 94),Z2485,Z2485⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7254 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4642 u62 62),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1973,Z5802,Z1973,Z1973⟩,⟨Z2690,Z6702,Z2690,Z2690⟩,⟨Z3385,(R (R Z7449 u80 80) u94 94),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31458 ok31458)
