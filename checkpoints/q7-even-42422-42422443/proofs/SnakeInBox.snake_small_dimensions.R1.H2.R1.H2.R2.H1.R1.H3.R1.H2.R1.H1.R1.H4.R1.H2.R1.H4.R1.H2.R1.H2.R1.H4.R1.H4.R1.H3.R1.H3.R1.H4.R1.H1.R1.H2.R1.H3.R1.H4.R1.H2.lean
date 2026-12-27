import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s41060 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1121531563521802424) (lf 6936651393026784149524) (lf 90117)) (node (lf 1297071879269629968) (lf 963864887183458348) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 4228341815) (lf 864793387331960886) (lf 4228341815) (lf 4228341815)) (node (lf 9076798002144061571270) (lf 1130511269347491872) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 1646761) (lf 3162383) (lf 7231916392896497319958) (lf 1646761)) (node (lf 1400875) (lf 1144016568860000314) (lf 1400875) (lf 1400875)) (node (lf 11953832472922519257092) (lf 9372080998813587701818) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 122610245099679) (lf 1022420481854636088) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 12013707411) (lf 3244349) (lf 7674728328156437577760) (lf 12013707411)) (node (lf 864788446778294416) (lf 1117019160485757030) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 51132458688581) (lf 9298194960918998990938) (lf 51132458688581) (lf 51132458688581)) (node (lf 811051) (lf 7674485122781442850828) (lf 811051) (lf 811051))) (node (node (lf 14698373279) (lf 3441003) (lf 8191210153817619808312) (lf 14698373279)) (node (lf 864792845361676440) (lf 9297996777246626889772) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14027448525) (lf 1130507969604599822) (lf 14027448525) (lf 14027448525)) (node (lf 1007667) (lf 5903633721598635327502) (lf 1007667) (lf 1007667)))) (node (node (node (lf 1204363) (lf 68727329366109) (lf 7231862348601457147924) (lf 1204363)) (node (lf 12013887651) (lf 864790093561856052) (lf 12013887651) (lf 12013887651)) (node (lf 1144019871287689374) (lf 13690830902) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 16711885015) (lf 1130506871569350692) (lf 16711885015) (lf 16711885015))) (node (node (lf 9887652990688889487364) (lf 3326231) (lf 7674701301061115166742) (lf 9887652990688889487364)) (node (lf 90673421238059478307651620) (lf 1144019867529101376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217785703672605851654) (lf 9298194946625347829824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811043) (lf 1130512370738184252) (lf 811043) (lf 811043))) (node (node (lf 12147957909) (lf 3457357) (lf 7010591500505180471332) (lf 12147957909)) (node (lf 31339638464533) (lf 98966650126366) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724033677) (lf 9298276032309361573990) (lf 114912724033677) (lf 114912724033677)) (node (lf 1663147) (lf 8191029985643268849676) (lf 1663147) (lf 1663147))) (node (node (lf 12684894349) (lf 3219847) (lf 7969930291925018607676) (lf 12684894349)) (node (lf 12819325107) (lf 125355869110316) (lf 12819325107) (lf 12819325107)) (node (lf 14430134467) (lf 846758100450377748) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 6936696425724523053070) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1105927) (lf 1148555359906676926) (lf 7969840197942238478356) (lf 1105927)) (node (lf 8412490009117514285188) (lf 113258623778870) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35737953509409) (lf 1144039658134208566) (lf 35737953509409) (lf 35737953509409)) (node (lf 14832853195) (lf 1130504672680280102) (lf 14832853195) (lf 14832853195))) (node (node (lf 113810124972175) (lf 3211559) (lf 6493992592248802672672) (lf 113810124972175)) (node (lf 6936768500368374268044) (lf 1026938371845161046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416071) (lf 9298185946023162839116) (lf 5436416071) (lf 5436416071)) (node (lf 13208400242012121219110) (lf 1130522266477199422) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1677910037) (lf 3211609) (lf 8117396146029278461990) (lf 1677910037)) (node (lf 9002857885867424759956) (lf 9371873817837565493278) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 43435743043599) (lf 1130504670935449612) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484301) (lf 7231916387398939181068) (lf 16980484301) (lf 16980484301))) (node (node (lf 52231030431767) (lf 3277185) (lf 8191345269503022563398) (lf 52231030431767)) (node (lf 11658900734477227950124) (lf 1144013269854765108) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1098999269854691524) (lf 1022413882503069718) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2072821) (lf 8191102044336818536462) (lf 2072821) (lf 2072821)))) (node (node (node (lf 598057) (lf 3482023) (lf 7674566193072293806102) (lf 598057)) (node (lf 2751782949) (lf 139647037456438) (lf 2751782949) (lf 2751782949)) (node (lf 869299194305118368) (lf 113262180548666) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2072797) (lf 1130504673351368752) (lf 2072797) (lf 2072797))) (node (node (lf 5436219409) (lf 3522869) (lf 7305739403486046912544) (lf 5436219409)) (node (lf 11142328850567661961230) (lf 16644104312) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 5302231115) (lf 119861129461846) (lf 5302231115) (lf 5302231115)) (node (lf 2040037) (lf 1130524466037358662) (lf 2040037) (lf 2040037))) (node (node (lf 14563877013) (lf 3244383) (lf 7674692308155511570480) (lf 14563877013)) (node (lf 66524279136309) (lf 7896017206044386557996) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609439662223) (lf 1130484879860072462) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958097) (lf 7305793435686459179020) (lf 1958097) (lf 1958097))) (node (node (lf 12819095703) (lf 1035914784640122910) (lf 12819095703) (lf 12819095703)) (node (lf 16980123837) (lf 113261777895476) (lf 16980123837) (lf 16980123837)) (node (lf 103367511432038939215151126) (lf 1022439171270885398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114800375) (lf 7674701296663068655630) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 548875) (lf 1007707) (lf 7969669061156398088212) (lf 548875)) (node (lf 12953329823) (lf 1026915282100977708) (lf 12953329823) (lf 12953329823)) (node (lf 8523341883) (lf 981886979388424246) (lf 8523341883) (lf 8523341883)) (node (lf 9076798002144061472918) (lf 1130517866417356832) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 5033287691) (lf 3326223) (lf 7010591492808599076886) (lf 5033287691)) (node (lf 11611234467) (lf 927847085414924352) (lf 11611234467) (lf 11611234467)) (node (lf 13758931139) (lf 8043744292016778559552) (lf 13758931139) (lf 13758931139)) (node (lf 122609976598687) (lf 1022425979412856888) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 14161207443) (lf 3178821) (lf 8117504229121800667168) (lf 14161207443)) (node (lf 3959873587) (lf 1144040758250029158) (lf 3959873587) (lf 3959873587)) (node (lf 44535388872717) (lf 138553766936676) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 6936642381429482881036) (lf 1941731) (lf 1941731))) (node (node (lf 1319053) (lf 3285391) (lf 8117504242315940200504) (lf 1319053)) (node (lf 1116998273120665752) (lf 105564659515436) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 14027432137) (lf 1130517865209397262) (lf 14027432137) (lf 14027432137)) (node (lf 111830139851395718072385586) (lf 6789077437138304417806) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1597587) (lf 1139548161054572732) (lf 7010510426915794632724) (lf 1597587)) (node (lf 55528357437477) (lf 1026919680013271092) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581121) (lf 1135020364117164086) (lf 1581121) (lf 1581121)) (node (lf 16711885001) (lf 1022425978070679588) (lf 16711885001) (lf 16711885001))) (node (node (lf 9887797121270329483268) (lf 3178785) (lf 7305793441184017317910) (lf 9887797121270329483268)) (node (lf 103915728511147) (lf 1035940073541779532) (lf 103915728511147) (lf 103915728511147)) (node (lf 118210990497987) (lf 113263388508236) (lf 118210990497987) (lf 118210990497987)) (node (lf 1859747) (lf 972880880249536572) (lf 1859747) (lf 1859747))) (node (node (lf 47832447049751) (lf 3457359) (lf 8117414159328276348964) (lf 47832447049751)) (node (lf 93091568025196665124454420) (lf 10603642910) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 130305886822541) (lf 1022395190134030348) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 6936696424625011425292) (lf 7315693645) (lf 7315693645))) (node (node (lf 14832607381) (lf 3441021) (lf 8191345264005464424508) (lf 14832607381)) (node (lf 35738222026805) (lf 139649520484396) (lf 35738222026805) (lf 35738222026805)) (node (lf 14564352197) (lf 1022424877485293588) (lf 14564352197) (lf 14564352197)) (node (lf 9224480056518695862450) (lf 8117288046444081840142) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 581639) (lf 8523817025) (lf 7969849205141493235732) (lf 581639)) (node (lf 1368103) (lf 119855693643830) (lf 1368103) (lf 1368103)) (node (lf 106115691421881) (lf 7527136375461634375738) (lf 106115691421881) (lf 106115691421881)) (node (lf 1810525) (lf 1022421580158320678) (lf 1810525) (lf 1810525))) (node (node (lf 927828394321764486) (lf 3457325) (lf 8191093047033168429088) (lf 927828394321764486)) (node (lf 8707709974640019669132) (lf 14630469639) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973352521) (lf 9298122896727891165262) (lf 5973352521) (lf 5973352521)) (node (lf 16577781959) (lf 1022425980218163268) (lf 16577781959) (lf 16577781959))) (node (node (lf 2214797333) (lf 3342681) (lf 8117414160427787976742) (lf 2214797333)) (node (lf 31339772796951) (lf 119857371365406) (lf 31339772796951) (lf 31339772796951)) (node (lf 100949364644900102929432590) (lf 1022424876948422668) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735143) (lf 6936804511016068513804) (lf 8523735143) (lf 8523735143))) (node (node (lf 86441664369572614550765582) (lf 774706006386376734) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139101174472891) (lf 8043618184630142189620) (lf 139101174472891) (lf 139101174472891)) (node (lf 1098999269451923604) (lf 846759199962005526) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007221) (lf 6936804512115580141582) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1253511) (lf 3178761) (lf 6125057705276382412822) (lf 1253511)) (node (lf 3825541157) (lf 927843786880041018) (lf 3825541157) (lf 3825541157)) (node (lf 1597507) (lf 119859250413626) (lf 1597507) (lf 1597507)) (node (lf 69825364451415) (lf 1022421580829409328) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 14026940559) (lf 3522871) (lf 8191183119025716002848) (lf 14026940559)) (node (lf 3288703017) (lf 16912539772) (lf 3288703017) (lf 3288703017)) (node (lf 6107521091) (lf 125358687682646) (lf 6107521091) (lf 6107521091)) (node (lf 16711983273) (lf 1022438075651555408) (lf 16711983273) (lf 16711983273))) (node (node (lf 7969822190145161576596) (lf 3391845) (lf 8191210149419573297200) (lf 7969822190145161576596)) (node (lf 66524279119913) (lf 9371756731943835041836) (lf 66524279119913) (lf 66524279119913)) (node (lf 8191291231262545068174) (lf 1130491476929937422) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941681) (lf 8117459182130410602508) (lf 1941681) (lf 1941681))) (node (node (lf 14966841503) (lf 810742499852582956) (lf 14966841503) (lf 14966841503)) (node (lf 9298023808194401697964) (lf 9298140896832749518900) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 122610110881991) (lf 1022408385615937568) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 7305793436785970806798) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 1138821) (lf 2056411) (lf 6936696429023057936404) (lf 1138821)) (node (lf 864779649745617040) (lf 1135001673023848492) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 69823216672799) (lf 981890277923356726) (lf 69823216672799) (lf 69823216672799)) (node (lf 66526426882073) (lf 1130524463487221792) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 13624254603) (lf 3277077) (lf 8191183113528157863958) (lf 13624254603)) (node (lf 12550758539) (lf 1026926277083037760) (lf 12550758539) (lf 12550758539)) (node (lf 15369576645) (lf 125357211287616) (lf 15369576645) (lf 15369576645)) (node (lf 1004422578034032798) (lf 1022438074040942648) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 10182836929063844724740) (lf 3293509) (lf 6789149506826970382372) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 1144052852743716988) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947140) (lf 139653412798566) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958115) (lf 6124994649384040972300) (lf 1958115) (lf 1958115))) (node (node (lf 1548437) (lf 3424627) (lf 7305766440476973973564) (lf 1548437)) (node (lf 11585104751533025091634) (lf 112161729380396) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6107619411) (lf 1130525561790906382) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 7674521152677973508110) (lf 2007251) (lf 2007251)))) (node (node (node (lf 106501) (lf 8523735135) (lf 8117360107336654782484) (lf 106501)) (node (lf 88255274414891845003001860) (lf 1116991672560844852) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592305) (lf 14630469686) (lf 4362592305) (lf 4362592305)) (node (lf 52232909905995) (lf 1022435873675477028) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 11611021453) (lf 3293473) (lf 8117459187627968741398) (lf 11611021453)) (node (lf 103915728511141) (lf 963883579015348302) (lf 103915728511141) (lf 103915728511141)) (node (lf 127008023109831) (lf 8412697194487219961932) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076771388835266596) (lf 999902478013808700) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 84023517546408279848181766) (lf 3244369) (lf 8191246171619522560036) (lf 84023517546408279848181766)) (node (lf 103916265447589) (lf 9371783745845017919518) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854109071898132620) (lf 1022405085738827788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 8117288045344570212364) (lf 7315497005) (lf 7315497005))) (node (node (lf 18144022421519) (lf 3359103) (lf 8117540274411494113342) (lf 18144022421519)) (node (lf 68723570860085) (lf 9298276000423524368428) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832836805) (lf 1130517865612050452) (lf 14832836805) (lf 14832836805)) (node (lf 8121131061) (lf 6789140487533087719438) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1630343) (lf 211114555015232) (lf 8191291198819703324692) (lf 1630343)) (node (lf 6912663591) (lf 125353386082358) (lf 6912663591) (lf 6912663591)) (node (lf 106115691389089) (lf 8412580091001303466042) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832853197) (lf 1130512369261789222) (lf 14832853197) (lf 14832853197))) (node (node (lf 2214731791) (lf 3457327) (lf 6936768493214165762080) (lf 2214731791)) (node (lf 3288653839) (lf 1135026961925505114) (lf 3288653839) (lf 3288653839)) (node (lf 1646791) (lf 9371927887421373104206) (lf 1646791) (lf 1646791)) (node (lf 9076870067985174806694) (lf 1022435875822960708) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5972959257) (lf 3473755) (lf 8117423167627042734118) (lf 5972959257)) (node (lf 34638307680295) (lf 136350046027806) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609573945543) (lf 1022431474018287628) (lf 122609573945543) (lf 122609573945543)) (node (lf 1040495) (lf 7969822179145682452492) (lf 1040495) (lf 1040495))) (node (node (lf 12819112095) (lf 86870478733342) (lf 12819112095) (lf 12819112095)) (node (lf 12685107373) (lf 9297996781644673400884) (lf 12685107373) (lf 12685107373)) (node (lf 52232775721031) (lf 1022424877619511318) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 8117396132835138928654) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1253509) (lf 3293449) (lf 7674584207470803320854) (lf 1253509)) (node (lf 12416524455) (lf 12483354682) (lf 12416524455) (lf 12416524455)) (node (lf 13356277955) (lf 126456320278586) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451359) (lf 1022431476434206768) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 11879587985) (lf 3309881) (lf 8117414157129253093408) (lf 11879587985)) (node (lf 11215908654132547092496) (lf 17046757502) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 13758980235) (lf 139652339056726) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 999920070199853148) (lf 893027) (lf 893027))) (node (node (lf 1794207) (lf 3539301) (lf 8191345257408394657840) (lf 1794207)) (node (lf 94300641436780481642561560) (lf 1035922479140749356) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8781650092016033906830) (lf 1130494775464869902) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974965) (lf 5903624714399380570126) (lf 974965) (lf 974965))) (node (node (lf 122608365592719) (lf 837764097616855084) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738356244511) (lf 138550545711156) (lf 35738356244511) (lf 35738356244511)) (node (lf 119311441649815) (lf 1022418281220735008) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528305946681) (lf 7969930266636251168782) (lf 66528305946681) (lf 66528305946681))))) (node (node (node (node (lf 1138823) (lf 8389566525) (lf 8191075026037589147668) (lf 1138823)) (node (lf 11476967587) (lf 98964972421172) (lf 11476967587) (lf 11476967587)) (node (lf 140200686117023) (lf 1135012667535654966) (lf 140200686117023) (lf 140200686117023)) (node (lf 12691900403601495359512) (lf 1022413883442593828) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 1400971) (lf 3211543) (lf 7674692293861860409366) (lf 1400971)) (node (lf 33538393350181) (lf 1116998269630611520) (lf 33538393350181) (lf 33538393350181)) (node (lf 47834058006599) (lf 139650862661696) (lf 47834058006599) (lf 47834058006599)) (node (lf 9371950412022486253726) (lf 882808887701962812) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1220755) (lf 3227975) (lf 6936768495413189017636) (lf 1220755)) (node (lf 1482805) (lf 94568603549726) (lf 1482805) (lf 1482805)) (node (lf 114912724082829) (lf 9150621013826612281444) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 7010438364923710062604) (lf 1859787) (lf 1859787))) (node (node (lf 1810621) (lf 3252619) (lf 8191210156016643063868) (lf 1810621)) (node (lf 105016045559979) (lf 9298086849239174463532) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794259) (lf 1022407285298987028) (lf 1794259) (lf 1794259)) (node (lf 2023635) (lf 6051252710184853962766) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1155205) (lf 140203773386943) (lf 7674674278363839266836) (lf 1155205)) (node (lf 125906229436579) (lf 102263641554998) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362575929) (lf 15435874358) (lf 4362575929) (lf 4362575929)) (node (lf 12765696388745191374922) (lf 1130525563267301412) (lf 12765696388745191374922) (lf 12765696388745191374922))) (node (node (lf 1171471) (lf 3227941) (lf 8191291199919214952470) (lf 1171471)) (node (lf 130304812916909) (lf 1135020364721520718) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466157489772093574) (lf 126457528238156) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307497435301) (lf 1022425979815510078) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 963853893275631750) (lf 3424599) (lf 7010555472807673069606) (lf 963853893275631750)) (node (lf 134702591025317) (lf 112160789856286) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535523139655) (lf 1022408384273760268) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941677) (lf 8191093036038052151308) (lf 1941677) (lf 1941677))) (node (node (lf 52229017165839) (lf 3473791) (lf 8117459212916736180292) (lf 52229017165839)) (node (lf 68723839311917) (lf 927840484519755828) (lf 68723839311917) (lf 68723839311917)) (node (lf 14564237461) (lf 1130491477466808342) (lf 14564237461) (lf 14564237461)) (node (lf 16980582645) (lf 7305649321597894688782) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 335889) (lf 3260675) (lf 6936696430122569564182) (lf 335889)) (node (lf 1035920284480454790) (lf 136348502523958) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115557105825) (lf 112162668904506) (lf 106115557105825) (lf 106115557105825)) (node (lf 14832853197) (lf 1022438072832983078) (lf 14832853197) (lf 14832853197))) (node (node (lf 3288473613) (lf 3309873) (lf 8191147090228696973344) (lf 3288473613)) (node (lf 2886000655) (lf 15435874309) (lf 2886000655) (lf 2886000655)) (node (lf 14564335817) (lf 138552290541646) (lf 14564335817) (lf 14564335817)) (node (lf 2040039) (lf 1022431477910601798) (lf 2040039) (lf 2040039))) (node (node (lf 12416393367) (lf 3244381) (lf 8117396151526836600880) (lf 12416393367)) (node (lf 93696104730989123407757334) (lf 6862999537914772619308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122609573945487) (lf 1022438071088152588) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958095) (lf 7969840193544191967244) (lf 1958095) (lf 1958095))) (node (node (lf 122606352326807) (lf 963857190736281630) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953559221) (lf 105565196386356) (lf 12953559221) (lf 12953559221)) (node (lf 65426915254295) (lf 1130517865746268182) (lf 65426915254295) (lf 65426915254295)) (node (lf 8523800631) (lf 8117414147233648443406) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1384593) (lf 3244301) (lf 7010510428015306260502) (lf 1384593)) (node (lf 1384613) (lf 1116994971095728186) (lf 1384613) (lf 1384613)) (node (lf 14161633475) (lf 9150611983537613340730) (lf 14161633475) (lf 14161633475)) (node (lf 69825364353055) (lf 1130524464560963632) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 1204243) (lf 3440955) (lf 7674701306558673305632) (lf 1204243)) (node (lf 12953460909) (lf 1135032459349426276) (lf 12953460909) (lf 12953460909)) (node (lf 14698504387) (lf 126458467762266) (lf 14698504387) (lf 14698504387)) (node (lf 909411) (lf 6493893502061884063756) (lf 909411) (lf 909411))) (node (node (lf 1794187) (lf 3457383) (lf 7969840217733447778360) (lf 1794187)) (node (lf 136901614280873) (lf 7527109346167288709164) (lf 136901614280873) (lf 136901614280873)) (node (lf 12396576851988690042896) (lf 846754801915494414) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007735) (lf 7010429358823966933006) (lf 1007735) (lf 1007735))) (node (node (lf 35736342749201) (lf 918828890909671468) (lf 35736342749201) (lf 35736342749201)) (node (lf 69823350956087) (lf 9298194940028278063156) (lf 69823350956087) (lf 69823350956087)) (node (lf 135804653068487) (lf 1130506871300915232) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130745) (lf 5903633724897170210836) (lf 16712130745) (lf 16712130745)))))) (node (node (node (node (node (lf 155655) (lf 2056315) (lf 7010438369321756573716) (lf 155655)) (node (lf 10625612834976808763408) (lf 963864887317676076) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 34638576148511) (lf 918836583665713206) (lf 34638576148511) (lf 34638576148511)) (node (lf 8191327264458147414166) (lf 1022425977802244128) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 7379454317793767374980) (lf 3211535) (lf 7674638250666331865110) (lf 7379454317793767374980)) (node (lf 368683) (lf 1144016568994218042) (lf 368683) (lf 368683)) (node (lf 11953940559313576148996) (lf 112163071557696) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140202699612367) (lf 1130506872911527992) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 14161191059) (lf 3309885) (lf 8117450185926272122912) (lf 14161191059)) (node (lf 1466419) (lf 1135033558861054054) (lf 1466419) (lf 1466419)) (node (lf 42336231399437) (lf 9372081016405773746266) (lf 42336231399437) (lf 42336231399437)) (node (lf 614443) (lf 8190993956846249820172) (lf 614443) (lf 614443))) (node (node (lf 14698373267) (lf 3457387) (lf 7674728341350577111096) (lf 14698373267)) (node (lf 1116998273120764072) (lf 9371783753541599313964) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 114912858316945) (lf 1022424877082640398) (lf 114912858316945) (lf 114912858316945)) (node (lf 811091) (lf 6051207674188580175886) (lf 811091) (lf 811091)))) (node (node (node (lf 1335435) (lf 114852565098911132447113276) (lf 8117306064141126238228) (lf 1335435)) (node (lf 8338730055520019054755) (lf 927840488345157684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1144019871287689374) (lf 1117004865827602486) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 14564384921) (lf 1130507971080994852) (lf 14564384921) (lf 14564384921))) (node (node (lf 9887797105876965343236) (lf 3408159) (lf 7969849206241004863510) (lf 9887797105876965343236)) (node (lf 90673421238059478307651596) (lf 13691297868) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821732469624815622) (lf 9371981922920320254016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876195) (lf 936852083230507068) (lf 1876195) (lf 1876195))) (node (node (lf 1482901) (lf 3490125) (lf 8117396144929766834212) (lf 1482901)) (node (lf 33538661720085) (lf 9297969747952281223198) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510062301325) (lf 9372081023002843512934) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224444023323630321834) (lf 6051252709085342334988) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14832377997) (lf 3375485) (lf 8191291220809935880252) (lf 14832377997)) (node (lf 12819325099) (lf 126455380754476) (lf 12819325099) (lf 12819325099)) (node (lf 14430134419) (lf 1022420479438716948) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 7010483402019495477262) (lf 1859795) (lf 1859795)))) (node (node (node (lf 122887) (lf 9408965512754617893054) (lf 8117414150532183326740) (lf 122887)) (node (lf 8412526037914533249156) (lf 113258757996598) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362543153) (lf 1135033558256894006) (lf 4362543153) (lf 4362543153)) (node (lf 14967070931) (lf 846767996055027750) (lf 14967070931) (lf 14967070931))) (node (node (lf 711647915559436422) (lf 3309863) (lf 6789140497428692369440) (lf 711647915559436422)) (node (lf 8707709976289488486564) (lf 1035945571099918422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973286983) (lf 9298194953222417596492) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563297027211302) (lf 1130524465500487742) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214797335) (lf 3227993) (lf 7010609516003201613862) (lf 2214797335)) (node (lf 9002839869819446395028) (lf 8043744273325080887326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232104501263) (lf 846753702403866636) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484269) (lf 7674638245168773726220) (lf 16980484269) (lf 16980484269))) (node (node (lf 52231030431759) (lf 3309953) (lf 8191345275000580702288) (lf 52231030431759)) (node (lf 106115557187765) (lf 7084387492795500675124) (lf 106115557187765) (lf 106115557187765)) (node (lf 990910679371776148) (lf 828744801452490774) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980549813) (lf 6936768483318561112078) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 7969714098252183502870) (lf 79791760605869320014184452)) (node (lf 3288670247) (lf 864793391962521658) (lf 3288670247) (lf 3288670247)) (node (lf 869299194305052832) (lf 9150512904345811009594) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16980353229) (lf 846773493613166640) (lf 16980353229) (lf 16980353229))) (node (node (lf 9731956877) (lf 3408183) (lf 7674674284960909033504) (lf 9731956877)) (node (lf 11142328850567661928462) (lf 16912449541) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 6107537483) (lf 8412697199984778100822) (lf 6107537483) (lf 6107537483)) (node (lf 1876169) (lf 1130525565549002822) (lf 1876169) (lf 1876169))) (node (node (lf 12416458905) (lf 3318163) (lf 8117414165925346115632) (lf 12416458905)) (node (lf 35737953558553) (lf 98967589650476) (lf 35737953558553) (lf 35737953558553)) (node (lf 131405532684431) (lf 1022399588314824718) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958065) (lf 7674728317161321299980) (lf 1958065) (lf 1958065))) (node (node (lf 14966579351) (lf 1134993976442454046) (lf 14966579351) (lf 14966579351)) (node (lf 12685058221) (lf 9298086853637220974644) (lf 12685058221) (lf 12685058221)) (node (lf 103367511432038389123694614) (lf 1130525562327777302) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130791) (lf 7969849201842958352398) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 286739) (lf 1007675) (lf 8191029990041315360788) (lf 286739)) (node (lf 106113677910169) (lf 1035922481221517356) (lf 106113677910169) (lf 106113677910169)) (node (lf 69823216705567) (lf 12482723894) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076798001593970114710) (lf 1022435873407041568) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 9597722763) (lf 3178773) (lf 7674674279463350894614) (lf 9597722763)) (node (lf 12550774955) (lf 963875882433953856) (lf 12550774955) (lf 12550774955)) (node (lf 125907840311491) (lf 117660629778496) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699579551) (lf 1130512370469748792) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1466515) (lf 3195205) (lf 8191291205416773091360) (lf 1466515)) (node (lf 3691405331) (lf 1135043454465704056) (lf 3691405331) (lf 3691405331)) (node (lf 51132727140365) (lf 139653278580836) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056429) (lf 7231790286609372577804) (lf 2056429) (lf 2056429))) (node (node (lf 1548449) (lf 3482023) (lf 8191291218610912624696) (lf 1548449)) (node (lf 9150449853405299277976) (lf 8412580083304722071596) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14027432081) (lf 1130522263255973902) (lf 14027432081) (lf 14027432081)) (node (lf 2023669) (lf 6936651389728249266190) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1597603) (lf 1139548160517701820) (lf 8117315071340380995604) (lf 1597603)) (node (lf 55528894341157) (lf 1026919680147488820) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592317) (lf 981902372551442486) (lf 4362592317) (lf 4362592317)) (node (lf 16711884953) (lf 1130512369127571492) (lf 16711884953) (lf 16711884953))) (node (node (lf 11610988683) (lf 3211553) (lf 7674728322658879438870) (lf 11610988683)) (node (lf 97318390292621) (lf 1135019265344110668) (lf 97318390292621) (lf 97318390292621)) (node (lf 118211393167559) (lf 8486430127586663841868) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876069) (lf 1022435875286089788) (lf 1876069) (lf 1876069))) (node (node (lf 84022336846697872777953286) (lf 3490127) (lf 8191201135623248773156) (lf 84022336846697872777953286)) (node (lf 101716973740197) (lf 102265185058846) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898132676) (lf 1130481581190922252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 7010483400919983849484) (lf 7315693613) (lf 7315693613))) (node (node (lf 14832607373) (lf 3473789) (lf 8191237178713918963774) (lf 14832607373)) (node (lf 35738222026797) (lf 9150620983040286703660) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832787653) (lf 1022425976996937748) (lf 14832787653) (lf 14832787653)) (node (lf 2007157) (lf 8191075022739054264334) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1171591) (lf 8389599297) (lf 8117423157731438084116) (lf 1171591)) (node (lf 3691323431) (lf 1089590) (lf 3691323431) (lf 3691323431)) (node (lf 106115691421873) (lf 7600923351756606799930) (lf 106115691421873) (lf 106115691421873)) (node (lf 68725718605901) (lf 1130507971215212582) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 927828394254614662) (lf 3522861) (lf 6789149504627947126816) (lf 927828394254614662)) (node (lf 8707709976289488437388) (lf 14630838362) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512069) (lf 9371909873022863589454) (lf 13490512069) (lf 13490512069)) (node (lf 16577781927) (lf 1130512371275055172) (lf 16577781927) (lf 16577781927))) (node (node (lf 3825410069) (lf 3359067) (lf 8191201136722760400934) (lf 3825410069)) (node (lf 34638441930791) (lf 9371927861033094037534) (lf 34638441930791) (lf 34638441930791)) (node (lf 100949364644899552838074382) (lf 1130511268005314572) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 7010591487311040937996) (lf 7449927759) (lf 7449927759))) (node (node (lf 10551960982613777367054) (lf 810734803271188510) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 103916399665325) (lf 102266661453876) (lf 103916399665325) (lf 103916399665325)) (node (lf 1098999269854576788) (lf 1022420479572934678) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2023543) (lf 7010591488410552565774) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1384583) (lf 3211529) (lf 6789140491931134230550) (lf 1384583)) (node (lf 3825606697) (lf 963872583899070522) (lf 3825606697) (lf 3825606697)) (node (lf 4765294659) (lf 9150566947541339553850) (lf 4765294659) (lf 4765294659)) (node (lf 52232909938719) (lf 1130507971886301232) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 10805715085) (lf 3211577) (lf 7010609512704666730528) (lf 10805715085)) (node (lf 4362477613) (lf 17046683653) (lf 4362477613) (lf 4362477613)) (node (lf 13893214411) (lf 126458199326806) (lf 13893214411) (lf 13893214411)) (node (lf 2040009) (lf 1130525566220091472) (lf 2040009) (lf 2040009))) (node (node (lf 1302675) (lf 3424613) (lf 7674728336952530599984) (lf 1302675)) (node (lf 94298575369917379513745432) (lf 837764092583657516) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8781587041621250719886) (lf 1022407284896333838) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906513073) (lf 8191291194421656813580) (lf 15906513073) (lf 15906513073))) (node (node (lf 105014031999119) (lf 810742494416699399) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 125356405981236) (lf 1564735) (lf 1564735)) (node (lf 135804653084887) (lf 1130494776672829472) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781975) (lf 7969876223440722624526) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1204357) (lf 2056379) (lf 7010483405318030360596) (lf 1204357)) (node (lf 1335331) (lf 1135001673158066220) (lf 1335331) (lf 1335331)) (node (lf 8523341855) (lf 12885426230) (lf 8523341855) (lf 8523341855)) (node (lf 1549304248486510664) (lf 1022439171941974048) (lf 1549304248486510664) (lf 1549304248486510664))) (node (node (lf 1171595) (lf 3293461) (lf 7010609507207108591638) (lf 1171595)) (node (lf 837764100167843978) (lf 1026926277217255488) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15369609413) (lf 126456722931776) (lf 15369609413) (lf 15369609413)) (node (lf 1144036915530088606) (lf 999900278990553144) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 1243006692703223812) (lf 3342661) (lf 6936723459416915230756) (lf 1243006692703223812)) (node (lf 12550824099) (lf 1144052852877934716) (lf 12550824099) (lf 12550824099)) (node (lf 100344827885064449117683724) (lf 138555109113976) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056431) (lf 6493929530858903093260) (lf 2056431) (lf 2056431))) (node (node (lf 1810581) (lf 3473779) (lf 7674701321951836094524) (lf 1810581)) (node (lf 11585104751533025091626) (lf 9150503889449974857772) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 6107586627) (lf 1022399588717477908) (lf 6107586627) (lf 6107586627)) (node (lf 2007219) (lf 7969669057857863204878) (lf 2007219) (lf 2007219)))) (node (node (node (lf 172037) (lf 8523604031) (lf 8191147083631627206676) (lf 172037)) (node (lf 88255274414894044227608580) (lf 1135006071204577332) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362592289) (lf 1026940568519524406) (lf 4362592289) (lf 4362592289)) (node (lf 104576584825608357357961290) (lf 1130522264732368932) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 13758505101) (lf 3326241) (lf 8191246163922941165590) (lf 13758505101)) (node (lf 97318390243469) (lf 981897977524863054) (lf 97318390243469) (lf 97318390243469)) (node (lf 7896134315035445444742) (lf 8486484170782192386124) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676933) (lf 1022439173821022268) (lf 15906676933) (lf 15906676933))) (node (node (lf 118208171548823) (lf 3260753) (lf 8191291207615796346916) (lf 118208171548823)) (node (lf 103916265447573) (lf 8043645194133278556190) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854107422429315212) (lf 1130491476795719692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941733) (lf 8191075021639542636556) (lf 1941733) (lf 1941733))) (node (node (lf 34636831121431) (lf 3383707) (lf 8191327250706466537534) (lf 34636831121431)) (node (lf 68723570860077) (lf 9372080991117006307372) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443482329) (lf 1130522263658627092) (lf 16443482329) (lf 16443482329)) (node (lf 8389566565) (lf 6936714440123032567822) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 204807) (lf 3162371) (lf 8191345242015231868948) (lf 204807)) (node (lf 88859811120682653817520134) (lf 126452763508790) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691323553) (lf 8486367067296275890234) (lf 106115691323553) (lf 106115691323553)) (node (lf 16980353243) (lf 1022431475763118118) (lf 16980353243) (lf 16980353243))) (node (node (lf 3288473615) (lf 3522863) (lf 7010555469509138186272) (lf 3288473615)) (node (lf 4228259855) (lf 1144034161180262490) (lf 4228259855) (lf 4228259855)) (node (lf 14027399365) (lf 125358150811726) (lf 14027399365) (lf 14027399365)) (node (lf 1892581) (lf 1130522266879852612) (lf 1892581) (lf 1892581))) (node (node (lf 5973155865) (lf 3490139) (lf 8191210143922015158310) (lf 5973155865)) (node (lf 34638307581975) (lf 138549069316126) (lf 34638307581975) (lf 34638307581975)) (node (lf 131405666967751) (lf 1130517865075179532) (lf 131405666967751) (lf 131405666967751)) (node (lf 909391) (lf 8117396131735627300876) (lf 909391) (lf 909391))) (node (node (lf 14966595743) (lf 837756401035460638) (lf 14966595743) (lf 14966595743)) (node (lf 139100906021037) (lf 9371783757939645825076) (lf 139100906021037) (lf 139100906021037)) (node (lf 65427317923927) (lf 1022425977131155478) (lf 65427317923927) (lf 65427317923927)) (node (lf 8121147447) (lf 8191183109130111352846) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1384581) (lf 3326217) (lf 8191093041535610290198) (lf 1384581)) (node (lf 1384615) (lf 1026922978548154426) (lf 1384615) (lf 1384615)) (node (lf 13624713411) (lf 136351925076026) (lf 13624713411) (lf 13624713411)) (node (lf 69825364418639) (lf 1022435874480783408) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 14027071633) (lf 3326265) (lf 8191201133424225517600) (lf 14027071633)) (node (lf 106114751766697) (lf 1035953267547095140) (lf 106114751766697) (lf 106114751766697)) (node (lf 13893198019) (lf 9298194958719975735382) (lf 13893198019) (lf 13893198019)) (node (lf 1007725) (lf 5903597691702104670220) (lf 1007725) (lf 1007725))) (node (node (lf 1532051) (lf 3359079) (lf 7010609525898806263864) (lf 1532051)) (node (lf 106115288703145) (lf 1135001672419295276) (lf 106115288703145) (lf 106115288703145)) (node (lf 1712209) (lf 1022413881966198798) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 6051198666989325418510) (lf 958563) (lf 958563))) (node (node (lf 8191210140627843072142) (lf 837764097751072812) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823350956091) (lf 139650057355316) (lf 69823350956091) (lf 69823350956091)) (node (lf 135804250415255) (lf 1130504672277626912) (lf 135804250415255) (lf 135804250415255)) (node (lf 8120901689) (lf 8191291195521168441358) (lf 8120901689) (lf 8120901689))))) (node (node (node (node (lf 1204359) (lf 8389501021) (lf 6493992585651732906004) (lf 1204359)) (node (lf 12013838499) (lf 837768495663366196) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866527) (lf 1144019866924613686) (lf 140200551866527) (lf 140200551866527)) (node (lf 12691900403601495359512) (lf 1022418281489170468) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 1663115) (lf 3227927) (lf 7969840199041750106134) (lf 1663115)) (node (lf 26941055082509) (lf 1135012668140126272) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630151028807) (lf 8486529200181396406336) (lf 56630151028807) (lf 56630151028807)) (node (lf 827491) (lf 1022424880169648188) (lf 827491) (lf 827491))) (node (node (lf 12147925139) (lf 3260743) (lf 7010555471708161441828) (lf 12147925139)) (node (lf 33538661834789) (lf 9297933719155262193694) (lf 33538661834789) (lf 33538661834789)) (node (lf 112713566560397) (lf 9298194966416557129828) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859755) (lf 7231799293808627335180) (lf 1859755) (lf 1859755))) (node (node (lf 10805747853) (lf 3424633) (lf 7969876248729490063420) (lf 10805747853)) (node (lf 12819341499) (lf 117659287601196) (lf 12819341499) (lf 12819341499)) (node (lf 1728707) (lf 1022408384810631188) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 6125039686479826386958) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1220741) (lf 1148555360443678942) (lf 7969822183543728963604) (lf 1220741)) (node (lf 99517413531813) (lf 105562042269750) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221944865) (lf 16643981366) (lf 35738221944865) (lf 35738221944865)) (node (lf 12765696389844703002698) (lf 1022413883576811558) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 2080514063) (lf 3260709) (lf 8191327228716233981974) (lf 2080514063)) (node (lf 130304007577741) (lf 1135020364855738446) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466157489704943750) (lf 136353133035596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 1130512370872401982) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 963857191877664902) (lf 3473751) (lf 8191147093527231856678) (lf 963857191877664902)) (node (lf 103915996881045) (lf 7896134291938117009438) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232238784583) (lf 1022413881831981068) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484325) (lf 6936723446222775697420) (lf 16980484325) (lf 16980484325))) (node (node (lf 52231030448159) (lf 3506559) (lf 8191291225207982391364) (lf 52231030448159)) (node (lf 68723570810925) (lf 981883680853508148) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443482309) (lf 1022407285433204758) (lf 16443482309) (lf 16443482309)) (node (lf 2040053) (lf 8191093037137563779086) (lf 2040053) (lf 2040053)))) (node (node (node (lf 598033) (lf 3293443) (lf 7010483406417541988374) (lf 598033)) (node (lf 126455112851590) (lf 138547391594550) (lf 126455112851590) (lf 126455112851590)) (node (lf 106115288670369) (lf 8412634134196832010298) (lf 106115288670369) (lf 106115288670369)) (node (lf 16980353243) (lf 1022439172344627238) (lf 16980353243) (lf 16980353243))) (node (node (lf 5435957261) (lf 3375413) (lf 6936804522011184791584) (lf 5435957261)) (node (lf 4228177935) (lf 15436128358) (lf 4228177935) (lf 4228177935)) (node (lf 1712329) (lf 139651802185806) (lf 1712329) (lf 1712329)) (node (lf 1892553) (lf 1130517868967493702) (lf 1892553) (lf 1892553))) (node (node (lf 14563877015) (lf 3277149) (lf 8191183127821809025072) (lf 14563877015)) (node (lf 93696104730988573316399126) (lf 7084360466799689891884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609439695047) (lf 1022439170599796748) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718439) (lf 8191201122429109239820) (lf 17114718439) (lf 17114718439))) (node (node (lf 122606352326799) (lf 981871589245796382) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472885) (lf 8412580087702768582708) (lf 139101174472885) (lf 139101174472885)) (node (lf 52232641470487) (lf 1022435872735952918) (lf 52232641470487) (lf 52232641470487)) (node (lf 7986798679) (lf 8191201123528620867598) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1646737) (lf 3260685) (lf 8117315072439892623382) (lf 1646737)) (node (lf 12416589993) (lf 1116994971229945914) (lf 12416589993) (lf 12416589993)) (node (lf 8338874188302428700867) (lf 9371972912422530613306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913288357382309134366) (lf 1022439173015715888) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 1543675923) (lf 3473723) (lf 7969849211738563002400) (lf 1543675923)) (node (lf 11879686289) (lf 1135032459483644004) (lf 11879686289) (lf 11879686289)) (node (lf 14698504331) (lf 136354072559706) (lf 14698504331) (lf 14698504331)) (node (lf 909387) (lf 6936615359831718608908) (lf 909387) (lf 909387))) (node (node (lf 1794235) (lf 3539303) (lf 8117414170323392626744) (lf 1794235)) (node (lf 136901614280857) (lf 102266124582956) (lf 136901614280857) (lf 136901614280857)) (node (lf 1513254010252525584) (lf 1022420479036063758) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 974947) (lf 7674512145478718750734) (lf 974947) (lf 974947))) (node (node (lf 10625612834976808763408) (lf 918828887084204039) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 4362592287) (lf 9371981916323250487348) (lf 4362592287) (lf 4362592287)) (node (lf 122609976533143) (lf 1022421579755667488) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114393) (lf 6051207677487115059220) (lf 16712114393) (lf 16712114393)))))) (node (node (node (node (node (lf 155659) (lf 1024123) (lf 7305586274501646270484) (lf 155659)) (node (lf 1297071879269580816) (lf 11543814188) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 69823216705591) (lf 927843783054671926) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076798002144061571222) (lf 1130512368859136032) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1138699) (lf 3244303) (lf 8191147084731138834454) (lf 1138699)) (node (lf 3959791659) (lf 918839886025949248) (lf 3959791659) (lf 3959791659)) (node (lf 11953940561512599404548) (lf 8412634137495366893632) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140202699612319) (lf 1130507972423172152) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1237139) (lf 3350935) (lf 8117459193125526880288) (lf 1237139)) (node (lf 3691421747) (lf 1135033558995271782) (lf 3691421747) (lf 3691421747)) (node (lf 51132458688525) (lf 126459138850916) (lf 51132458688525) (lf 51132458688525)) (node (lf 109412288176133264657432618) (lf 6051198665889813790732) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 981886983952547978) (lf 3506539) (lf 8117450199120411656248) (lf 981886983952547978)) (node (lf 1116998273120764056) (lf 7527136367765052981292) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 14027448521) (lf 1130511268139532302) (lf 14027448521) (lf 14027448521)) (node (lf 811059) (lf 6124994650483552600078) (lf 811059) (lf 811059)))) (node (node (node (lf 1597579) (lf 1139548161054703836) (lf 8191093040436098662420) (lf 1597579)) (node (lf 1351717) (lf 12080685108) (lf 1351717) (lf 1351717)) (node (lf 139650863194270) (lf 1135019264605519926) (lf 139650863194270) (lf 139650863194270)) (node (lf 136903762043081) (lf 1022424878559035428) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 81000834017446539126980612) (lf 3490079) (lf 8117423158830949711894) (lf 81000834017446539126980612)) (node (lf 90673421238057828838834188) (lf 13691314252) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 98531217821735768159698950) (lf 9298276011418640646208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892579) (lf 1022431477239513148) (lf 1892579) (lf 1892579))) (node (node (lf 1237015) (lf 3408207) (lf 7010609514903689986084) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 9371756724247253647390) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306155323533) (lf 9372081032898448162936) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 6493974566855176880140) (lf 1941613) (lf 1941613))) (node (node (lf 14832607393) (lf 3391869) (lf 8117540273311982485564) (lf 14832607393)) (node (lf 9224227824150620029098) (lf 136350985551916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14698569923) (lf 1130506870495608852) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 7674566188674247294990) (lf 1859763) (lf 1859763)))) (node (node (node (lf 188423) (lf 8523849849) (lf 8191201126827155750932) (lf 188423)) (node (lf 8412526040113556504708) (lf 117656670355510) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362543137) (lf 1135043453861691446) (lf 4362543137) (lf 4362543137)) (node (lf 14967070923) (lf 1022420480646676518) (lf 14967070923) (lf 14967070923))) (node (node (lf 7600770206283894702214) (lf 3375405) (lf 6936714450018637217824) (lf 7600770206283894702214)) (node (lf 8707655931444491223180) (lf 1135024762902249558) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416069) (lf 8043744299713359953998) (lf 5436416069) (lf 5436416069)) (node (lf 16040911047) (lf 1022439173955239998) (lf 16040911047) (lf 16040911047))) (node (node (lf 3825410071) (lf 3277145) (lf 7674692302657953431590) (lf 3825410071)) (node (lf 9002857884217955877012) (lf 117658348077086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 100949364644900102929465414) (lf 1022420478901846028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906480301) (lf 8117360102938608271372) (lf 15906480301) (lf 15906480301))) (node (node (lf 10551960982613844549654) (lf 8925921287) (lf 8191345279398627213400) (lf 10551960982613844549654)) (node (lf 106115557187757) (lf 7527109350565335220276) (lf 106115557187757) (lf 106115557187757)) (node (lf 1098999269854691476) (lf 1022418280549646358) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007269) (lf 7674638246268285353998) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1106053) (lf 3547567) (lf 8117288050842128351254) (lf 1106053)) (node (lf 3825541159) (lf 864793392096739386) (lf 3825541159) (lf 3825541159)) (node (lf 869299194036617376) (lf 117660227125306) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1826911) (lf 1022420481317765168) (lf 1826911) (lf 1826911))) (node (node (lf 10805715087) (lf 3424567) (lf 7969822190140798730272) (lf 10805715087)) (node (lf 11142328850567259275278) (lf 16912523388) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 5167996939) (lf 9298140915524447191126) (lf 5167996939) (lf 5167996939)) (node (lf 1876137) (lf 1022435876628267088) (lf 1876137) (lf 1876137))) (node (node (lf 14563942553) (lf 3514795) (lf 8191201142220318539824) (lf 14563942553)) (node (lf 66524816023607) (lf 8412526040109193527340) (lf 66524816023607) (lf 66524816023607)) (node (lf 131406606491791) (lf 1130485979371716622) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040730801) (lf 8117450174931155845132) (lf 16040730801) (lf 16040730801))) (node (node (lf 12819095695) (lf 1134993976576671774) (lf 12819095695) (lf 12819095695)) (node (lf 16980091061) (lf 117659824472116) (lf 16980091061) (lf 16980091061)) (node (lf 122610110882003) (lf 1022407286104293408) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712130775) (lf 8117423154432903200782) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 548883) (lf 2072827) (lf 6051252713483388846100) (lf 548883)) (node (lf 12953329817) (lf 1035922481355735084) (lf 12953329817) (lf 12953329817)) (node (lf 4228309023) (lf 1026922976333217846) (lf 4228309023) (lf 4228309023)) (node (lf 1777753) (lf 1130522264463933472) (lf 1777753) (lf 1777753))) (node (node (lf 1155211) (lf 3195157) (lf 7969822184643240591382) (lf 1155211)) (node (lf 11611234443) (lf 12885991488) (lf 11611234443) (lf 11611234443)) (node (lf 15369543875) (lf 119859653066816) (lf 15369543875) (lf 15369543875)) (node (lf 140202699514015) (lf 1022431476971077688) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1728659) (lf 3227973) (lf 8191327234213792120864) (lf 1728659)) (node (lf 12550840499) (lf 1144050653720461432) (lf 12550840499) (lf 12550840499)) (node (lf 51132458639373) (lf 136354877866086) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941707) (lf 5903633720499123699724) (lf 1941707) (lf 1941707))) (node (node (lf 1810593) (lf 3359091) (lf 8191327247407931654200) (lf 1810593)) (node (lf 1531963) (lf 9298023798844391161900) (lf 1531963) (lf 1531963)) (node (lf 941365585509941392) (lf 1022438071222370318) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056437) (lf 7010438366023221690382) (lf 2056437) (lf 2056437)))) (node (node (node (lf 7158066364012550996100) (lf 9335178535360133824700) (lf 6789194534027151147028) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 1035926879268028468) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592313) (lf 14362001462) (lf 4362592313) (lf 4362592313)) (node (lf 1117012018962432152) (lf 1022431475628900388) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 13758472331) (lf 3244321) (lf 7969876227838769135638) (lf 13758472331)) (node (lf 95119232770189) (lf 1144026464464650316) (lf 95119232770189) (lf 95119232770189)) (node (lf 118211393151171) (lf 117661435084876) (lf 118211393151171) (lf 118211393151171)) (node (lf 13134604257418382426180) (lf 1130522266342981692) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 84023517438318590189256710) (lf 3178833) (lf 8117423166527531106340) (lf 84023517438318590189256710)) (node (lf 103915996995749) (lf 9150422816960100646942) (lf 103915996995749) (lf 103915996995749)) (node (lf 8117504253868195217548) (lf 1022398488668962828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501005) (lf 7231844329804901122060) (lf 8389501005) (lf 8389501005))) (node (node (lf 990895282853150860) (lf 3506557) (lf 8191246185913173721150) (lf 990895282853150860)) (node (lf 68723839311931) (lf 9298194935630231552044) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832787605) (lf 1130512368053829652) (lf 14832787605) (lf 14832787605)) (node (lf 8389599349) (lf 6125057700878335901710) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1237127) (lf 211114689265728) (lf 8191210134026410508308) (lf 1237127)) (node (lf 6912548903) (lf 1105974) (lf 6912548903) (lf 6912548903)) (node (lf 106115691421857) (lf 8043645209526441345082) (lf 106115691421857) (lf 106115691421857)) (node (lf 191321265094732) (lf 1022424878693253158) (lf 191321265094732) (lf 191321265094732))) (node (node (lf 1187857) (lf 3408175) (lf 7010510433512864399392) (lf 1187857)) (node (lf 3288686607) (lf 1026940570734198874) (lf 3288686607) (lf 3288686607)) (node (lf 14027399367) (lf 119860592590926) (lf 14027399367) (lf 14027399367)) (node (lf 15503777959) (lf 1022431477776384068) (lf 15503777959) (lf 15503777959))) (node (node (lf 5972893717) (lf 3391835) (lf 7305766428382346068006) (lf 5972893717)) (node (lf 34638441930775) (lf 125354929586206) (lf 34638441930775) (lf 34638441930775)) (node (lf 114912858300615) (lf 1022425976460066828) (lf 114912858300615) (lf 114912858300615)) (node (lf 909415) (lf 7231952416195958210572) (lf 909415) (lf 909415))) (node (node (lf 10805829783) (lf 810734803405406238) (lf 10805829783) (lf 10805829783)) (node (lf 12685107381) (lf 8412553066105004310580) (lf 12685107381) (lf 12685107381)) (node (lf 1761367) (lf 1130506870629826582) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 7674674275065304383502) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1646727) (lf 3227913) (lf 6936714444521079078934) (lf 1646727)) (node (lf 11342766245) (lf 981886982274367546) (lf 11342766245) (lf 11342766245)) (node (lf 5570601027) (lf 9298140900131284402234) (lf 5570601027) (lf 5570601027)) (node (lf 69825364451407) (lf 1022424879364341808) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 11879456909) (lf 3227961) (lf 7231970441589584003104) (lf 11879456909)) (node (lf 4362477609) (lf 17046741118) (lf 4362477609) (lf 4362477609)) (node (lf 13758980291) (lf 136353804124246) (lf 13758980291) (lf 13758980291)) (node (lf 2039977) (lf 1130524467245318232) (lf 2039977) (lf 2039977))) (node (node (lf 1302667) (lf 3457381) (lf 8117450194722365145136) (lf 1302667)) (node (lf 94300641405253634983526424) (lf 864785690750533676) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8781650092566125297806) (lf 1130493675953225742) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1712305) (lf 8191345237617185357836) (lf 1712305) (lf 1712305))) (node (node (lf 122606218043535) (lf 810742499986800684) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738356244535) (lf 126455917625396) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610110881943) (lf 1022413883174158368) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144050661371723990) (lf 8117459183229922230286) (lf 1144050661371723990) (lf 1144050661371723990))))) (node (node (node (node (lf 1335429) (lf 2072701) (lf 7674566191972782178324) (lf 1335429)) (node (lf 2617548835) (lf 1144008872278605868) (lf 2617548835) (lf 2617548835)) (node (lf 106115691405471) (lf 1026926274868150326) (lf 106115691405471) (lf 106115691405471)) (node (lf 1549287205854838808) (lf 1130525562998865952) (lf 1549287205854838808) (lf 1549287205854838808))) (node (node (lf 11476787339) (lf 3326229) (lf 7231970436092025864214) (lf 11476787339)) (node (lf 1417261) (lf 1035933476337795136) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 136352327729216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1144036915530023070) (lf 855787289937690684) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 10182836929063844724740) (lf 3162439) (lf 7010510435711887654948) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 6641602572536254922782) (lf 12550824083) (lf 12550824083)) (node (lf 114912724082885) (lf 139654620758136) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958091) (lf 6789077436038792790028) (lf 1958091) (lf 1958091))) (node (node (lf 1548429) (lf 3506547) (lf 7969849227131725791292) (lf 1548429)) (node (lf 11585104750433446281258) (lf 113261241024556) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6107586579) (lf 1022405086275698708) (lf 6107586579) (lf 6107586579)) (node (lf 2056439) (lf 8117243010447808053262) (lf 2056439) (lf 2056439)))) (node (node (node (lf 303109) (lf 115457101795695841518534718) (lf 6936804515414115024916) (lf 303109)) (node (lf 99517413499043) (lf 1144013270325116980) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738222010417) (lf 1135026961187029046) (lf 35738222010417) (lf 35738222010417)) (node (lf 12765696389844770185298) (lf 1022438072698765348) (lf 12765696389844770185298) (lf 12765696389844770185298))) (node (node (lf 13758734477) (lf 3178789) (lf 7969930271034297679894) (lf 13758734477)) (node (lf 130304007577765) (lf 13825531982) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486430125394151096454) (lf 9298140910026889052236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 1022424880303865918) (lf 16443547813) (lf 16443547813))) (node (node (lf 711652314142883974) (lf 3342673) (lf 8191327236412815376420) (lf 711652314142883974)) (node (lf 134702859493557) (lf 105563719991326) (lf 134702859493557) (lf 134702859493557)) (node (lf 8707854109071898083468) (lf 1022407284762116108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2072813) (lf 6125057699778824273932) (lf 2072813) (lf 2072813))) (node (node (lf 52229017165847) (lf 3408255) (lf 8191345265104976052286) (lf 52229017165847)) (node (lf 35738221977645) (lf 837768490630168628) (lf 35738221977645) (lf 35738221977645)) (node (lf 14832836757) (lf 1022439171136667668) (lf 14832836757) (lf 14832836757)) (node (lf 8389566517) (lf 7010501416418004992014) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 598023) (lf 3195139) (lf 6493974572352735019030) (lf 598023)) (node (lf 92370185240710) (lf 126452897726518) (lf 92370185240710) (lf 92370185240710)) (node (lf 106115557171377) (lf 9298023806540972556346) (lf 106115557171377) (lf 106115557171377)) (node (lf 1810651) (lf 1130517866820010022) (lf 1810651) (lf 1810651))) (node (node (lf 5435957263) (lf 3211569) (lf 7674638256163890004000) (lf 5435957263)) (node (lf 7449485327) (lf 15301910628) (lf 7449485327) (lf 7449485327)) (node (lf 14564270277) (lf 126457662455886) (lf 14564270277) (lf 14564270277)) (node (lf 16711999717) (lf 1022438074846249028) (lf 16711999717) (lf 16711999717))) (node (node (lf 10268893333) (lf 3539291) (lf 8191345251910836518950) (lf 10268893333)) (node (lf 93696104730989123407855654) (lf 139648580960286) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912858267791) (lf 1022435872064864268) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958119) (lf 8191183108030599725068) (lf 1958119) (lf 1958119))) (node (node (lf 88521357582479) (lf 864777998933950494) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980091067) (lf 7527136372163099492404) (lf 16980091067) (lf 16980091067)) (node (lf 52232775720983) (lf 1130512368188047382) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800679) (lf 7010609502809062080526) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1646725) (lf 3178765) (lf 6789149499130388987926) (lf 1646725)) (node (lf 11879653541) (lf 1026922978682372154) (lf 11879653541) (lf 11879653541)) (node (lf 13624729795) (lf 138550948364346) (lf 13624729795) (lf 13624729795)) (node (lf 52232641437727) (lf 1130522265537675312) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 14027202705) (lf 3359035) (lf 7231979448788838760480) (lf 14027202705)) (node (lf 11879686313) (lf 1035953267681312868) (lf 11879686313) (lf 11879686313)) (node (lf 14698537163) (lf 9372081014206750490710) (lf 14698537163) (lf 14698537163)) (node (lf 893003) (lf 6051171644292049518604) (lf 893003) (lf 893003))) (node (node (lf 1794195) (lf 3408231) (lf 7231970454783723536440) (lf 1794195)) (node (lf 106115288703129) (lf 1144008871808253996) (lf 106115288703129) (lf 106115288703129)) (node (lf 44535523156041) (lf 1022418280012775438) (lf 44535523156041) (lf 44535523156041)) (node (lf 958547) (lf 6789068429939049660430) (lf 958547) (lf 958547))) (node (node (lf 1318945) (lf 864785695381127212) (lf 1318945) (lf 1318945)) (node (lf 4362592311) (lf 8486529193584326639668) (lf 4362592311) (lf 4362592311)) (node (lf 122609976631495) (lf 846764697520144416) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872496543863466033208) (lf 8191327224318187470862) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1335431) (lf 8389500989) (lf 6936714443421567451156) (lf 1335431)) (node (lf 11476983971) (lf 837768495797583924) (lf 11476983971) (lf 11476983971)) (node (lf 105565935583390) (lf 927853678659469366) (lf 105565935583390) (lf 105565935583390)) (node (lf 1549304248486395928) (lf 846766896543399972) (lf 1549304248486395928) (lf 1549304248486395928))) (node (node (lf 1155085) (lf 3277079) (lf 8117414151631694954518) (lf 1155085)) (node (lf 33538393350157) (lf 1135012668274344000) (lf 33538393350157) (lf 33538393350157)) (node (lf 56630687948871) (lf 9298185939426093072448) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 891816086956720188) (lf 843875) (lf 843875))) (node (node (lf 12147957909) (lf 3342663) (lf 8191147092427720228900) (lf 12147957909)) (node (lf 33538930286629) (lf 810734797969588254) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510062301381) (lf 9371981942711529554020) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056395) (lf 7305586270103599759372) (lf 2056395) (lf 2056395))) (node (node (lf 12684894357) (lf 3449251) (lf 8191237177614407335996) (lf 12684894357)) (node (lf 12685107371) (lf 119858310889516) (lf 12685107371) (lf 12685107371)) (node (lf 1728659) (lf 1022413882368851988) (lf 1728659) (lf 1728659)) (node (lf 2056419) (lf 6493974567954688507918) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1351813) (lf 1148555360443678910) (lf 8117396136133673811988) (lf 1351813)) (node (lf 125906229502117) (lf 105562176487478) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575921) (lf 16912449590) (lf 4362575921) (lf 4362575921)) (node (lf 14967087323) (lf 1130500274633703462) (lf 14967087323) (lf 14967087323))) (node (node (lf 5301854223) (lf 3309861) (lf 8191345243114743496726) (lf 5301854223)) (node (lf 103915460010125) (lf 1144027564110495822) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646665) (lf 138552156323916) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1022431477373730878) (lf 1892455) (lf 1892455))) (node (node (lf 963857191810515078) (lf 3490135) (lf 6936804525309719674918) (lf 963857191810515078)) (node (lf 6936804533563976614036) (lf 8043708244528061857822) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535523106831) (lf 1130500272888872972) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676941) (lf 7010510422517748121612) (lf 15906676941) (lf 15906676941))) (node (node (lf 34636696838159) (lf 3539327) (lf 8191345268403510935620) (lf 34636696838159)) (node (lf 11658630518499585720364) (lf 12080037940) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 14832672917) (lf 1022408384944848918) (lf 14832672917) (lf 14832672917)) (node (lf 16712114357) (lf 6789149494732342476814) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 335897) (lf 3416479) (lf 7231844335302459260950) (lf 335897)) (node (lf 126455045701766) (lf 138547525812278) (lf 126455045701766) (lf 126455045701766)) (node (lf 7121298999747529801888) (lf 9150503897146556252218) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16980353229) (lf 1130525563401519142) (lf 16980353229) (lf 16980353229))) (node (node (lf 3288604689) (lf 3424565) (lf 7010591498306157215776) (lf 3288604689)) (node (lf 7449403407) (lf 15436144742) (lf 7449403407) (lf 7449403407)) (node (lf 1777865) (lf 9298276019115222040654) (lf 1777865) (lf 1777865)) (node (lf 1892521) (lf 1130522267014070342) (lf 1892521) (lf 1892521))) (node (node (lf 10805780629) (lf 3293533) (lf 7010609521500759752752) (lf 10805780629)) (node (lf 1515577) (lf 7527082324569524437036) (lf 1515577) (lf 1515577)) (node (lf 113813078204559) (lf 1130525561656688652) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 8117423153333391573004) (lf 16040911055) (lf 16040911055))) (node (node (lf 122608365609119) (lf 10604306462) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953559213) (lf 9298023803242437673012) (lf 12953559213) (lf 12953559213)) (node (lf 52232641372183) (lf 1130522263792844822) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 7231979438893234110478) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1384601) (lf 3293453) (lf 8191102048734865047574) (lf 1384601)) (node (lf 1450153) (lf 1135009369605242938) (lf 1450153) (lf 1450153)) (node (lf 1613893) (lf 9298194943326812946490) (lf 1613893) (lf 1613893)) (node (lf 122610245099727) (lf 1130525564072607792) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 10134659219) (lf 3506491) (lf 8117423164328507850784) (lf 10134659219)) (node (lf 12953460905) (lf 1144039658604183652) (lf 12953460905) (lf 12953460905)) (node (lf 8043708269824413548682) (lf 138553095848026) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909355) (lf 7010402336126691033100) (lf 909355) (lf 909355))) (node (node (lf 12550660243) (lf 3359083) (lf 8191201146618365050936) (lf 12550660243)) (node (lf 136902151184553) (lf 8412553061706957799468) (lf 136902151184553) (lf 136902151184553)) (node (lf 1513254010252492816) (lf 1130506870092955662) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974931) (lf 8117234003248553295886) (lf 974931) (lf 974931))) (node (node (lf 1297054836638023696) (lf 918828891043889196) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 8523358271) (lf 9298276004821570879540) (lf 8523358271) (lf 8523358271)) (node (lf 135804653068439) (lf 1130507970812559392) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712114361) (lf 6124994653782087483412) (lf 16712114361) (lf 16712114361)))))) (node (node (node (node (node (lf 286731) (lf 1040507) (lf 7674521155976508391444) (lf 286731)) (node (lf 10805829785) (lf 11543830572) (lf 10805829785) (lf 10805829785)) (node (lf 4228341791) (lf 963872580610506806) (lf 4228341791) (lf 4228341791)) (node (lf 9076770979996205891734) (lf 1022431475360464928) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1006739467) (lf 3260687) (lf 6936804516513626652694) (lf 1006739467)) (node (lf 483371) (lf 918839886160166976) (lf 483371) (lf 483371)) (node (lf 13490495683) (lf 113262583201856) (lf 13490495683) (lf 13490495683)) (node (lf 140202699579599) (lf 1022424879901212728) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 12013723795) (lf 3547567) (lf 8191246169420499304480) (lf 12013723795)) (node (lf 3959857203) (lf 1144040758115811430) (lf 3959857203) (lf 3959857203)) (node (lf 51132727140421) (lf 136354743648356) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958125) (lf 6789068428839538032652) (lf 1958125) (lf 1958125))) (node (node (lf 1319061) (lf 3539307) (lf 8191246182614638837816) (lf 1319061)) (node (lf 1116994424494424216) (lf 7896071249239915102252) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14027448465) (lf 1022431474152505358) (lf 14027448465) (lf 14027448465)) (node (lf 679987) (lf 6493929531958414721038) (lf 679987) (lf 679987)))) (node (node (node (lf 1335443) (lf 1139548161054703804) (lf 6789149498030877360148) (lf 1335443)) (node (lf 29140078338083) (lf 12080701492) (lf 29140078338083) (lf 29140078338083)) (node (lf 139650796044446) (lf 13825065014) (lf 139650796044446) (lf 139650796044446)) (node (lf 136903762043033) (lf 1130511269615927332) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 9887797121270128132100) (lf 3522847) (lf 8191210135125922136086) (lf 9887797121270128132100)) (node (lf 97318390292645) (lf 1026932874152804428) (lf 97318390292645) (lf 97318390292645)) (node (lf 113812943986883) (lf 9372081002112122585152) (lf 113812943986883) (lf 113812943986883)) (node (lf 1859779) (lf 1130517868296405052) (lf 1859779) (lf 1859779))) (node (node (lf 47830836387863) (lf 3440975) (lf 7969840206738331500580) (lf 47830836387863)) (node (lf 93091568025198314593337364) (lf 837756396002263070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121509793800333) (lf 138001326563388) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501029) (lf 6789122472035066576908) (lf 8389501029) (lf 8389501029))) (node (node (lf 14832279693) (lf 3416479) (lf 8191327249606954909756) (lf 14832279693)) (node (lf 1548349) (lf 138550008840236) (lf 1548349) (lf 1548349)) (node (lf 14832836819) (lf 1130507970007253012) (lf 14832836819) (lf 14832836819)) (node (lf 1728691) (lf 7969714093854136991758) (lf 1728691) (lf 1728691)))) (node (node (node (lf 319495) (lf 8523849793) (lf 7305766418486741418004) (lf 319495)) (node (lf 8412526040113757855876) (lf 117656804573238) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4362477601) (lf 1144052852273938486) (lf 4362477601) (lf 4362477601)) (node (lf 9224371956933029675210) (lf 1130506871703568422) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 927820697673220230) (lf 3440941) (lf 7010501426313609642016) (lf 927820697673220230)) (node (lf 8707709976289488486540) (lf 1144031962157006934) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973286981) (lf 117661569302606) (lf 5973286981) (lf 5973286981)) (node (lf 16040911015) (lf 1130525565012131902) (lf 16040911015) (lf 16040911015))) (node (node (lf 5972893719) (lf 3293529) (lf 7969840207837843128358) (lf 5972893719)) (node (lf 9002857885867424645268) (lf 9371909846634584522782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 100949364644900102929465358) (lf 1130507969470382092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 8191147079233580695564) (lf 1957999) (lf 1957999))) (node (node (lf 10551960982613844549646) (lf 774706006252159006) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12953559227) (lf 7600896326860307644468) (lf 12953559227) (lf 12953559227)) (node (lf 1098997070428668052) (lf 1130504671606538262) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16443547829) (lf 8191147080333092323342) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1187975) (lf 3383707) (lf 8191075027137100775446) (lf 1187975)) (node (lf 3288670245) (lf 927843786745823290) (lf 3288670245) (lf 3288670245)) (node (lf 869298094524989600) (lf 9150548933142830039098) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 52232909938767) (lf 1130506872374657072) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 11879456911) (lf 3473719) (lf 8117396142730743578656) (lf 11879456911)) (node (lf 1450033) (lf 16912449543) (lf 1450033) (lf 1450033)) (node (lf 6107553867) (lf 9371927891819419615318) (lf 6107553867) (lf 6107553867)) (node (lf 16711983305) (lf 1130522267685158992) (lf 16711983305) (lf 16711983305))) (node (node (lf 14564139161) (lf 3375461) (lf 8117423173124600873008) (lf 14564139161)) (node (lf 66524816023605) (lf 8486313016404165951532) (lf 66524816023605) (lf 66524816023605)) (node (lf 8781650092566125297862) (lf 1022405085873045518) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941713) (lf 8191237151226128269324) (lf 1941713) (lf 1941713))) (node (node (lf 14966579343) (lf 1144001175697211422) (lf 14966579343) (lf 14966579343)) (node (lf 16980091053) (lf 119858847760436) (lf 16980091053) (lf 16980091053)) (node (lf 119311441748167) (lf 1130493677161185312) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783975) (lf 8191210130727875624974) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089211) (lf 6789122476433113088020) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 1116987274514333740) (lf 12953329809) (lf 12953329809)) (node (lf 8523341879) (lf 1135009369000722486) (lf 8523341879) (lf 8523341879)) (node (lf 66526426882121) (lf 1022438072430329888) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 11476770955) (lf 3227925) (lf 8117396137233185439766) (lf 11476770955)) (node (lf 12550758563) (lf 12886007872) (lf 12550758563) (lf 12550758563)) (node (lf 13758963909) (lf 8486484164185122619456) (lf 13758963909) (lf 13758963909)) (node (lf 1144036915530088654) (lf 1130517868027969592) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1220629) (lf 3260741) (lf 8191345248612301635616) (lf 1220629)) (node (lf 12148170915) (lf 1144050653854679160) (lf 12148170915) (lf 12148170915)) (node (lf 59929625468941) (lf 138553901154406) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941675) (lf 6051207673089068548108) (lf 1941675) (lf 1941675))) (node (node (lf 1220749) (lf 3391859) (lf 8191345261806441168952) (lf 1220749)) (node (lf 94905178124558541550665770) (lf 9371810775139363586092) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728595) (lf 1130524462279262222) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 7305586271203111387150) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1089541) (lf 2089087) (lf 6936768486617095995412) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1035926879402246196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356162593) (lf 1035945568885194806) (lf 35738356162593) (lf 35738356162593)) (node (lf 1794139) (lf 1130517866685792292) (lf 1794139) (lf 1794139))) (node (node (lf 112711552835723) (lf 3277089) (lf 8191237156723686408214) (lf 112711552835723)) (node (lf 103915460059277) (lf 1144026464598868044) (lf 103915460059277) (lf 103915460059277)) (node (lf 127007486173379) (lf 119860458373196) (lf 127007486173379) (lf 127007486173379)) (node (lf 13134604257418382426148) (lf 990895278759051324) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 84023517546404981246148614) (lf 3211601) (lf 8191210142822503530532) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 9297996769550045495326) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707800064226900869260) (lf 1022399588180606988) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389500973) (lf 7674566187574735667212) (lf 8389500973) (lf 8389500973))) (node (node (lf 1302559) (lf 3539325) (lf 8191291221909447508030) (lf 1302559)) (node (lf 33539064504365) (lf 9371981911925203976236) (lf 33539064504365) (lf 33539064504365)) (node (lf 14161584277) (lf 1022431474555158548) (lf 14161584277) (lf 14161584277)) (node (lf 8121131109) (lf 6493992582353198022670) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1368199) (lf 211114689232960) (lf 8191246162823429537812) (lf 1368199)) (node (lf 56628540153895) (lf 125353251864630) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115691389105) (lf 105565599039546) (lf 106115691389105) (lf 106115691389105)) (node (lf 191323345494092) (lf 1022425978204897318) (lf 191323345494092) (lf 191323345494092))) (node (node (lf 1140973581) (lf 3440943) (lf 6789194540624220913696) (lf 1140973581)) (node (lf 4228259879) (lf 1035947769988956250) (lf 4228259879) (lf 4228259879)) (node (lf 14564270279) (lf 9298140911126400680014) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 1130517868833275972) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3825475609) (lf 3440987) (lf 7969849215037097885734) (lf 3825475609)) (node (lf 31339772698647) (lf 126454441230366) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609573945547) (lf 1130512367516958732) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523735119) (lf 7674674273965792755724) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805829775) (lf 86870344515614) (lf 10805829775) (lf 10805829775)) (node (lf 139100906021045) (lf 9150422829054728552500) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232775721043) (lf 1130507970141470742) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121147495) (lf 7969822180245194080270) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1187973) (lf 3260681) (lf 7010501420816051503126) (lf 1187973)) (node (lf 11879653543) (lf 12483338298) (lf 11879653543) (lf 11879653543)) (node (lf 5570617411) (lf 125356808634426) (lf 5570617411) (lf 5570617411)) (node (lf 52232909873183) (lf 1022425978875985968) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 14026940557) (lf 3277113) (lf 7674692299359418548256) (lf 14026940557)) (node (lf 35737416605737) (lf 17046683655) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698520779) (lf 138552827412566) (lf 14698520779) (lf 14698520779)) (node (lf 1117019166727536808) (lf 1130525566756962392) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 1532063) (lf 3506533) (lf 8117504237917893689392) (lf 1532063)) (node (lf 94300641436780481776779288) (lf 11543167020) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 8781650092566125265038) (lf 1022408384407977998) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130857723101360) (lf 5534689832924518449166) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 122608365592727) (lf 94566925910060) (lf 122608365592727) (lf 122608365592727)) (node (lf 4362592315) (lf 136351522422836) (lf 4362592315) (lf 4362592315)) (node (lf 135804250415303) (lf 1130500274231050272) (lf 135804250415303) (lf 135804250415303)) (node (lf 2039929) (lf 8191246159524894654478) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1597573) (lf 8389566557) (lf 7969714097152671875092) (lf 1597573)) (node (lf 11208532131) (lf 1144008872412823596) (lf 11208532131) (lf 11208532131)) (node (lf 140200686117051) (lf 1035933474257109046) (lf 140200686117051) (lf 140200686117051)) (node (lf 1549304248486510616) (lf 1022408385884373028) (lf 1549304248486510616) (lf 1549304248486510616))) (node (node (lf 13624270987) (lf 3162391) (lf 7305757412386998288406) (lf 13624270987)) (node (lf 33538124898317) (lf 1035933476472012864) (lf 33538124898317) (lf 33538124898317)) (node (lf 1630279) (lf 138551351017536) (lf 1630279) (lf 1630279)) (node (lf 1144036915261587614) (lf 1130507972691607612) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 1243022086067363844) (lf 3211591) (lf 6789194542823244169252) (lf 1243022086067363844)) (node (lf 837768498751226002) (lf 6862963501421172195358) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 121510062301387) (lf 139654889193596) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958059) (lf 6936651388628737638412) (lf 1958059) (lf 1958059))) (node (node (lf 1810573) (lf 3539315) (lf 8117423179721670639676) (lf 1810573)) (node (lf 11585104751532957909034) (lf 9150512896649229615148) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1761491) (lf 1130491477332590612) (lf 1761491) (lf 1761491)) (node (lf 2023651) (lf 8191029986742780477454) (lf 2023651) (lf 2023651)))) (node (node (node (lf 565253) (lf 140204310257855) (lf 7010591491709087449108) (lf 565253)) (node (lf 125905692565667) (lf 102263507337270) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738222010401) (lf 15301640246) (lf 35738222010401) (lf 35738222010401)) (node (lf 12765696389844770185290) (lf 1022439172210409508) (lf 12765696389844770185290) (lf 12765696389844770185290))) (node (node (lf 7527046280383705464964) (lf 3195173) (lf 8117504223624242528278) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 1035941173053407310) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486466154191170060422) (lf 125358016593996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 1130511271360757822) (lf 15369543845) (lf 15369543845))) (node (node (lf 7895918115861830975622) (lf 3408215) (lf 6936768496512700645414) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 9371810767442782191646) (lf 101716973625493) (lf 101716973625493)) (node (lf 1695823) (lf 1130493675819008012) (lf 1695823) (lf 1695823)) (node (lf 1941709) (lf 6936714439023520940044) (lf 1941709) (lf 1941709))) (node (node (lf 34636831121423) (lf 3441023) (lf 7674737355146901635140) (lf 34636831121423)) (node (lf 68723839311925) (lf 918833285130797108) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443449541) (lf 1022405086409916438) (lf 16443449541) (lf 16443449541)) (node (lf 7852564533) (lf 7231862345302922264590) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 204817) (lf 3227907) (lf 6789122477532624715798) (lf 204817)) (node (lf 1035920284480454790) (lf 136348368306230) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115557171361) (lf 9371810782835944980538) (lf 106115557171361) (lf 106115557171361)) (node (lf 139103053766861) (lf 1022435873809694758) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 2214731789) (lf 3260721) (lf 8117360113933724549152) (lf 2214731789)) (node (lf 4228210727) (lf 15301927012) (lf 4228210727) (lf 4228210727)) (node (lf 1646789) (lf 136353267253326) (lf 1646789) (lf 1646789)) (node (lf 15504023721) (lf 1022439174357893188) (lf 15504023721) (lf 15504023721))) (node (node (lf 10805780631) (lf 3195229) (lf 6936804530807277813808) (lf 10805780631)) (node (lf 93696104730989123407855638) (lf 810742494550982700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 131406606508239) (lf 1130522263121756172) (lf 131406606508239) (lf 131406606508239)) (node (lf 2089199) (lf 7010609501709550452748) (lf 2089199) (lf 2089199))) (node (node (lf 105014166282391) (lf 927828393717252126) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115557138605) (lf 8043645206227906461748) (lf 106115557138605) (lf 106115557138605)) (node (lf 48934106488855) (lf 1022431474689376278) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 7674692289463813898254) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1253521) (lf 3195149) (lf 6936723451720333836310) (lf 1253521)) (node (lf 12416524453) (lf 1035930177937129530) (lf 12416524453) (lf 12416524453)) (node (lf 14161600707) (lf 139650460008506) (lf 14161600707) (lf 14161600707)) (node (lf 69825364418591) (lf 1022438073504071728) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 7674638256168252850316) (lf 3391803) (lf 7305766425083811184672) (lf 7674638256168252850316)) (node (lf 106114751766673) (lf 1117018060839911524) (lf 106114751766673) (lf 106114751766673)) (node (lf 13893197963) (lf 125358956118106) (lf 13893197963) (lf 13893197963)) (node (lf 892971) (lf 6124958620587021942796) (lf 892971) (lf 892971))) (node (node (lf 1532043) (lf 3424615) (lf 7674692312553558081592) (lf 1532043)) (node (lf 136902151184565) (lf 7084387488397454164012) (lf 136902151184565) (lf 136902151184565)) (node (lf 1513254010252525640) (lf 1130504671069667342) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 958515) (lf 6936642382528994508814) (lf 958515) (lf 958515))) (node (node (lf 35736342749209) (lf 864785695515344940) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356211743) (lf 9298185932829023305780) (lf 35738356211743) (lf 35738356211743)) (node (lf 118211661586583) (lf 1022420480244023328) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130777) (lf 8191345238716696985614) (lf 16712130777) (lf 16712130777))))) (node (node (node (node (lf 1597575) (lf 8389369917) (lf 7010501419716539875348) (lf 1597575)) (node (lf 12013854883) (lf 864790093427638324) (lf 12013854883) (lf 12013854883)) (node (lf 139650863194298) (lf 981896874993221686) (lf 139650863194298) (lf 139650863194298)) (node (lf 14564384969) (lf 1022420480512458788) (lf 14564384969) (lf 14564384969))) (node (node (lf 42334217707533) (lf 3293463) (lf 8191201127926667378710) (lf 42334217707533)) (node (lf 33538124849165) (lf 1144019867394883648) (lf 33538124849165) (lf 33538124849165)) (node (lf 98530627489893313900199942) (lf 9371972915721065496640) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811075) (lf 1022425979681292348) (lf 811075) (lf 811075))) (node (node (lf 1253525) (lf 3440973) (lf 6936804524210208047140) (lf 1253525)) (node (lf 33538930286613) (lf 6862999530218191224862) (lf 33538930286613) (lf 33538930286613)) (node (lf 130306155323589) (lf 9372081021903331885156) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056363) (lf 7674521151578461880332) (lf 2056363) (lf 2056363))) (node (node (lf 14832378005) (lf 3187075) (lf 8191246184813662093372) (lf 14832378005)) (node (lf 105015911276715) (lf 9298140892434703007788) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698602707) (lf 1022418280415428628) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 6789122473134578204686) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1613957) (lf 1148555360443547838) (lf 7010609506107596963860) (lf 1613957)) (node (lf 6641602578041397330052) (lf 112159112134710) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362575905) (lf 17046683702) (lf 4362575905) (lf 4362575905)) (node (lf 14832853203) (lf 1022418281623388198) (lf 14832853203) (lf 14832853203))) (node (node (lf 81605370651179753903570950) (lf 3162407) (lf 6125057710773940551712) (lf 81605370651179753903570950)) (node (lf 130303739076749) (lf 14362402902) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899528773) (lf 139651667968076) (lf 4899528773) (lf 4899528773)) (node (lf 13208400242012121219142) (lf 1130517868430622782) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1253401) (lf 3178841) (lf 7010591501604692099110) (lf 1253401)) (node (lf 9002857885867424759972) (lf 113260301500446) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232238784527) (lf 1022418279878557708) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906676909) (lf 6936768482219049484300) (lf 15906676909) (lf 15906676909))) (node (node (lf 52228882882575) (lf 3178881) (lf 8117504250012521594950) (lf 52228882882575)) (node (lf 11658900736126696767540) (lf 1135006070465806388) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16443285653) (lf 1130494776001740822) (lf 16443285653) (lf 16443285653)) (node (lf 16980549861) (lf 6936723447322287325198) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 598041) (lf 3449251) (lf 7305631311597431685142) (lf 598041)) (node (lf 1384489) (lf 139646903238710) (lf 1384489) (lf 1384489)) (node (lf 869299194305118384) (lf 9298077849736501100602) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1810637) (lf 1022418282294476848) (lf 1810637) (lf 1810637))) (node (node (lf 5436088337) (lf 3473717) (lf 7231952427191074488352) (lf 5436088337)) (node (lf 11142328850567661961254) (lf 16644087928) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 1663051) (lf 9372081009808703979598) (lf 1663051) (lf 1663051)) (node (lf 16711999657) (lf 1022438074980466758) (lf 16711999657) (lf 16711999657))) (node (node (lf 12416393365) (lf 3342685) (lf 7305757426680649449520) (lf 12416393365)) (node (lf 35737953558581) (lf 7600869300864496861228) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609439694991) (lf 1022398488803180558) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718415) (lf 8191210129628363997196) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671546511) (lf 1026907585519583262) (lf 10671546511) (lf 10671546511)) (node (lf 139101174472877) (lf 112162266251316) (lf 139101174472877) (lf 139101174472877)) (node (lf 103367511432038939215151174) (lf 1022438071759241238) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 7305766415188206534670) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1646745) (lf 3326221) (lf 6936768487716607623190) (lf 1646745)) (node (lf 1515689) (lf 1135009369739460666) (lf 1515689) (lf 1515689)) (node (lf 55530505183301) (lf 9298276008120105762874) (lf 55530505183301) (lf 55530505183301)) (node (lf 140202699612375) (lf 846777891659677752) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1220755) (lf 3522875) (lf 8191210140623480274976) (lf 1220755)) (node (lf 12953460881) (lf 1144039658738401380) (lf 12953460881) (lf 12953460881)) (node (lf 1679437) (lf 139652607492186) (lf 1679437) (lf 1679437)) (node (lf 811083) (lf 7231763265011608305676) (lf 811083) (lf 811083))) (node (node (lf 12550660235) (lf 3391851) (lf 8117423177522647384120) (lf 12550660235)) (node (lf 136902151184537) (lf 9150422824656682041388) (lf 136902151184537) (lf 136902151184537)) (node (lf 1513254010118275088) (lf 855762001170251790) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 974899) (lf 8191020979543525720078) (lf 974899) (lf 974899))) (node (node (lf 1297071879269629976) (lf 927836090164428844) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 69823350956063) (lf 9372080995515052818484) (lf 69823350956063) (lf 69823350956063)) (node (lf 135804116066455) (lf 1022424878290599968) (lf 135804116066455) (lf 135804116066455)) (node (lf 16711884985) (lf 6789077440436839301140) (lf 16711884985) (lf 16711884985)))))))
set_option maxRecDepth 524288 in
private def p41060 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x107c12d8c151d82483c7254c15901e204c60a884707de31ea907c0471d7e351c71184c90062036c10a8063045e22dc4354c9f90260dfc0b186e1101e3104907424f8db21bac13f86e11a12203c389881326021dbc127837b02c60dfc1f48c41193e098c907c41f1cd5327e13f86eb0db2093c0af816306f61ffc1d3930904ce327c2238de7068e37aa64fc37f0db20d74407881318a2327c64d920f0d3a1d243ea87b5060e0c9436092cf11bd4c263cf871f0f1a38f41a382c503561712620cc15086210cc6f74c15901e204c6288c9f080a3052127c80f25de11249848aff25e2347462080e9049e096c985cd711c7a0b4c7255309901e4bbc409920b00ce31bc6828c37080a093c97ec25b1c95482e9058ad501064bf402593079cd64c1672582d11b014bbe9778d0aa6031b6422a9300a607475c4715301a40e203c409841f25de327c63d8c411a3a0fb41278e4aa5ff4bc4041884715254bf6407837f25e2204c8f9840914e94bee30e886f80c621bc4a252f5a5ea21b297cc4c902a2187497bc57f12864bd64cc8930a5e70bec04148b9933222e2978cafd15fe020a977c84719214bb6407881308454bae0748082a5d3059c04149538fae19a42c8863512a6259447e89bb07261bf441a4cc98cda3322973c2ff05fa020a972c28507660e4a96ec39325ba18ea2e5c2670459170e2e187910b954b8e23b84710b814b860c5819921f94b7e4048309072e18d496ec8ff120e255296dc80f0fce1d6c41e52c78fbe4b1a928c81124a14b6640687c10cc2209296bc0f104214ac6958883c9273267449c51c78b32471a495c96512554b5607a8082a5a7241c47f52d191ce4b3e4c58978a4af1c1492b88faa4ab202c2029254a59b202c1848403071d4b2e8f589a2a593202c1f69254a3f7202c1f892c907221c0c8fd52c987e24732930c69d24c14b1e094835aa58b127435f52c38f260c4c2e092c1891200b295fc5810ad54af626b8082a50725344bf9282a57722bc95cc86f00c54ade45692b5933223b2478c96311e14ace2c885e0918b0874391486790ce2312958c79b0749260e4c18704a55f1d5c41d52ad8e724aae27a928ea55312747f749a5817a3f6a42ec85d13494a9e3c987a70b894a8e3a292a2a54b0a2c1e892a3816a0b1a4a5c9b312954a863a891f0a53f1f0494ec66110514a6e1ea88130e82198c41552998eae210294bc75924514a56082813ca4eb166c93a52939026106c421529184fa0c02304c129081a094483c46038c121e64301528f8eb21c8a946c4f709e600b2361c69d0d854a2e352875d09621fac368528989d649ba943c7e910754a1635286a904ad4a0e31987830e094a06433897d0e0949fe38282df12fe269c466486390c6254a93ec0b5059149ee4d3894ca4f313c4276802ca3d347a44a65277813611e493ac10d005949ce93289b6a4e31a9c354802c9243262c490526f8e8a48a2469c1290bc52186351873f2451150634e88f711f6217443088cd12ea260c17286c30a821c12432c86511a54976403828324b949b6395870490bf201c41a89b710be23944da885d11ee0a1c184925b071e49ae21a8354a4d31b04933c8cf24cb26744bb5263850e0b7a1c2c3850e09498624e86c2a4bf25e44c5893aa4bb0ff4175925b906a493416f52598e0a254492bc98b13054956184838ea4a70a1c1848396a4a31f043298824a49f252c4d989a291a3262c468524d91a2262c4dc524b809e09521b7c36f00c623bc437c98910dd492623884b48d8f013c3638256868f00f4136821704850cf619e8793068d491e027826f04a949164468103934222aa080c10302021ea22f5c30d074917962f285eb0f51490e01d815f0105490636684d124391b3e35286cf0e4548fe10b8241047e1f1c1a0523d842e090291dc2790ddd48e63e48340a46f014423a84eb096548d62a7858ca467013c1448256a4631a8c3538494a45f48a43918811030948b6137826d058548ae2ad8475096512ee25d922b097212dc2a884710a5548ae26584cd0a5512ee2ad84baa453204c1458722a44f059c26e9224a43b013c90e4001800e000414c822ca44b013c1388082a4471914391522189de1c8a90fc9a111a9487612c802b096d486e2fc85f50f51486602884d10105485e352880f0fce1ea290ac38907021ef41a25213830e062c1a25211833606841a248b7934222da904c04f24114836136920ca41f0dec3708bdaa41b013c10b8258a417013c138920984b200540415207809e09bc12d4915933e2452902c3970396480e47b89a71145480640291ff0c6e0e444a5877710ce268c41151ff900a23d447e886710c6268c4a986350c6e1dd437a8822a3fb101c05e81c6a3f71e1c31c51f9851647de0cb82c8a3eb203439d87bf104d47ce1be837f010547c640387d9082220d28f7c4db0105263637888231346219c47a898d071e1c043c446f18de21bdc3c4838f23db26444ce88f8a3d726cc47a51e990ba26d28e9c69b0f6e1cac8e951e7861a0d128f2c3770681478e09481c4a3c3083411d8082a3bf20442cf867d09ea191a8eec23d23b71a8c24986baa3b326d48ebc9a711ed4756183838ea3a708ac35851d19102267c49651cf8e0a26d41c2c9a712fd0e0e1c2807d070547364048392a39726cc4d851c986ee048c1a044bb88ea12ea8e3c6530c8d) (q (ReplayFast.packedGroup 6 0x161c62884b9173e4c440928be9262e2ffc5158bf897d32eb45158bb2973f20444078be9262e2e7c5d9866d17314c5e710931897d320444078bff17d219b45f14c518f3e1e546288125262219943008c9ea6230d74407880310264c4498c8e2117fe2fe43ea93169c430ebc1158e210892388a98cc81318e94c5e98a8285101e200c61e835711c623a44d3890711ee26f41c783af17fe1d2441a5315860e0c245df531197022eb45b98bb30fb20c243a4883506ae38e64db8d5d933a2392628c811101e1e7c3ca93150c0e1a3c71c8e7d1aba0a6c5d34bd184521b6437686eb18a24c445e853158f3e1e543328605193d314611487130ede03cc03386d90dda31425e8c80f010648945e88b12a6271edc4c8c99d13221e22988c06902c63142980c9991285348e4548cf5933e220266fc943199f26644564cc99cd6111c6fe4c9f9022203c64f8d0319be199c67a4c9f993e33246724c9f8cd219cc6674c51901e204c20f920f1cd637f4223930084531b64376824f0dd6203c3ca88130f1a1db462888011a4608a40348077027e058c0af837f02b20fe4180841f241e3b0475f8dfd1b9e369c26480df01f6327c1588e97087e4c0665082511831327e6d38033008e388c130806310d62684446811287f30fe462a840518310fe61f983f9181d28ae3ea87490c0e28ac3024c7d8faa1d242b6856b1457199424b883524e61afa114c6ed0db21e543c688011a46204c114844f25ce481c53f8b0514ba0cc62048a2a84531bb436c87950f1a2004691876d102608a49038bd1066231f462a8c0f07fa327a198d20717a2020c07880ed019a0cc46508c190812327a198c80f1026107c18c83f3241e3b0475f8dfd1a8e011c264843f02a200c474b83310666388c6d3826124bf018c43589a1111a045a5e8c80f1026107c5828a9d14ba0ff451542298eda1a6c401879f0f2a1c7438988130452020c90c804d009629fc5828a9d1466181c2b587490faa0ff414383a9060e2b1455d838f258a2e3696788fa84531aac40980cd05f603c407383e9048e08a462a8b8117a208ac1da8e208453204c1f48229171a2f741d7925e8453204c1f48ba707e6203c40983ab1bf23a9c7568e211afa3a5c0a884c9006a08a4021842300c606bc4368999250722b40fe4d23901e2c4c94192e7101e204c6408ca707de348c5898c9f188d4a0e4078d23102632041bf9207194e311c20f83ef1455497e1158e2098a3203c6288d16a4bb1f6c2ef925f0d7d39864978da5934221da628c81118a233f264ec0e7010531463b686d90dda1bac38e87131a1e18ac574808301ce3144332866d0ada3362628cae925ce325c04182fb174e1f543a4925d04a230f2620c627182b4b9c20f4bcd82ca2df6078808296cb0ecc1d889e8945f29dc5848a2f14aa283411583b1080a449257dc80f14eb211c5784a3d952e203c550881314ca102420f8a3d14570944725424f8dc2093a504c27b06ee0be411f424f8dd61bb45048da5049e32745b28afb101e204c5158c41182a0bfc22792f108123a5a515ca2b05fe0bec53a4b65993a28246d2824f0e3e1c4c409876f0db21ffc6848e61145603bc1638a7506ee2d945be8bcc96cb0ec45b24a7598a20ecc5c54a2b94562a44549808294570ddc51591f314e60ec45144a2b94ea0ec45154e61901e4bbc73092091c8e4a0c57a825114a14a0e3cf878d23e6490c01f85c69cc3203c97780f32506118a64ecd0908523102504cda5049e203c37686eb14123a0c64e8443088a399c98b8df8993b369437686eb1cc24c0457dcaf915f64b9c64e5301901e4c049774e61849e369437686eb0e261dbc9888af915f6327498980829413093c6d286ed0dd6398498a8a0907623422730c80f087a10fc21c8e611be64c5e07892f1108e2be457d8082a62b1c4c4098c5114ea29cc60a9315010528263d0871f0e261e345b283410076282457d8c9d01064b9c98ac76f262703cc2334a0980761c7c1d98a0915262e2c04182fb25fd282601d93131412020c973820f08cd4c4e38f82f908ce066c1634b6594562fdc5148bdb0766020c9738b6525ff02c41634da58dc2093c407871325fe1dbc6848da506fe4bba6d2c80f0f2a1e3440081611b4a0be49774da58f421e341a08beb00e201f440982471b4a0ec45bec3bb16f936963d0878d06823a0c6d28e2106422faa97fcd09101e4bfc685530d9cce111c6fc52ff908e4bfc1bf8c90a5ff1e543c688010eda05942338c90849f1e543c6824f100218ac3c68795049e1bac37688010dc23424407871326221dbc98992f1108e4c3454892fea6270bfc62053118db21bac376880f0eda4bbc90580f308ca4a0e9418d0aa61f011444c812ca5070fac4088803102631bc6828ad515ae33dc3a487d50106161c2c58cd3196e19b4273872d0c9620d44da89a7050e4a0a986c62b26030bfc905cad515ae020a60aca7514e64b9a127c6e11a12203c13f86eb0db2093c60a92ee993f09449074c158e26112422a876f193e482c409806701d230547358d8104b60b447254c9f901e342a620c80f25dd30566378405186d093e12787ff0db209fc3708d09101e204c034813f06f6058c1bf83e9052a30546208c9f26024c2620f8dfca603037497ec44705e2236410289631161483e4078813083e4bf260ac295101e204c3b682b70562) (ReplayFast.packedGroup 6 0x1ffc22a860713da247c3a589f30fb64b144b989b312ce268c356882308fa282632485c0931f269c4c7878893e72b1c4238a8a93db203c4f98abc8a271c74025871300a215ac027804d101e29342898dc71bb235946ea8dbf069614f46e789ed157927ce4238a888a271c74025871300a215ac40788130a262af4534840513e60d3c4f68e8493e7203c55e804f1c9627b6423844b1511144e289804f009627b41a78e550a7a35c24f6ce8f0a7a35da289c051009e3a2c1a78e5086631c74025871300a215ac027804d0db21bb435583310a263a9c7418d7d1c8e3a846e6834f0a7a290a289c01d0f42204c3c6851305f2090419f8a6a8a27013c4f6880f10262822198c6d9101e204c3ff83310a2627cc504ca83108e29924f9c04f13db0eb451e45138f3e013402887950c0e1c7402587130ad63a9c7568d7d1d42373429e85d715610cc63cf804d00a21e54303801d101e204c1bb82f9089e282451783310a2627b47568ea10bae3732289c80f10262a0c4f98a39143a103c1dd8e96859b093c04486d90dda1aac37587950e3e204c3c6876d059a20042898cc9003a2bec71983770486295422482c31cce29ae4f689f3077628724f6c3b1076627b252ac04f0096204c5358a7714aa10049834a6b809e012c985825114990cc6027880f10262b1c5358331148d399e027804b1afa391c1688e669c67013c51e4cc98f2a1e3440087b30e4e1aac34d880f10061e7c38f8813010647cc921837b02c6171c2e2847d0c921474356849512d600ac4ce82431352208c1d382c3083e2d6c2158cc896b72f0c5bb83b116b52f0e1d983bb1785333e0fe8ccf1135388606e82049bdf250464fc9a11119247e5848847152d21de2eb8abe8a271bac1278089059a1db42b986d90dda019c06680ef01e603a42c3858b0fde1e543c6880106ba1ecc39386ab0d361e7c38f8813193e192440f85c50b82043c23e849524921ab4015896b12da26744c5891f11be144c6f78d331bf20ccc1218de7058a39aa289c10f103e0d7440987ef1c66211c2898c8318b20ddc7108bde8a2720443258ccd10ee13842894e339022203c6a5ccff0c9632fa43bc8771cea054469e8d4a90ef043c1ae871f102621dc0a88ead0666090c1628e331cd70a6c5b18b7b1c430c1c19348778062081445588ad1342266443b89431a96362c756808706660284121829b1c65352e408880f0c2e18742e684c31625327e3cf878d193e3bb42e08e791c22054492484471dc2130c30e8d3d928626641a44c9f9022203c64f8d571a7a34cc0a88447040a22b44cc8943194e185c30e8d4b0b9a130c9248b138d1e2c4a64fc6ab0f3e1c7c3c68031193e37bc6b480871c4211f42e381a902460b1c6fc8247053a10f46f380a104ce390643b921f05e138866f780310f661c9c355869b10061c7c70086ad092a25ac015899d1352208c1d3829d087a0b1c050824110ee379c4d0826711aa0bc264fc7b30e4e1aac34d8811101e200c64f86ad12d626744d48823087e38847208205115a26644a186170c3a1734261868f09722c4e5898ee29c83388421f80311022204c6c58e751da6021c14e8495014200940148877030a26840d788ab040538860a881491da616f46d94c9f8f3e1c7c409878d08fa171c0d48123058e327c71081511cea3ab414e8b631c7b0ec45bd4b6996d20ec45c14e218062081445588ad1342266443b8943194e362c73a808701420a747564ca7898e187264fc43f2619314603180a117f336944354349915a0812166c76d0db21bb416680e90b0e18840338811101e1a3c5898e7d1b220b4412d8e5c859b1ffc3b686d90dda1ecc393869b101e200c310862b01060134025804f17f2293456e874d0fba09443608d711c8238f46df897512ee0b4c1668349134e26744bf898f136e1c143c485910c6220d45634bf990222b2a5f4c0fb02592f4666d8cf1093a3442589c80f16262e7e5cf8cdb0cce33c25cfc6690cda331a589c811101e29fe67f8a33999a19cc6704a139022203c114cc99191a19a464540898db21bb412786eb0e2608a43b78a13011228cc52ec80f1026107a4dfc15b026902263ca878d10022ba404480e9137d270668b8cfd0cd233ba081c10310ed02263ca878d1002203c4088ae904b610a404489c10c56020c2c38a7f05a2297473e4a7f9022203c6c88a5d8c421a3a4e0c7950f1a20043108c9f0b0e26fe315808290a3008c1fcc02703090b5625b857081131e543c68801101e0fe47208e3d1ae209ac16a82cd1a2e204467e88030fde343c06980430d361f54360897512ee269c4ce897f136e20d4338866d10a226fc4e0899f1312220446b80bf05e202249364a338f2a1e3440083f91cd628cc232816501e6020c025804f260928ce3ca878d10020fe47428e6b0886325a1fcc80f10260fac5198a5d0106059423283f894bb0fac079846514fd284e52e8a1294ff203c40983f987f2329c64083ed188d2976407881314ba10042078c8094bb203c4098c0f0812311a519c80f10262c4c53f840514b9284e3ff871304521dbc36c86ed049e1aac375871f17a20ddc1bf8a13146647cc912801d160a297412182c304a211247254a338e261dbc38f80ef01d20b1c1628449068e4c1a509c6ab048e2e7c4098a7f142638845194b9f8d56091c34d880f10061e7c3ca808301de))) (q (ReplayFast.packedGroup 6 0x1c7406f8a3d01ce020c3138a131916321c64c8c8d192616443a4925d092e13042b3857d0d2624cc0d78989115e080a52ec7490d7d28f6375824f0d36022416687130ede0cc412b8699112e2a2422286d9101e200c38e8a3c945f2044407871d0e26189c349856d190d225e34c82570f1a1e5437586ed0e260b343b7824f01120cc436c86ab101e204c4008afb112e033407680e7145e30544968933133e262444088af14ba355c6c58043010e02fc0d781b708463b0252ec151040928be38982cd0ede1bac12786ab0dda1b64044833104ae1a643ca878d1002225c07380ed019a203c4098ee71aa636240a88043010e28bc454899f110202fc0d781b708463afa44bc08302b204fc9218afb0fde31047738db11bb203ec62980d11b12297475f81b303fe011440988a91162267c4b18897138604b4095884f0baa175c2028eeb1db615846254c5382b23764022813f14ba3afc0d982031152267c44b812d025617342eb83531db6487472a4c41810604fc06f8c15126626244578204982b15f42bd84c90982131427f8edd1da611c424a4bd18afa080c5bec933131222ba57dc43f0866203c4098afb01ce020c9218301027e107c9078ec11d2e3afc6d3804709920ac406f80330afa388c498826110db2664436806295f7203c4098afb010604fc0ac841f1d82360475f8dcf099203540d8857d162724d40fe890511652bee407881300ee2df457d8c151d7d2bee03b8b1315f606bc0d88dcf020a04d25bec077101e204c60a8d80962703b4066804315f63b046a384c9010e15f48e880be95f701dc407881318292ac62be92f500c52a2636c86ed101e204c3ff8e8f01be18ac04180ed01ce35046bb8043010e29dc2198e85084606bc05f8881133e22a449681fd00be15f253bc80f10061c743898a3d9026321c64c8c93189e102463e4a1d8d561e843c68247111b0f641a04111864209a41b888eb1342223408849ed92d626744d442578d32095a4a1c15901051a661278089059a0cc4389876f0dd61e543c682ff25ce47cc289c62b1001095e29b86eb0e260b343b7824f01120cc436c881110261a6425a80250052144c0c286d924923b3c3c687950dda247c70484b90b9a12d40158025101e204c3f781af1286095c72a8047188220047738151098e186c49f899f112e3054099815f1bb22fa46d84943835e38242e687ef1d7e10cc4a18d8901a227b477385e90be207ca4f6c151098e080c66f861a8a271bac29b86d9049e022416683310d3212d401287130ede144c4a1c0e7018d144e3758089059a093c19886990a6e1b6425a8025005227b450e86eb049e1a6c04482cd0e261dbc19886990dda14dc36c84b9249212d40128029128628f40158a770bd217ec544843f086607a474b8eb70a2606647614a89901e200c3cf8795102632646498c4f081228aa53bc7950dda1b643cf86210c0a0784763825908663974535cc9304a2304a51ec5370db212e425a8025005227b43ca879f0cca14fc50e8a3d14cb18843024a3d901e07846c084331066326250ec80f166a28264238b5493db20444098a089287204440989ed128628260d78184923f2f3448f880093db1e7c3ca878d0cca14fc50488010c0a247c0ac89ec94132f3431389ed993a35a24a1c7950f1a250c4008bcd0bd238524a1c5cd0fde1ffc48f8e0d1c02385426485130bf638446dc8045028e186c49f899f112e2fa40c98d968d3314dc1278089059a0cc4389876f0db21bb43758811101e1e543c687ef13da01245048801123e287451e84c10a7a14ec4a18e0d1ad2385407386990106490c0d781ed027e365c6dc80fb0bae186c096893f14ab267c44b49438f2a1e344008a3d0a7614f426085371022203c06f894301ce1a3c6c849438f2a1e3440080490a6e204440788130fde020c921813f02b229544a18ddd1b163bbc6d9869901f607c47608433040622a4458899f12c6225c4e18be90256213c24e840518a5250e041813f0fde250a52ac811101e204c0d786990842378c0d98ec6947b247c02485371022203c40987ef1dce38242618151147a020c92181591b6237642eb861b127e267c44b8be9035e06cc0da869908423b1a51ec151098614dc408880f019a039c6c485431dd61a640d7894383fa22b44cc89430c39287637586ed0e260b343b7824f01120cc43ca878d13da2824400891f0f3e1fbc2e6860702b2020c06682fb01da039c50e8ee71c12130c0a8861b128626644568a2f859a1bac37687130ede093c0448331123e382410281fd086606bc9768ebe943b1ecc39386ab0d36200c260853d1b1635a469581510062186c4a1894113322684498888d0afe13fc28585091b1e1ab46c2896b092a26742de802b135235841208823022e0c8c6b64a098db2188429b880f17a2211c645849d192527b629b8a090c4227b2504c2cd1db6093c04483310e261dbc3d987270dda1aac34d86eb10061e7c3ca878d0fde200476e84c9123e381406f815114121734303861b02b2250c4a080831332268417d80ed126222346a7857f0062142427f850b0d5a3b2c770896b092a26742de802b135236b41208823022e0c8c7154a098a6e27b6408880f1625247e0b18b7c8a2711f43cf878d14110cc6389876f0f661c9c36c869b101e200c3cf87950e3a1e34026804b00a215ac19883a70a26) (q (ReplayFast.packedGroup 6 0x332617c828b0589314e3f08794971b1a6c531c9670d5d28ee88f906d069e444a50fc3250542232646f8803931623221cccae5100a1b8401d803d01120e643c786a50f4a200c6648b8d1522298c54a8c53143e1c9c3d98345068628ec1d3835d08020c2412887dd10460d546ae89a8971b1e5c3528d650f2a211c5c64d658f2e107c20e81e9255d35861288ada9993200c1cc86a515ca1b840448cc91ac23592664c7b50f2e20145488a630e4e0ec46298823134626cc47a8d4707d610243ca8a9e98a71e8c3c7803b007e23de32485c8900701940398399250a1a940378039007a200c54a88f7143e35c41e58a3b060227d41288e3b1a720a6c70b48f787321a944018a9500ca01cc9428071007600f418c8a3b0702094471f8d9b0642385a401c3990f2e1c6c57280891006211c6b4879518a600e401e83a7077235c447b4c5380ca01cc9428c5307361a947228d7104a228b247bc2c913d1200e1cc8ae50112211c3cb8071063201cc1c086e10d4a33243ca83b7073600ec01e8da31c3e0c84740439995ca1b8401d803d0112200c1cc8d6d108e2a445318a1f0d361d44143840914761b643ec8309152a0944360897512f2269c4c588f711ce49541aa83a706ba0cf26b6cd6d143e0f346b8c03b007a1ef48f34d6d908e0e6654683990db21b846b2cd65171b297c57e8b0715021a6c3a687dd04a20eb414392c912ff2e3436043999ad21f843ca87570db21b8401d803d18a628943de830d068a0f2c1cc872309be2b6c56a87270d3620143a687dd04a21b044ba89a712fe1c141418a0498a700ec01e8c53143135a601d803d146a314e3de8c5290072b946a788029ac320bc038831900e60e04032801504aa00ec01e841f108e298c51d8a950812094489f902906424452401c6d90dc201c40378089100633243f08d609993297c54f8afd160e0fd4182835f0d361d343ee825106aa23a4360890712f5200e0328073002a095436c807106320e0404488031aca297c20f8a9f160e0fd46644d658fc24abc3ca81e90839351e14391d4900701cc57286e100de022440183011a8e1f8495787570f2a1dbc1cd803b0072004400b81ad0c7a0e8c391854f0a2e13f26a3cd4715f93586957879503ba08426abc2a90e45354e17382de9a9f211c5464d4780de01cc180803d153e28541db82eb0456430488c84330736446a69bc5910cd218d2494c98b12512ab6393869b0f6a201401c803f150234dc1438307071e137c47a89b312ce268c35688230c9214042998aac9a83179c3d44d3795020a1c183838f0e9a495a34cc03b007a1a62625c22b18952a261158a889a670c5c3d44d2b90160a1c200838e943b0be450e4cc984a20d7c89f49eda5a227b2401c039007a200a64ec03b007a2fe263ec03b007a314e18683cd0689312e395869b0f6e0ed4182835f0d5e3106192896d92da262c46f4c15850a0eac9644bf986ee2bee1ec833c95131edc34d872b05d60a0c1da86af054229de4b5899d118d28be17c8a2e947b1b045c6838e945f00f401c8a1d87ba0b2a4f6c30506be0d524bbc7170edd24b646888fa923f47b43c442e38e9a1f74128926905c523b61158e1e9103018c5fc80a890070a2c1e882c88e3b1c7401c803d1dea035c7cc471d807200f438e47958eae20f238ec0d1019e3c8a166c22b2225095e34592ae849f166432a85c8822325dc4ce89268113022457281110112211c4078aec8223022401c803d007e093c38f871d02221db416282cd0a66192412b8ae48d330ddc1a14257940a1c9c01d803d0f421e3412b834306ee2a32166caa3059a2b92198c6210c010b36394803b007a00fc3d0879f0f1a17242e386490ffe0d0c50282578f661a6c4018a25077608ac41189ed0d5d07c64c5896c8223022401d8039007a00fc12787a10f3e1c74389878d0ede14bc54682f90b8e1ffc1a18aa3007200f401f8a25140a08ac7178e270a1234da044c6ed049e1bac3ca87130f1a1fbc04482cd0ede0cc448f81f104ae10a417c82ff25ce47cc09f88011be6056c0b08db91b2e287401980fb0222379a12bc2cd0f1a1e5437586ed0e261dbc12780890662247c0f88e0904ae1aac3f78699035e28f451788011be618ac04180cd05f603b40738a891a6635a418c8043010e02fc44288811332267c476892d0afa018402f8370945f1b64376880f10261ffc517808302b236e420f8a771bf92a264098b5b07d237e253bc80f1026481c6f58353183610246004a3d835e1e343ca86ed123e382436c880f108e28f42168df30ffe28bc04181591b72481c6f58353187d28f63c687950dda247c4078813261128be06680ed01ce30546998d69125a021c509c043133e220405f469983e21e343ca86eb0dda1c4c166876f049e0224198891f101e204c34c88471426108c6fe4a13901e204c44bc3ef18ed1a663c687950dd61c4c3b7891f101e4bb46fe8c991026313c2058b3483e3095c1278089059a0cc4389876f0dda1a6c3758699112e2a242228a3d03e206bc408880f145e039c041862714261a4c7754a2f835e362451781b903623bac6ec85ed020a04da0f8c445166a1114376880f14ee07c464c4a778db229da0f8c81301ce020c3138a13189e3bac0f884091d7d28f6375824f0d36022416687130ede0cc412b8699112e2a240a784450c1a1b643768811101e) (ReplayFast.packedGroup 6 0x22fe4cf88be8f13265c3c44985932a1e224c0c9930f111c164c3870490e72614382487193021c12031c87300c521ae438806290d321ac031485990d2018a007c859001d216e42d800e90af215c007485590aa003a47fc8ff120e26f441a477f8ce2102c1c88787100e0e4c381877f0dfa20d44a6c9b5134e253431d438f90160e3a1cbc80b072d0e464058390872b202c1ca4823900a208a41ac807106918de40486368c77202431d4633901218ca31ac8090c6918e640486388d5f1a6c35746b18d361ac26b0c0511ac135960288d64955b1ce45564a1d8d4e28724dfc04d137d314e4078c528f2b203c3ca49e98b0227a2472c73711c938163a292a4811320340444e01901e4a626fcc80d253937ce40792ae9bd7203c9434de784de1b1a6eec26d24953766406929e9bab01449244dc7809a4a522f5c8130bd536fe028922a9b7309b491e4db384e6490212cc04f04b10976027825c896f014425b44b580a212d2259c051096512e602884b8907f203c41f483d901e20f2420c80f108120ee407883a9087203c421425b809e096a120c03d0481191e40886469b6320448e34829901a20a2111c6a9044511ee353847a818f012c06340cb8096032a368c6a50da104de02681368273013409c413d809a04f209dc04d0275032602580c88187012c06140c58096031205bc039016d04d60268134847f00f411f4247807a091a121c03d0485091601e8244892b00fc24a43a590260e9235dc6a30d7520b6406882c905720344154827901a209a412c80d1049346e4028d1a97f320145fc49cb807a272a6d6c04f2509369e01f92309b2f47fc8e6485390a6003a6c8c92d05c9363e2608ab09b17030c04a80970e45362625b86a708ee1ea26c2c71b05220a3c3d48d7d8b42168c0164d77a26e455c1a7907e9ae335c486d844321a135c6222844722ad35b60d6808d016d35a63a486c09acb15346b0c4750969346e404880b18d9340e3a88679017a47c492682e485431cac11582a0999333f43388b5297f320244038d02945f28bc0288602971b1d343ea883495fb1a6c34e8d1a8a271eec2894aad85f61c72531ccd90ce633ba520c7e50f7613de310880085ab009427b82d4947b0a2c1e88189058d28d63108602945f1f94301860508ee12d2516c5970b8d28a666c866d19f9287626784d508f5286e0ad815910012866313860693d31d64275856c93c31eec2cc87a8939701ac00e824292ff41447bf853d209d25f67f391af0a7a46b2472c7590b021dba38ec7590b0e1dba1ccc377067901961cc803b007a2fe4032469993de10044f842558d3a1d343ee89e0849b282c4f789f10d3a1d343ee8251050e28f2032ca250dc22b5457280890732093434c871d18a6019400a807312fa095447286d9045600f46b0911492fb02245728399049a1a6438e808918a625f4537840914bd25f61158ae50e5e1ed41cc89cb13d12396200840f15011a665728399011209344e588050dc20fac4be86d90d3228a450d8a2d0d360a1c18488e5071d1a660448ae5073209344e5897d0db20fac40286e112fe02245728399049a272c4be869904561cbc3da83eb13d320145378d4711eb23d44d98b8c93cf145c91a46998db20fac12688050dc21a644bfca7315e6351c4bcc69d11cb09443ee874d12fd1a6636c83eb049a239434c87510fb21a6c4028a6f1a8e23ec4c58adb12f2278612886c091cb1b6412687e1255e1064393830507d620144f082871a8e23e44ce88e5145e282c4e382510fba1d342a092c713fe1a1c50049e1807200f450e89f0939700e401e83a7138a2d9450d83bb13e1271617c82ca92fb093438e8a250e5e0fac40286e10f6a28dc5278d470d3608ac47a89b314c5219e43388f48e3b00e401e8a1d14091a663708afd0db22ab4583424d849a1ef41868698849b0194039801504aa1b6401e803919921b841268c5314961c744be83bb146a28b42078251222a0a7c79e497d807600f450a89e91416103c1289115064640a238ec06500e6005412a8039007a271438e87d912fa28a451687510506103c34d8251222a3cf414d86c124ce0b7a4bec06500e6005412a803b007200f44be8af3081e094488a91431e7a40a414d83212272115489f497d8456103c4be471d807a28d457e8b0704561c724e2ca151416103c12889b1878e450a4bec03d078e4492126c06500e6005403882550db200f401c8cc9100a1b84037801300221fbc1f58417082a030c09a89e7049a1f644be8a050776272c5168751050609444d890691f5a3cd40df829d24b526c6141875105320a7c92d8f11037e3bda4bec6e115aa01cc00a806500e200f401c8cc904aa1b6420a8013026a2814512801100de019420a80c3007a08ac4be8d611ac925f620a803d13c21c7612883c72225093601e80391992105c20a89e7002601c40328135002201bc0618073002a09542148805007600bc00b803f00ea293c4e28a1913de273c52987270f661d441dd828304561f546b2824d12fa1d6452084b5017a3ecc7db8f831f723dcc2268449028212fc38e836f1f6125f61f5803d171a25f44d98dbb1ad626c40df883492fb1a6c5c689b312fa1c1426f83a30e45279e009807100ca04d4008806f018601cc00a8255007a28d457e8a5f13ce285458383bb045609446b2d11320d23eb422681b1217d)))) (q (q (ReplayFast.packedGroup 6 0x3547ce5021806600dc01a90208aef15dc02d857aa707058c108538182be0d129bfcd7d0c090b8614382e09c13132c704537d842a08b29bdc2b304812d6e073830093432d6c4d083ad076e2d628fec407050e47f49018392a6f3094452e537781ca03229bacc9f11314dce3ae8722a6e3104c9b7c75110694d961fb9364a6db0c14985536b81424da643d8890a6cf0c1c1d48390a6cb04a43ef936386be4d861828356a6bf0fec1419306a6bb0a2c1e883a4a6b704a41ab5359850e47329abc7c90f5134de3a88d36a6ab08ac3db86aea6a70c144c853518e060e5a9a7c69b13214d361d8899ca6970f1491a52c18f86209a958c41707924ac49608826a6931f3c4c853478f860f6c4135345880e38aa9a1c6f710454d0606b80a8a67f08ac192533d847a0d1299dc3cd0bd54ce60919238a66f139c3a9854aa66b1d6c368533384920d6298cc30908064c62998d1e90c6d4cbe9468722a65b02f427082e52657219438251c98f760f1c18691c8a55f20fc420879b255d47b63ae91eca61b1bfc31946258f6a1cbc98645a39482188431285a2a65306641d253278fc61b42992c7e50f794c8e3f586d0a6431d3c8f8531f8fc21ef298ec72d10453b3e3968ece8f7b1ef41bb8800a637055409a531992aa218c96989bb072e1bf48f8531784a20b7a988c7dd25a3094412a92d106a94c361dd8822a6171a743ee89908c4b01d43124e0d8ea63832984c7c90246171a8eec7c523b94b3614283b325994c1e05e875305c12406480888f02294c163c1896aa5774aec0fd52f986124b1a97ac4710b8d4bb618183a4a3cb1ef48f252e58e420b1a959c1290fbe4aca2a3c4e7017a1d4c2a352df86120e4296ec15b02752e362c88287171923864708788a58b13ac34852c384e2096a960c7070e1e2712958c78b0f2620f4957c71707494a9604c929f844200b294ec07b09294a663e481230b894a563e284cb09294a1e2e285c30f8a1252942c7030c7549f62cb85c4a4db058c1c452698912170292ec30d0681496e85d81b11fe9494e0ab8134a49308f439f86baa43f105c90f5241850a0c1c1ca523f87560a141c9523d8b92059426a862ca46b0a2c1d25231861a1ea2915c0950195487e14591d4a43b0a2c2f5520f851e0a4493a5205846a0b0a8f6c4b10acd47561e185ea9b6336c43869250a3a31f9c3ad883aa38f1d1405a8530a273241c49851378b32170288fc21b047d446e24b86d0a18311c425950518ca21664760849309ba18b40b085c8a09f048c18792c10b9124f649e89849f7306742e14fb78b2e17027ccc19701ed3e0e139924a9ee71cec3df88249ddb2fa42b546258fca1894040807f00f61eec2cb921909ae3bb279ac9b524f639aa18dc31b0d5d3c8e43189849e23024c0614eef8f7618a44004eed8b8e181c07e81349dd718343fa4ee7820a28be0ac81348b471f945178159026a168c01484b49dc709ec1c04ee19272253a76ececf0c6d1dfe20588ff0efd3b6e04980ca9da7165c249865f0b813b3e92788229d970f1c1d24ec18b32194424985c09d6f21544414ead8fc220ea753c73b25b13a863288e8f8b32191a745c0e9019139f63af8dea9ceb1d0473a4e798cc61d044154e758cc62092735c5910c96399e27186329cbb09ac1b74e5584ea091a728c4e70c65392e17b82f30105391e08281349c67138c31b486b90d6236417845a38c0618042d181349c5f1c9c4114e2b850e0e5a713c7e11c2b1d7c41d45df924e24e42ef4e1181ce0322706c28312d515a638a85689c1311c425b4d8f870a25d216cc2d912d5093634c824c9457201c5154d8b862a4b0a2a0c7530a8135a60248d8e910300c44404d4790164b7269bc80724b5217e204885e9a07202c902498d900a26325f4c04b1b150b5600c82d497871a7492e4b8d88064b7a4a9c80b12a51bce01e923e8de31bcc3784a5d881a340a171c69d05c5286606f92f893c31f6c96249c5901e4ac225dc0510975270e264857c93671a746b449a7900e2e324d0c3b91785267e40889e0933b202c6a3499b808a2fa24ccc69d14b9095e4078256932f1ce44e24995900e34da4c9c7e51431262e40592e48b9700d42e5498982b20e024c1c74524f925ce20092528003099c000496989b248d21c9c80b07251ab634d86ac8d7f1a7435f422f806a08ba118c035046108b601a822c890b00dc2424481806e1202241c0370905029601880a4814f00c405340a180620282051c031014502a601880a8825f0114097412d808a04b2098c045026104ae022812a822b00cc08a40bf808602fa129c04704a5045e0198116846700d411941138066044a250c0490941128e02484a2893f012424f44a580921292360c69d0d8125964d38968926726cc4b9400f9312003a487c989121d22ee4c488ba90f7262443d48d79312235a443c989110d246e4c489329233262448d48579332215a486c9991219226e4cc889a911f2664447490793322462474c90711d1238648388e09197241c46548a7920e229a49ec9651279248e4b28922914b2594452496b9316260a4b1c99d133523764ce88dc92bf26744b54905920a257a489c905122525264828948926b241449a491d920a2472481c963120523664b188d89187258c46148bd92c622f24c3c963138521564d0885492af26844ab490b9342242a429c99f10a5) (q (ReplayFast.packedGroup 6 0x1c0058884a7b34f4c9d0805105364ea495e90f5026243ec02f93e511224f629f2c05b00c221ec45d80a908fe08ba9d4c05f00c209cc13f90cd21ba08541908117275208b29edc5f102714f4e14d93db21ea131487c80e91f464f949e990f5098a43e425f90f7044a04c487d8061097a08bc10a90cd0d9a4f8c3e287670d754f969ed90f5098a43e40748fa3097e43dc09890fb097a1aac9e193e2a7a7021c02d93d2a7c701e437785870c4212e29f0c6cd04b14f7e36486eea7b70a6c9ed8005010e3e8c07490f927bb04c487d805f00b616e42d8901321fa044c285889110f602a29edc079053604c487d93a100be016c2dc9013014221e444793d9822e0c6419090dd27af1ffc1c353d5917a21f29e9c8b910f20282952c13121f6017c02d85b92026221605085f7a6d2044a098c05f00b6018425e84c90986131c87c90f721ea11c42fb905b026203a407780f51f463cac869808727a6125495286ab0d6e14dc2a890c721fe0a6c2ea81bf017e221444d88b9025a002c11753d3899243e409880e91f4603d486984c721ea130c87b8471097a160c25a93c38d9a4ed616890cc913f042c3d441318bee416c26390f5098643dc2388051099243e49d0805f00c212f46fd8dfd257a09cc13c827f04fa433486390dd21a608541a793b50a2a147c1688fa30aaa12cc25a85cd0d7a1b1412987231186025444f80c5035e04c29dac273219a09f48698471092a4efc9cfc5550bff0b447d145f7898e43d426190f708e2132487c84bd0bee43f428e84950bfe3e8c2aa93be8bff131c87a84c921f217dc87e851d254a14dc9cf85fea54b131c87a84c321ee11c425e93c08bff17fc44293a100b602fc36bc1af1c8d17fe26390f5098643dc23884bd099243e42fb90fd0a3a125435b90c70d5600fc02893a100c222e42ff86cd0dae4334041821501de03d41178f2b0536434a2ffc5f721fa131c87a84bd098643dc23884c921f2147424a86b30b7616ac01f80511bf637f47048dd51aca17fc2a987230f52041c95245f7898643dc02884c721ea132487c93a1097a4ed46ea85551f4617dc2c192bd04e609f49e190cc8bef132487c84c321ee131c87a84bd276a37542a98e090bfe17dc6b284710c9200fc028860d1bf637f424a87c50d6617143d4872301fa4a929e7c09900594ed626190f7099243e426390f50d9a433402893a1276a03a407a8fa327870b4486953b58dba4af29d1c5510bf612ca9d0c4bd274643ec26484c3098e43e487b90f508e24ed49d093cd0a3a4f3c0ac81550b8a1eec3b693c2a79f12f49d190fb098e43d426190f708e2132487c807727424f343628dfd1bf6145428f872300d201f482d93cf0db21db49e19243202603ec9d98fa327a3025406353cfa0b615442aa84b121fe3e8c0f981bf0baa2d129d0d3a321f6131c87a84bd098643dc6ea84c921f216049d190fb099243e426190f7098e43d425e8dd50aaa3e8c2a890ff0a6e38242e693b508e201dc034807d092a1b843b687c527860564921905b20264e842e253c3a1a6437423284430fe632529dad3a321f6131c87a84c321ee11c425e93b5279a165c70453b5a74643ec26390f50b5e4e8c87d84c721ea132487c93b520b61e4426190f7097a404c07d93b31f4615549e153b5a74643ec26390f5098643dc23884c921f2016c25e85f70212382486085370aaa3e8c09e81af276a4f363698494a7970c849dd53c9837e266c9e3c899278b327c08953c388e212cc2cb85c50a3a4f0624a93bf8da612d29dec00501454eee02f806104624ee608b93a9917a224a9d1c16721ba056c82d8623274643e426290f5098243dc70486cd219a0d3c9d4875d0d7a12f425785b70d92058480980fb00d201c403e805f00c237ec6fe86d3092a16a42d884eb0e6e1ea429887230442023c01683110486431c0898215111622fc12953b7869e085412953b589fe14847958883810e220a9d9d01300be016c27f85211e56021c089936901454e8e31593a902c2059c0ad807d2026437425e87590b021d9c3b690d308ca110c9d190f7097e43d42d885b721fa209464a93ad19324b6c41e88410d061bbc3cd86b70686431c1908bd517ae192c5ee53ad908a325a9d1d05b0aa215549d153a98c46059c86e815b20b612f49d490f9275a43d425f90f709721b34866834f0eda434c9d8c4650886304a9d7c11526ea04b29d6c4bd0c464ea487c93ab02c2188c9d490f90a423cac27f815b20b6404c07d807700be016c089889110f6028c0428087018e3e8a9d5c0770b194ea625e84c1098a43dc86090f4a74f087492553a5862200b29d1cfa303e643fc0df8b34a743017c02d81bf1336227444380bf273f021c0cb8f2a910702fc9cf88828bcf17a425c86d90c59029625e85371bf637f42608575099243dc87d80511baa11c425986c90b9a179c2f885e920b643fc29f8fa30b6e1ea401f805f00b63b6c049810b035e031c01680e701c6086c8698f2b218e0a6c05288791136266c2dc9012a73f3694051539d8116038c062539b84ea090a9ccc7c902460d041a2939784ee09029cac30506be0c929c9c0f127054af601f92bc9563132406f8ab0a723022c05b501da05e407414d8f08a71f2dec1dc8c74a71b1f2493a85c6a71719a467b53898fbe0c244c6538781a6034486a433382be0ccc1c5538581be) (ReplayFast.packedGroup 6 0x1eac6ae893906ae17841ae860d10012f0e24e8bc2a8170a141c751dd8e8a47728f1c41123c50cee19d85c2a813197c24985c30b921374a03c5970c5950160b2940381e60842a00c1230b914ffe16582c7046a0a3401653fd8b32195494c53fb892617229fcc25504a225ec474835aa7ef1bb49fac06501054fce36c84b8a7e31fec3fb87a8a7df0c841165373896e12cc91b9372a7db04e49f5c109020e1ea2006c00d000a14f405f849f1113247444453e983aa030a29ac7070e2a14ba296c5350e1a14b2589c0df162615e29f1c11527bb0dac9e9c8f111254f2e52a812b276706bc06153b18d66147c24a53a98d8a158c25a53a18d9217bc25b446984fe059c3ff8468a73f1c3c3908530a7231d9c3b08722a54b10fc102405d80c2017402c8d3d0c2915be39986ee8ad315a42b752098092011485950fb8eb6210a87bc07d0c5943d603b862ca19b134425c4ea189de3a826fdc78b0f32171254ec7070e2a14c24ecc65f0b8921d60b2862c8fc71c3439082c28af714642928722865b09a401a8045028a4ae2157c14d01f6175c09742338c5a1eec3f187a8826316a42db87a8814b016c02f93a1026243ec11990d3055e03d407380ed21f23e8c79584c1098a021c87b90f5014a16e42d8901321fa4a9428580a310f221d44478cf5022602fc07c80fb035e04dc82d42af8466434c15790f5098a1db487c42af8466434c9d0803f055e43e426090f704fa4862157c2330eda434a119c13121f608cc87b84bf21ea16c411990f7098243e41968f2b097e43d429080ef05ce04c487d93a1097a37ec6fe90fd0af625a42c687610ece15643918fa3011e02dc15790eb08c620ac40f843d153a4af41688273219915ee2bd823321ee130487c832d1e5612fc87a852101de04c487d93a1097a16e48099209092a1aac35b90c713b24af4139827f219a437410a93ca93b343fc026804b20b607cc7d185dd037e2762904c23321ee12fc87a813121f616e480984c121f20cb49c88f2a8af708cc87b84c121f20cb479584bf21ea03bc9d0857b009a4af411990f7098243e41968f2b097e43d4290813121f612f42dc90130dca4e7c24a457b846643dc26090f9065a3cac25f90f50a4203bc01c813121f64e8425e85b90b52404c30587eb273e125437280832412012c2bd539f846643dc26090f9065a3cac25f90f52723148407793a1003e009495e80b704f20a549d490c68dbf4b3c4c04233865a3cac25e86df21f2131487a82331baa1b342bd85ff81c6022c063457b8bfe4332234c30f070d08ce09890fb0dbe43e426290f50b72404c1968f2b00724e8425e823304fe1ffc90c862d01c64a947d142338dbe43e426290f5065a3cac09890fb21ba08cc31086d91c1108ce29b813121f6131487a85b9202611c49d0805f00c212f431685cd0be212c482d80fb0af6125435586b7218e0c8408a888b1122295445d846904663e8c14a889b81c64e422bdc13121f6131487a85b9202603ec02f805b097a13fc24986ef04e615ec8668931069e226c09746df865a3cac01c93a101de486413990cd273e0cb479593a1007203bc90c827f21ba09cc86682e7026243ec36f85f120b60d3c9d846df865a3cac9d0803901de486409890fb097a12e436f862c8b97023405b4469826243ec02f85cd0bd217c487f905b01f606fc096432d88d2172c863803d05ce4e8425e832d004e006c07c827901064ecc7d180e921f2131487a86b727ba0a5412053b3803612f401e93a104f2020c07c8029013a02e407b93d321ee12fc87a86b7276612529e9c59d202604c487d93a1097a37ec6fe92a504f2009c01484b70d9218b43fd86d50f520c4412153c981d2155406353b581f6044a952c13121f6017c2e685e90be243fc82d80fb27910cb62e590c7007a04c487d93a1097a09e419687c50b6e1f2487a89cb068e131404190cd21f203a42ff432d8b96431c13c8469202604c487d93a100be016c03084bd1bf637f495290f7097e43d42d486b7276a1ea410d824304820c64196832b052a045c87590dd112210d446b82f0a76b1fdc37787eb0c594a962e590c704f200f4173813121f64e8425e9219254a1fdc36485ef0dde12e4399871ca54b172c8638279274200f490c8469276a0c649e990f5098a43e40748fa3254a0b4492590cca7a7014413c9013007a04c487d805f00b637ec6fe85a90d6e11c43d4811704362244120802d10f60a5404280a0a76b172c8638279026243ec6fd8dfd276a43d42d486b70f524f0e10d8242a76b172c8638279274200f490c84692026131487c80e91f464a94121823f052a021c09890fb2742017c02d84bd014221e443a888f19ea044c07d905b0be204dc0d780bf0c5a14dc36a84b8a54b172c86382172769121635a824288d3172c863803d026243ec9d0805b097a16e42da90f521fa12fc262850d21ee43e413c921901d23e8c04380a310f224349e193e30d56121423485870969172e9f590f505364f4c952901327d209cc866821504fe437409890fb00b616d487e850d015221e445c85cb063a064487553eba54a404c09885b921f54fa601d813121f64e8490c90f7097e16e487a53e780be016c030822d117a224c43e93e5822a4f6600280a0a54b4f4c14d93a1275222149ec90f7097e43d495e804d0096416c7d180fb010e4a92442c05f00b6))) (q (ReplayFast.packedGroup 6 0x4dae23894ed213e552c78b8051007e12f46e68dcb092a16e435c90012aa2154c2aa854d1f161c8c043936b013255329b5c05f00b60a54144936b279d55462dc85b1097a1634aa7c0f303595536028805f00b637346e585370aa615542a687231f16086404393cf111633d405f81c305260e8c849554b88e212f4aa590990a42537aaa5c47100a200fc25e8dcd1b96132484d85b929be1adc13c93a127be04c410d8241015e00b29e7c11301f24f3aaa2c8ab1b4a016c0439545014155260158240aa8f12f423894deaa8b0b4483b829b20da377610b8ddcaa871d6427587370e454a566fd85c50b864a543034183830600b2288c72d09c6192c288490f86120d6c981838e8903243c24055418fd21e52918c813246154fe9148ce782ee05cc9384cd18e6e27a4665c0e717d12d2e3c8879910012d1e26684b49683332c5a38b410cce2d2a665ccd1199619bc6734cd18cea19ac668553d81a222b41fe8202aa770f846ec50f580f643d23bcc77b0ef21c12a9cc129187954de8f188a7137a47c2a9ac237044554ce93887bb08e21ea4189802caa63167c33f8646aa07074c323412b81f604aa29dc4c508d614eca81552f82824ed244fc521016d0436086889eaa5b142ca95c0872a4d54a60678f3ea3b71cf48ed5527819e028a156c2ad0e45544e29d9512aa4b00dc26292b8aa47133c0415521a7421ea2a68d2b9115e07f2165c4dd29a10b06160870f05954e36010801b0026009c9c653df89a2008400d8013004e1adc93a824306221f2491c87a90ff24f7aa68c16529a1547e35b86ee921f243c30a53d782ce4f5aa66c4a3299a120aa8ec4d1096d546e26e862ca78b18649e28940aa3314842c6551781b6142405155158fd21a1ca6555138982127aa88cb5516a621145a8550f84fe020a9e3c62f0d2104ae0a093c7025554360e6813aaa17021ca84c0cf017d541e26784b2aa0b03eca5855038bba127aa80c27924310e2e13f838aa9ff136431654fd8026006c04154fb84360c5aa7cc0110032020a19cc33906561ea2a7bc1e329c54f966d293e4a7a74f4c08b54f58a1a028aa79c4d901e61632a78c473092953be4c789750d8553b626c85510bd212ca497c931125e223c6d293bd022922e6030829b110a08bc45c88bb10f222440508005022553ae1958242a9d309fc37754e7996e33dc3258d08a9cb03bc29094df004a11cc05b82ad272135a61348035029e037c6b44091811e024439154e38bda4b72a70c033040a22ac4568c9f10da000c08954df8d6e1252a6ec53f037202faa6dc0df01aa3e7aa6cc81f0c9d535e0f28f10a8e71ce4a3954d58f8220a2a69c5970c15534601c80eb0105533e25f846b093e1204a66c90b122d532e3af8842a99315a42758567292e2a7273ec3a907de26722b1c6871cf915762ae85630e45531e0f1813aa7ab175c096451981de146404880b6814f029c9ea937ca98b01dc03f87370b19530e01584af04b1530626886cd1ac1337e0fe8cdf0c2952fe35a8346a97b056c2f68136a977044c6f78614a97304144df54b78b2e18843dd85c6a96b1634a59c7370a6552c60fe9245022552be2658561218147be07a91eea95b1d0c3c783e7104d3996a568e6508823a02a56c4370876397aa55c09324e1528e38d94a2a953313c20283f31825529e026810524e205b409a5493a926386c74083231b3d52960688d86a9470b24a4a82c6a943142406d80a8a93f0504095c0fb02555276191937ca9372244089549981c6525e04580c2a92b1a8c354939aa927524c6d1831d1b31524e18f83211c3d4e061c193810711524606b80df1aa14f9664f93e4a91f011c0218d6ea8e3133ca38548d92d623ec1ca548b80f201dc1c5548980fe02041c55487820607f2a42c3651779517635186a928b9520e8f588daa903059c1c5547f809201146e9547d8f2e1e8c35286a70c0e18142a884b4a8f713743775479818215b2a3bc7030c7151d635186a904f2090aa39c2fb0edd369e73a8da6a8e31a9435385e9096d27b63ee83f504aa09444f6546f8a3a51b62698494a8d7164498554578076515aa34c9b523ae0e42a33ce0f1d22110473b546584a23922a31c0ef0b1951863398b3ea8bf19e4663545d84ee090a519c82f173e28caa2dd45b1be2110c6f6545b888a111c72f545984fe0e02a2bc0ff011a49c2a2ac78f1049514e4aa92d3072151460bc81750059513e3348c6490df21bc30a544d9232251210fc21f062d4f6e0ad93da921f243c4a2544b84e2096273ac7c11ce95126189828f0749511e7c186d0a88b09e435d54438e8a0b22a0fc7e1283d510607980f508c550fe7ad912b05364592a1ec0ed01ea14baa1dc7370b1603ac298543981ca3c42a1bc76b0eca1c8aa1ac5910c7550ce20b8e00a8631bb404151ed89d616048f6542f89de191aa16c277048d50ae0f48694a8531a943f59356a84f171c29385c4a5831cd41e792c0a6af165c9ab4ecf9cd6192c76748e1845623824f0c69d13c150963dc8df8a84706f47d0542182ae04da927d24f0c71507e20b883ca83b056409d541b80ee04d2a0cc4b10fd618021a4c86d0691505e23e86aca74b0a2414693a4a3b71f148ed541584ea0c02a09c7571bd525be4b5898091c34e5418288e092471ab4288892312dd504613c8246a81f166ca06c4d709291dc63bb87710eea) (q (ReplayFast.packedGroup 6 0x1634a62907f09fe11044158467192a08149d686231156326425c89570fce37cc96d864d03d24f1a331c08f212a131484c84c721360584800816520b203bc25f909700be016c29b85510aaa427c7c5846903fa52c4454800514251496478808f212a131c84d84bf212e01442629099097a149494a8f8b01d216349f987670cc648ca94ac525032e3c5c0479095098e426c3ff84c521321db40c69059210e41fc221805f00b655141024525811e4254263909b0ffe421c262909911e21db483f84430ff612fc84b805f00b612f484e88290a4a3c5c286929501e603a482c8f8b2a56040c1025295a96a1b646b2452580a203bca3193f30a4a48ce31393f691e3023c84a84c721361ffc84384bf212e131484c805f00b614dc2a88555213e3e2c4789059088a06e410188a919ea02fc00280871e2e063ca58900091e323c40c6909c91e3023c84a84c5213212fc84b81870aaa3e2c2a8909f1c4e14dc02d88f12466062478b850d110548ce338866b296e33c2478c08f212a131484c84bf212e15547c581891e2e1434326952b10f721ec4ad45e78aa2179a462c44705e11d862ac8e8a8d67111410245198e0e1c5c161408f811e425c26090990986426c25e86b30a2a53c435586b720da16e4800876d20fe1f8c94a85191e2d1ace047909709824264261909b00be01842dc85a92002231483686b304fe09cc13e908720ee41fc190821527be3c5c046854d052a4ee49be46b3811e425c261909b0b5216e480088c520da130484c805f00b601846e68dcb11e21aac359876d0ec21b4c83f872301324a5478b854d052a48cc0c4907720b20854223822f040a22f4458529580be016c45c48f1811e425c261909b0b5216e480088c520da130484c805f00c24a543f7862b0ffe421c1908117112623c41b88429088610b4222907f2126416407a81d104214bf600f8494a52b12f404790970982426402f805b00c237346e586ef0eda1d543b3907f0e46026494a854d03120a5497e9058a6d70bc494fc8d7115d4a560479097098242643b6907f20da130c84d85b920023c5c14d888527ce0c64190908711ab059c1c348c5811e425c260909900be016c03084bd1b9a372ca7286b704f23c5c46286ef0eda1d543b3907f0e4608641208243052a0c649f288d505e210a4223844320b249b484348c58986426c260909904f2017c02d80611b9a372c3f787ff27e2421c10d93c304820c6414a93e511d60dc4221887e913f059407992bc90ff1db483f4641814621fc482864c8a9b03bc44f410b84fa47ba047c08f08e2014401f84bd1b9a372c085900101fe16e42a993b10c8216bc2a6802d0d73026caa6454d88e212f424a87c5011e4ec42a98dcd1b96008c35c87a904421c8c2a690c109fa191430246b9897a154c6e68dcb0d924a546b288c520ed190625e8471011e372c6e693b10aa603fc028803f0a2a1c8c04c802d044216fc2d787a90d92160425a4469835e06e47c585550191042e085810f0c823c5c04786b920da11c4028803f097a37346e5855308d24ec43918099005a084c94f851d0eda41fc14d93e70642421caa7827f257a058c0d6529f8c82373425e8471011e154c6e593b10e4600fc0288099005a087483b8221092a1f1494a87a90b2e551a94ac4bd0d9212d43b6855520fe1b161688f8a8c83023c23884bd0a2a153404d90c12aa213f42cb8641252911a625e8471011e154c0858f17007e37346e5802708d213fc94f85150a3e1c8a2a9c6c50aa612d294fc05100be4f3c448887b2a563e2c074855527a111a60858f17011e1ae4836847100be016c25e84950d561db445c907e8217023c2388051007e017c02d84bd1b9a372c04680ef0a4202dc24a818f03121cfc8009059277e154c2a885550a9a427c7c5872303720a24a5880f90059023e35c906d08e2014401f84bd1b9a372c84c84c921364e8404784950b7204c4355900102164a7c78b808d08d200b294fcdcd2132132484d8471097a4e846e5808f0262042c2d8909d0b72400424a86b30d561ae48368051007e017c02d850b08d222e4016907f0136024c04c827d179a3e2c391905929821b1484f85e91c1111a6109846927760c84843408f88e212f484c84c9213616dc9d0803f1b9a372c9b5851b0a5204c408680512752552c047929eaa971c8c9b986c50bd227a425a55478da638229b5d0990992426c2d8936aa75301449d48723044202540165527861e00b2a60c53f0372220a9b5c6b9273e3c5c27f90990992426c836847100a212f46e68dcb0b72400439b853126e613aca6086230bd241dc84f821526d609fc13e908720fe0c849efc29b27cd4dae78b92bd26d63e2c04395270a7e21fc49a8576a6d703940d646b988e2014401f84bd1b9a372caa586b92132132484d94df0d6e09e49d081310b7216c410d93df153a4e7c12092790e8a1c8a35cd5470b02551c25e8dd526d611c435c8dcd1b961454249847100a200fc13c86c50e460864016824302364f7a9b5c4bd08e21ae46e68dcb0046554c6ea936b051a551c28a86c50e451ae628f86b909294dae25e90c11baa165c3f595550c0a4dac249955784f20902aaad555097a43042cb84712a8e53b428e84930b8a1f241225555897a43046ea87eb0b2e37346e585bf0f52551c19784932821554e6e68dcb0aa61534aa6c0990e45) (ReplayFast.packedGroup 6 0x348c0fe55b7a48a07f2ad2c69d2b4956d623e84df013a14ca699c029005634ca932d26504a956ce4058309182a1f7c48f55b18e561ab2ad7c3ed25bd56b634e874b12d509b6136833cab57167c3d44f4f8056122ca224f4d9e9e141c7a655a991f218e4ad3c6ff132156963ed8990ab470b7cad0d2670d81553e187954ea12304a4848559f925a4c1aacec80b129e25544c892d30e020e5aaa7c2892a9d566e38687210591566601e80390581565e05980ad018556562758530ab2700a40c25591821a061299ec7c72679238634d88e09ea746242848f52a4431cdc91053538fa64d4aac7c07d00ee0c02ac6c0ed016d562e398896aab1309ec1804fa7a0c606fc7d355879f4241640df90f288e711cc27e55859f5241940df910eab07560c84f81b91f15560e0da81b11fb55136a2690e920ae06fc7cf544da89a42440dc8f88ab0302d40d64f719ff240640df8f70a43b0f2c90e557389ce18ea7c3c1b91f0d311603c807707112ff6ab98bfd06be3112ab9c3652ae5146e28d85290e4555fe1828f22aafb09ec1c4557b835a03b46b65259a4b218e2776c7170e361c847765579a88e1c5423d5577809a012c0f955758a5a14c401f9278aae70d9c5df557187120d0aa22c6bb288a08fa361d2cf0d8555be17c956d8e721dbaab5c28706120944ab4c35505be559e46888e6a40b0a2490240c1818215a2ab2c0fd026d558ea0e813b02aa0d02ab0c75305d60a0c995555f8612164448f92deaabb1c9c3d986aeaab75144aacc5a509f2191aaaac4ef016a554e3a28532aaa300b40289486aa9f08d4111554d884a05bc20f554b850e26d48eb8396a657139c9959306aa8b1ce414582c2aa7b1cd43ca878b104d5236405948caa6f0ed417582830541549e3f0883ca887134425952978e7213d494b539b8e8a510c9cd82c69dbb138c3258edcaa43201c3a88287081225ac47d8951072e1e1c31c540b860e0ebca0548f58f6e23d2996c753265953be34e94eea9c30524a7053f78dd64fda119c6a5046528ae34e8a2a9b171e9c6c54481898e1202a8fc1b72a79539626c94e4aa0b050ca8253c5829a4f12053c261014d52c60a494b0a7c7052c9f154098f8a5022a7ac4d327992ac60a88ab09b0b204c6c24d8980a2362242fc75110bd11fe261847ea9d719dca9b544fa89e31a2006c0d50019478e33b91e2a7f31f749fc505189a616323bfc7c520a11bce338877e84db09b437954bb861252eaa43c75b290d4f6639a93d8a3df05648f748f1829623c2a6ec0d529b91b1e13986c6a7ab051c9ea549d84c25272a6fc1490225220e0678882a7df09a49f753ad90924eb298cc6712631270e07089c2a7531f9c9d4523384f248ca442c4d11109179e13c85e6a763136c9d8455389a2154aa62c27909094e360b294fe8237046c9c654c184ee53aa9ebc27f27ad528e26b94dea7c309cc9f0537d84c24df29e8c709294527863a589e0a74713349d1537b84ea4dea9c3c0d5270d4e160709384a64319e49904ec18f8a3b024d9c7d51365266e0a0899a93331f544cc42578fd2095a4b9c80b12e5492607393d0a1f71f9c87d50c18f8e49226b2c4cb21811c2e2668d6481131c2c0444dd5899637526dcc03d1b7152ee1428405071d521e3f39446a89b06c40da8fd2a7e70c44a93524da49a4c1a9f8c17324f14f7e0a694ba8a8f19bc2a353d987ce20aa9e7c7e11be54f1e3368636a77f105c4e253bba3d220d29dcc3e11bf14ea634590faa5d309ec97453a1892a009405b461784ea08fa309c61300be185a94ac4cd0aa212e2919c4d72a3d47be1c387e50271425e2d785bf0f5142560ef8f109e2f513430a4dcd808a051c4364a13842a08ba45cc6890c05221636684b490ff03a42ac86c583ce0322331c70d0ad9179e35b82428a4b054c436447f8ba2186a234c0e71e21023e0479095097e425c02884c72136131484c84bd0bce11a4800803b032605843b6907f0a4a020c23f82730aaa1b1483b4525811e425425f9097098e426c29284bd08d240040b0862d0bd2427c2f38f170326427428684c52132017c02d80f301d241647c581b9290e54aa23fc051010652d436e8d6488d314940479095097e425c02884c72136131484c805f00b612f46e68dcb08fe00f413c8663115611a4316921923de165c2f485ef01e603a483f909f20b23e2c0dc81fb085211048438339291511a60479095098e426c02f805b02ce0594843905908d21ad622281fa8cc7179c78b805f00b6369464f866302260a549ec4469811e4254263909b02ca416431180770bce12fc84b84c5213212f40d78469213e15446df858d296a19443484663811e425423f82790bce3c5c263909b097e425c02f805b097a37346e58da5193e044c08b8005063253d4a08823f213a1ad4015821b0b4e548223fc5e71e2e023c84a84c72136131484c906d08fe059c84383210eda41fc14d888527cd11fe0479095098a426443f85e71e2e1494047909500be016c030829b117222149f3847f06320c84054908710fa0e2c46c842905e1179e0479095098e426c25f9097098a426402f805b097a00e407786630bce486484f827904fe41b4843818f200223c464f88ab0312416423481fc91e30c8408b4663811e42542629099032e42740778525098e426c25f909700be016c25e816702ca421c82c86630eda))))) (q (q (q (ReplayFast.packedGroup 6 0x2b94b3f883519b21d1c3a4956f1a1e1614968532395ca1014184880b050a1cc41cb88fb12d61d2468786db25a31b740414999ad122114237820916a6101418489730caa16643e987ef25a64b444de836126422fc466c93fd0f92048cb06923c895f13542e4446f908a5a24417846f080a1f4c184838d095e2d4cb38835d26460a1c32f87511332101418492d1072d4c8e1c6882f2ce20d745a98cbd2d2a33f466484e3263218ec3c1859119de5a4c202830910160a14398968f2c7223ec47c8cd912d635743ac874906aa343c1249322ad2b0e34417967106ba2d4c20283090caa4b44b479693974e4c16213960ea5a323e49698d5d137a0d5c990812919b2477c67744af908a5a2420287d3061212bc143875102e2266667e883193320e5a257c8452d1211bc20287d3061232f425786490caa33f4271883105f2119c1ae92d11a1e1b4c684869b0e525482418c309080a12bc3249689108a195467e8cbd09c62e9c142873110160e5c47d88fd10c618dc31c8831260912be4229689105e596423787d302e233f4b4a960f03d20be4233827f06ba583c572840506125a4c3ac8aad2ade1614921808325a2059c68794d70b861b4ca7a94f1095e15c2b4ad689108a32f40b88cfd09c610141848ba7050a1cc4b4788fb259e5a24422880b0ea209544b58d0f0d361b4c6845693880a3364b3f9691936a475c4b9568f850a0e5a8f4d67f0cda47a24ccc8fb25a65a1496789bd19de59fc41a8cd90cca2662b46c47d0b915a2e98c8636ad1311bc6ec51ed9baa181a237d2d908de0f649d649998b0213ac3ac91ed0ace343c24b8998ad0f34243698d0ead0b4b4c4de88fd10c6164433488350df618eab41c60511eb1fac6ea446f908a212496c8c97108a4b6423783dd174d176e5a9812919dd11be42292d9074e10143e98309101652ec47d88f925a64b3c46e8d5d12c626f45f883610f6223d419383571a1203ec0a0952f11161b4c48a8a550fea343cb4187492616266441a85db08de130c24f5683acfa4c8409652d98e6a4b62b40c4b10c1523d6115872b11e94c8e2589322acff1d3c3368834acfb1d3c3398834acf701e403b8386856b0a9c15a8722acf3219c1515677a48e119ab3ac69d0dbe0952b39d2cf04a959c621384609aff02f46bf44f1815a13c4298564380ee590ab37c155027159b605e86791fcd4d861b09360acd70a2c180566989ea191ab33c287259559968f5899cabdb1d6466855a98fd657b28f0c75723c151de18488092c5a56a4a3b5663915207fab30c2f925461c5c8f0565f820e04f2aaac3dd23c25552b2ec4db28c54b2e965838eac731d3c99096391371596e1d992cd25974b2c411565995e2595e4228ae8a3c31ce417c956f09b60f7405a858b2c92265c8f08466aaab0be432c80b5254655544cb96558512179ab29c8dd0649594605e8548ac9f4d2c3cd8794a65b103434e932cac9b23942c084690ad5592e17c8e04ac930dd41b992e70106162c3b74e399c720d52b12c22b2241196e32d9624ac8f09fc1c3564584a223e46ae8354ac8704cc10595f6a61b103c60542019352268c4c8894b261907fe0ff8057040124ee9f5813c8d871b0c49d563dac7a31d29a1d1d710ba4d0c1c7497992f225ca9bcc28326f159069ce887f0a6158fe26d858cac2f0a1cb0b532d84a24cb2b1ec84518ed58ee3ac876ea8ef51dc1cb563990160a14ac5c4e12b1558de3f584b1283252e43055267a4ce0b92b1ac27304b558ce38186ff123e0e5ab18c75f2c5f1a34420562d88060c24ace562b8ac6321ab14c407133929de53b82a08e830b9c1ae84648caf1d0432b5483860e0a14115839529060ca2b13c17b189d20ae1f087c31bf11d0e3a1882aac3f1cacb0f562587c25352b11c8f5072958864c8894f0c65587ea05822b11e9569e40593452b3a23e4ad3863aac3b1f0c1f28826ac374664875961983723f52b0bc75309c24a02b0ac4e72b81584e5d483bb17e5584641e883f0ebe1a42b07c3dd05f2118ab06c18d23bd582e38b82c6ac13122c23d56078e720b1ab02c669168954c62779530ac071964aaa5601835a02340c25359880e4d62affc7e90f5157168eb95c5070957f633f9412a62f0a0c1759316abf754c438a95e4abf300f401d8344aacb0554ab255ed8962511a9afc2eb26bd49fe34e874d04a249faa30c67719c14e3eaf6938e8caf195c416545fa8be19dca30545fa8be2d128f4d1e91ca148962c59224abe357c4afc86790ce23332afcccff0cde336aafbc1f32beb024c06355f3abe62fc41da8ba6abe70edc1dc8b62abe32d545a4866d167d57be21493ad1096345a668ccd111c957b61d683ab174d57ae3418e14abd31a2c41f55e780560a4aaf2c67f1bd54d9e1f89366a5271fa43459292abc70fc41c955958e6e1604aca55e19fca42940d890fcabbf1604275852eabbb139c1f8866f1a8d576e2c084eb238d57661f1828b2a7e260c11a93f0abaf1cb465b55d5ab3614caae9c16504214c3e42a8141261d574634690faa90b00fc01e86baa1db0d9ca424f299e5243bc28490ecab9f13bc29853498d3a4d22ae6c79f0f46550aae5c88f126157260b78424ab8f4fcc3d455c58e021e141c745d38ba62642ae1c30526b71f7c9ad55c18ea625aaadfc35f064d56f602780510da156ee04082589cc339842bc55b9817e) (q (ReplayFast.packedGroup 6 0xf2c90e865d1052345420b953f19761f249ec96bd02465ab468983451a0e1cb43d98225046a08ec3589277071211f40b385c691ef48744148d1508362d441e7817b19f619946f596ee90530f3c570873907962b7c32e817b19f648741f5830d0f920a2c409816f02ee05cca9f8b5124e219c44148cd7265e08d4b4a91e6905332ec67d84e30f9214dc3a784fd08e611e43d487cb106a26d493d812311ee18da1e7c739079648743ab87550eb234546868cd702f605bc67d942b16a23b6caf883cf017a325417c9205187609741288fc08cbb1ce45708adf2bb10f3e3a487d516a219c43e483ff11fe20d463989b524f656ac1e788290c9218dc271865d197556ae41795ee91ff1d243ea86f307560eb45d293d91a251d0e40895aa87bf0f7c3a1477d8f0e1df420488ff1c555c5e205867910695c5618488050f124b4c1c79713880230eab88c7c9007a00ec1a154798b0651e2ab8c7c900e600f401d80712ae15a8e27596a2a45b48b412d570d90165c32b87c3fb2ac1340e1848d02abab1d14aea5709ae1218eab86c66f2e17139cb7888fb12a24d143c3863aae13255445381caae0f1d54a23570589a212d2b0bc80b2c2d5c0e10c8292a6ef073c9bb57018eb2159a5e8c15101be2f42b7fcb7d0af94ade256856686d7053c10292b706d55bf6aca88e52bb603b494856fba36a06dc7fb56f9832e14aa8a4c40707253f668b18fd905a24522b7bc17b19f55bd61418384ade71b4437756f1850e5852b77c66b19d95676ace863aaddb105c3ca56eb9252151ab74c56b19962392b73c7d91069146639c85190edd23be45d88ee8d871b0c2f15255900e0c2448f9254adcb31cc4b98c3aadc757ac67d56e1825233b2681c1291a055b7e3358e6aadbb1a3470a56db8ed21c8ab6cc4190f294eeeac792d6932b19a49dd8994adaf1eec40046598cb2477ab6ac4cf096d5b4e27a86830c8d580e2449602ada30f7417c92a2ad930be4b03419f8b82067c2e352ff8e724bfaac8c6b92b2155de9b4952eaa2f024c0c2550f89b6543a9e0c41918a51ee63dc93b8a74f1ccc27584930b02197c29551ad84420c5a763c4192a29299625585688a97165c532433584de4e9a199c9290a950aa62238433087e111421491692302466419a81af055201ec06680ed01ea039c7af91af1fce021c0c8904d029207f445488ab19ea369405f952b2a2e14dc4be84ff235611c49e042a9835e09ec3b691af01be0ccc8d9815103fa22ac64f8191209a045c18c838102b20aa2199c1f52aee09ec763904d066618a49214ec782ce46bc06f81f52aee06bc13d814903fa22a467a8ec7235a1374a7c80c6a35b55dc0d78fe703e646b44be84cf0be2020c00b84b2a35b02fc04396d106013b1e457891b115233d40b391af035e09ec29b8ec71fce15a405f84cf010e020c01c8f5e9d8f14dc66791ab098a15f219ac4290866111c8b483352b1e10cc2239169087e46642229181066a5b244238159214e3b1c76282b907ce2d4c0d891ad1fcd5b4615b8f5ea35b039c665875901910cd62198429088a460421f9199088e45a413d8191209a05247638ec51dc60c641f1833507125b3c85380fb022a327c45596d1235a07f2b68c0cd06015b3e09d81350fca4faaaf7d5ef1a26211c68a56cd8e6a5b2e3dc8824a35b06c42348fe6999f135401f804b01ce4ba2154c1f503e606bc85380fb027e01dc7638ec52bee0c0439c82b7055215747af91ad01ae333c9ea56c9886611148c08159214e111c8b48e0108d23f9c0d88b54ad8f11f42e156c587aa3762b61c4eb0b0214aab60cea10d461dfc2f28ec09b1f363c12a4ca384a2328ab29c625077608acb2989a8ad7f57249ae56bd879a048c92ec7c924b95aee2c886671ca1505e39584eb0b02505a19dd1db09260ceab5cc47d2d6f043c2e456b58cce3b3ab59c46f19324b64af753a587c6048c86096ad267a12349d256b189c625aa1f2c3e51bb13d3e39e8f4ea4432044910400d89820032b3ec7d72cf9577e39b95dea6ab1cac9aa54c184365302827c793209d54ce0289532ad5f0dccb5056ad8e7e0f8c09190c1047a0b2499e848d01564fca620c72b26aa08ac62053d98cc24f62b55d5f701ce07cab22c3092c8a34aa985c1670711495e14392571a5521c69858870ad5310643428e00925724ac47e56a78f1637cab52c4d90b19555617c95548e03253c4aa899125a61c041ca559f850e567c69556a38b02159ab50c2790679596e397965a87c30f8473c569f875e2ecab4ec21d04b95a6e3ab956ead3309d423347c38f860f6c41454858e765212aaad2a30e2e5552b30c3d92cc11f8e1ee82370fc55a5e8f58972a4cf09449338254a75310649d455e98fd21064af45477880651da695c3091a554ebe07d93aead031facb405695831e566ab49c47109294d468eb927b26a15a46447952ead1f1d642b547c78f8e048c24994090b92170c0b387a70681505ea0b852aad134a7c0fd532f8eb24cbab38c48f09ba170a9a8d3510c7558e634d872925a14c8e24a85c8a5a3202c3a8828712d526663d7830906c208aca0583af1063594c47c46538ca65352237c849108a5a2464b9689108a10143e98309133233f423782870ea220c2237d689108a11bc1048b53133233f498c8cc9041a083c4179659080a1f4c65e84e30c761e0c9918ba72d22) (ReplayFast.packedGroup 6 0x31cc40587e90b2e1ea41878c3b1a5623ecb0a896b19ae1d1c3a695a91a1935fe396809f18e632541d6864b1046268c8f58d7ea71320a4431809f18e65aec66b88f7271230eaa9ecae115be4e929e3d3c716a2192c41488632802335cb5d95e919d9500620c9630a78f138c414886327b2344c3258e15adbe18dc67686650cde1fa470a8cd6a77f197caed538195c22b7cb305149850e4522937c6a50d461bba8b3cc3b05f21ed404f8c7307624d3447d92d3259e26bc4de916724de208c3258cbaa563027c63983b10f6a4d3447d92cf25a630ec8b389af104607c41ee87572ade136c12a8d0d0fce1b4c68386af044a265c05a8cbb28c6192cb715167a2ce0954686526f8fb259fc4728cd6a4c319dc66b91df19d9459e3938deaa25b26ac0f893549eef0ecca5d4d7f9afe5c4c1c94d7f813e0a1c6394d778e521ecc47fc64b104520a647e809f2dc92086368847528850e163a9809f18e60a1c3ef830909ce1644405869d093a094493094ef12ea1eac93d91d7070a5aec695864910420e9c41448f787d658c216fc4011a56094449682de873b0e74418c09f2e2631ca1cec39d2a7a344a1cec39d013e31cc5f783b122864b6cb1a4595860e4d341d887b510610e7661d8251277d0b6632f96fc813f027cb7b426da00206c47bb409f8b2a0f5468983cd17de1ed41d382d9174a1cbc47b8d1504da05bc5a888ff1dba32ec1ce8adf15c205cc0bb9271013e3254404926f1026550c66b8edb1afe558247fc8ff0fd25bba2cac2d9174a09b447b8d15013e54f4689872f24de32542ca8e9502de2d440b9880905d655848ae8cd72b1e11a4a8a92d7026e24be7ea90eb06c706c48494271867e09c49c042978f920d141a0827724d909b616c8ba5013e325447b8d1505d630ec1d0839b02de2d440b9926f0b2a4b646898297031a06240c38363270608440ab958f1aee455c136835f17dd0d8e39782eb1012033462280f101e6398c8ab91631e7e40bc8b0956106be0d8c325892f0aed0a5e5d28c9505d62d4414b912d1e2211a46228d70a25b44b451781352b1e35c2896c4451e9e3114ac4907f03623f0a7a7cfc90362421a14bcba5192a0bac61d8b5121a2563c2348135052d165616c8ba5076a0ee45f792c11a250a5e7d0958720b202f40948cd70d0e33b204fc09f197623dc68a92b11a26105c5708adf02e605dc1e39449005a49e42ca82970cbe0274a24926f05b22e948cb83bb053e0a745f7912d22ce4cec13a82410e1e122c2994595a8920b645708adf0c9249d424485950b92048c7a7953e8b2b1f243e2953e852f05bc5a883c702e64ac4689841724de0b645d28595278e0eec5f7830d0cbe3d740c4818f2b2e43f41a08fe506ea0a5a9e3d197032e3d5a2cac4170f161e5204fc8f71a2a4ac4689841724de0b6427f864b02de05cc0bb8b51013e4f1c0c48197016e226c87e80771fca0a5e0d881352149027e47b8d15082e4ac4689864b078e138c404926f05b22e9404f919707762fbc3e4933b052e1c5c3cc883c813f0b645d2809f11ee345420b92b11a26192c1e3944915be2b840bb84e308522024937818d032649d42ca83bb052e1f245f74595a1d640fc0a482051156327c08b81130c4a1654927429785b22e94397926f07760a5c14e8bef061a485c61d927f1a194f1e20b83c728924ac4689926f05b22e945708adf1eae0eec93a8bef0f920c3490b825d187634341288f3c91ef23dc33893c6934b0a0c175927e91ef05bc5a888f70c9230ec3a891f1136a49ec31b84e30cbe32ea47bd6c511ee0b645d28d130e5e2b7c570817302ee49c40b78b511012204ca0083a3074226945f787c918761f64141875126e226e409183452c9e08e4683869b2c2a25ac66b84e32a8632eab27c1230f9200b493a93992b5712342e449a585b22e94689872f16a220bc317881307761ed476e8cbb2a86335c34a8edb134923de41783c711ed500616c8ba52d8a344c397817702e62b8456f9449005a50043c9830d17de54fc1dd87b51e9e3b7465d540195c22b7c0b98177289200b416c83a50e1e56ac93a87c5091a5004a2255aba8925b1416c8d13273254fe683944924de0b645d28bef048a0eec1159124a8d71d2c93053c782de2d429dfd2db1a194a6e2c88990a4df05bc5a883d3881a30ea1e7c4e7278d0b6616c8d07079e344c1e991f49cf31d5c9df43cf98760f3c68a8e791a1a5bdc3ec816f16a219c49b88fc1ace626e273cc2d91bd71b4c68343cf9bd60f4461d82d91a0e1cfc1e78bef051632541c183b706be1b4c61d8d0d04a248b489e46b18fd21f9c676946b1a190b661e8816f16a25bdc61d86b11a2a1f6416c8cbb09c619c49b889b524f64f64689864b0c6d1ac63588deb882e593a47fc6650cde532c66b46b18d62376468946b1992a05bc5a883cf17de0b6465d87290f6e0edc0bd8cfb1dba0b7633294132ddd0b661e78bef0f6e1aac34d828b02f6260c70280b519f60894a4a834727362024a24816f11fe345420b8c3b070611a464a835f1cf2344c39383b70d624e547e4913d09be237c16e82d891ff23fc94d8d1291ff592c4238c9491ef57bc64a46b18eae49ba32ec08d00590f3e1e587c90e720f3c32e8cbb02f633ec35886490c9620a64168d128d630f3c32e817b19f623dc65d84e30c6e25440f883cf15be1ce4570830d0516))) (q (ReplayFast.packedGroup 6 0x1f743a684012ad55c5603f808107115c4e03f80810701553613d87190f461c243c785310b8a03b4921546f8d461a9ca37544b8d4a1aa4a254a6194c2094458441a5904e0694412546582fa05fc9384ca388022f4a3e7cca3183509663e786a50d5209fc12c954d28ca0ddca3a87a50d461a946888d0b187e2fcc1288e491c2e10041158c7726962ea2a32d54d0d4a1aa413f825928c95c2e62b840118355536aa687cf06ba1c6c35187090f1e0ddc227844928ea209c1618d0b187e2fcc68b8ba9060a1edc1dd8c40ad5b1a9468854659932344461f83f528c91f3e35286a304fe4e04377807f07125ab41ae87110e361e94384956f0ede0b9c22783a5013e2ea46888c77187e1f3c18482850e9a09442009568a7731e3c9dc570591960a92b7ec199104d5bde26e96e4adeb1c44384876f28b65bbe13f9380adcb09f493756e38d461aa4a5556e19a92142c76656ad8e221c2422a876e97672da45d98bfe96d32da41dd83b317a55a1635186a504fe5a12b4acd451d361424752568589ae1bbab30cd4b1a2d593e079876e942f285c50a8ce6ab2f10fcacb5639ab2e37dab18c4dd24dd36b61378dacac2f01e403e8210abbb01ec03c926e9ab339dc71a829b1ab1571e134826b1c3156e623e85c6ab531c44384876e873b139c1ce5597888a3a02ab9c3d708cd558613580dd05e1552e2908494a5e71a8c354803d04ea4bcc1204d1f8d4a1a9c2f884b683af03c40eb48ed877623b253aca7515412ece68f822b176554fe3ed86c0911b1e943c7888caa7b00d41348348815b1c6438480ac964b0c7459255238d521a9ca284325860e0ec41925521834614aaa80c2731b59399635286a72e0937c67328df71be210d46f642b18d461aa415894ab84ea09020ebc1d704210a8618387b7050a08ac15088c9064951e63d1878f28d713542e2542f800a537aa0bc105295544a618f832122514f1e1828354a75357bc64c5389a75a027a9c0c4db24dd4c6e0a481faa5f303c4ac452eb89b24baa331c7070cc54afe424884716154ac63759430a4d7470c7fb853d238149862cf942e9d6f1fa42cf8eb691ef13d447b525180d201b49e7862d0fd2165c75b52038eb2014402584eb257d2f0e2c88bc2a3f71d6c3f395bca2cf1cbcb7a4ec7807a540275bc04d00a2182a72dceb7017d3856425809e9bd7102caa5937089d313a431d450f8a1e14144b54d7f810e56e268ac34f04a5344e07e931a9a1b0144a914d078ea60c241f687df04a20b744ba897b23ae21944748d2b24d6498a67dd2c72ace0b92676d2030389335e0ac94c6997705942e148679cfa219ca9b4c958cbe06b2639c6a904ba396a61dc74d05bd2fbe3eb9684974b252c3c18e5096a3100c97c492d8b321954b6948f78ebe15c237ec6690b225a149a88397136a1bf441a48318b2255ca414c73524a11d1e18387b525951ac60ea846489f71f5c33b883487a704a448742dd8fb651aa0e5c7c910221c6427d95c6813f0b7467d86550d622d4461d809f18e60a1c1e982dd19f620a4452897311f64b4c46889bd106234543a38cd7017a1d4c17282511a1a4744332867f2dc2072a418c2dd19f61d44990926123e11f1e3cc864310751d1eb6987992dc51ac616e817119f518e63ee9644879f502c8ec967c85bb0b7496c8d12873b19bc31b4385850e4c1c49691cc815b02b429942dd873a32541e782dd16a230ec12b8ced0fbe16443a38cbb0e6e18e440b8649013e31cc1d696fd050e335cb8a83850d3637ac686463985ba2d441ce8c95079e1d1c65d809f18e60eb441488630eae095c67688f72d761ed43d98cd717de341c34684eb28f223948ee929085bb027c639839d192a0fc41e7874719760eb4405882910c60b743e38649102e206c3588ba5050a48fc47d863919ae57743c195608f8f0eb48ff91fa8d63027c639839d192a0f3c3a38cbb101620a443186491036576c66b84e70cde18ec3c1970a879f2054af7439d813e31cc1e78d7f17de0e745a8840722ce4ac468a439d879e35fc5f783dd04120e7468a916707d6583a1cec41907390f3e5d2809f18e60a141d983cf18760c24418838f25a626bc3a38cbb0e5e1ac441186250f662fbc68383d90cbe1f1a358c3cf0e8e32ec04f8c7318760c24418828507660e3c47c88fb0eae1cbc405882910c6192440b86b10c7220ec66b866509ce58543c1863a879f027c6398d1508120f3c3258cbb102e192468a872f013e31cc70a8f771875385604f8c73050a23ec96989bd0c72335c273874f0ef31de4b3f463983e21cdc9d394171a0d0f3e68a809f18e60ecc4148863079e335c31c86fb09c632ec47282e70812262c47d91ff11a2199417080b913d118e639783b3050a18e431b87750f0e20cc9654d7f9c2a35fc65d84e30e5a192c3a38d151052218c04f8c730c721e0ca904e15813e31cc9c08cbb09c61d1ca9e8d151a0e58e44d58d769aff027c63983ad07660ec464a8ba527022fba3a3c09f18e61d1c1d683b3192a4f1c5d247478c96138c41488630e8e38545a847478c961cb404f8c730e8e208c6bf89a311ee33b476393a919ae343434e961691ef16449c447478c961cb4271809f18e6202c41488630f561dd43b987b50f6618cc5f78d070cca54f45d282850e8e33b4b5d8cd70ebe23dc61d884123a2106468689a519291d1e351880f013e) (q (ReplayFast.packedGroup 6 0x2e2c05480a127ca1edc27289238e52248a908c7a30f1e1722765c10f19031e8c3c7818d0b912a6695f8a9897671db41574b37808e512c726447f8a6e15f215bc50b01510abe15795a885631a8c354829505364e5c71242af80b222dca258e4d106636941588d83056e352404382af1bfe028414a96e319023892157c2b11b060adc6a4808700b222dca258e4d1066011c1578da50066052459b8e2504c221b445681fd036e3ad40d7847f1dce374215bc27b01da2ecc22a82b706012ece35486a326f63894a258e4d00b222dc74d949d052a02345d94ca388b64be25d9c7190e125be4ac642b180b222dca258e4d1066327c0258ca31c4a0ac46ff8149176600e4045927101f206ac74d8d1d864604520d5c7190e120adc0d5852b11352ecea258e4d00b222dc4198ca31c4a0ac46ff8da51a922ecc74d84551a3a0a549a08e45adc236f60cc8ed49a3b039cac44ca3809609ec02c86a30d5200f4a2e824126f60c6414a8d4927ca0504a0b8dd08563016445b944b1c9a38941588d491903062c74d8bb3853e5272158c1a117660ac474d48339d9a1a8c35480e101aa036c06f8e6d1b0635246ff81a126f62ecc74d8e2505630a54a4e42af897a20ca02cd44b021e00cc7268047056237440a08059153e21a41578ecd01b632046a442af9c9a0ac46e8814100b200cc0238a9f10d2033438484db055e352406c80d7019e39b46ff8d8304f6058c22d92f9009655f4a5693f499031e9435186a901c2037c7368dff04f64dec0d0816308b64852157ce4d056237440a080590066011c44c8a9f10d203ec3cb87a50f3a1a943c78b271da251f46c48ec9055e4f541a98eb508fe39b406e81891bfd2a7e25e8833153e2c9e13f87ff27012a7e25e87970f4a1e74352878f1da2130ca3e8a9e90671a8c3528b271d990ac64198eb502b2393402380330d461a941588e6d04c60b446c181eb026a0084061807b019a03940748dff1d9a05244348b2789923b443ff94e890670564726871b0f4a0fac35882cf1b0639b40738c811946096420784130812347422a83a510662c9c0f68ed69a3b09ec1f5958907024874a544ca38f2e1c4441e4c8187d610a41fa83fd2afa314c61f4c7b907a0962158c8ab0562116c22a8dff1d3605243b68ecd01be4a92158c27b02b23934023803307020e243b68ecd05621ffc768814d0992016443442b18f4a1a8c354878f01be036c6ff8d4926f648420ecc0df03f9016602c826104c6389473682b103b123be2e686a50d4e17542ee8ed12daa3b2223fc44f08fe360c30dc0e729ad11fe0d781b1272637fa0ecc10f04f625044558e9b0f4a4a946ff816308b603c490a957d1d8e23bc3f787ff1d923b4423f8ed70c3617342eb8dd103b204ea477c6a90d4609dc12087110eda51cc7668ec718f50db61b688ef0459069613e80f10e121e3c93781a527ed31ee2608ec897ff347c7644bd38f4a1e3c158834129292ece38c87092a42226a59bd6e316630a540504aa1810e1a9435394dd2a123b3429b8543168e3b2254fcd891d91298614f937c942f05b493846b18d4a1aa416d825d1c9910b606880dd1ae50f6e548935513e90b7e35186a500ea2ecc3774259987e0b7c1ed840104b10f6e3528a610d6230fc16f971b04a22c1ca32425987b61a94354825d04b21a8c50b8245085a30fc16f8e17078e328c54f822b17050f6e35286a904ba285c12c83db187e0b7c1f5871b0f4a0e943e797191c89285e21682f904b210b4a3a871b0e12285a54fc40118f51ac616f8c3f0d622a7c2008b30953f0b7c2068c3e942f0f7416146b1885a0b7c1f5871b0f4a3b2a216cc3f05be100420683f5166e315c5508a9f28c9096661f82df04b21e94b88842d080210341fa8b3718ae2a84a32442d8d4a1aa412e871b05be0fac8ea8c3f142e0d2c1a68dbd085a2f4c71d8c3f05be0fac12c8401081a0b4c59886b11add2f4e17c96e2942f1c6c16f83eb23aa1a94354825d04b230fcb8d8e3e885b09643d2878f07b20cfa1edd3b905be30fc21683db07da3262216cbff0f1e1c2441383c919310f6e3c78709104e52b461f82df0d461a943548c7b1706285c1a5842d18ae0f6c1228bd30456097470b4a17a95a30fc16f8709142e4d1c1fa8c56942f2e0c3518c7b04b21aa41228a1717a52ffe61f83f505bf0b7c61f4bfb80761aa4353809301fe00b25d9c70900c92da61848b25850a4b2a587ccf5115207ea3e7cb6919025a7c5ff42df8d4a1aa412e82df0f9e107c72482512d59285e1158e1a8f9f0b7c35286a904ba285c5508a9f0f9e51942128e48942f0b7c35286a904ba09645928e3f1c9210941cd81d11c8a10dc6f442df8d4a1aa412e825905be2c3c5d983c71c8a119c71d8709147a062450b829d1a712ece16f8b2584a21a945838a6119cd2c3e16f86a5161e29841288b0719cd2c3e35286a904ba096471f8e4917661054225845308d235bc5928b0f161a339a592cde91c8a096471f87970f4a1e3c40094b905f236f4b7181b1067e2c9470b42df85be31da5d9c7ef0fe65bdc72b42df86121a9416f83a7072223ec5d7d2cf04aa344216fc259071a5c743c78709104e0964143838d0d4a1aa412e87a50d460b9c17c96e3067e2ebc3a6825105be2ecc70b4baf8d461a9468e8baf2c3e2feab8ec46708be0824213571b88025c661288c70aad7) (ReplayFast.packedGroup 6 0x186635285371baa380c29e85431c0e384c35186a709a6125427f865d1a6254ac43c888f28de1e8c3c786191b2a1714a9794f71b6d1866980865d1a62033c01884d3007e16e470584c3110636dc2eb8dcd028e097c30c87ef24dd220e08f94a6905b000c01f87a30d461a94353878f105a2ecc70180511baa132c24a84ff17a619742a88d311c26220c0df8a171b6e347c68989d897a71a8c35384cb092a1a947048dd500a202e438887190f461e3c2b694710bf636dc5e99457284d2f4e27f87190e1234c4298952b0b7a21e4b488d949767000c35186a71766134c32e849509fe2f4c6a6952b10f2223c44181af01e631ec6e98157030e36ac5fd82111d7211442268e891d3e052c18f811698f754ac43c888f2a5e061c6d54bd38d461a9c26984950d4a16046ea4a1782d6285a5d9ca33000520b6001882d17a62eca5fdc7970e220fac2098c7a839b055c08281cd02692f4e5fd80cf01a62f4c32e876d1a752fee35186a709ae125427f8bfb10f254ac5e9865d0eda34ec5ffc2d12a0234e25fdc6a30d4e135c24a84ff0a4a06bc4418bd30d4e1a8c26b84950e321e8ca37865d2a0616043cb8711039a074c6ad883b09c92f4e0c48d508a4b1a8c35384d7092a54042928e5305a20b6c7388ebd04fa114c5c587190e1214c407591c706011496a80865d0eda14940188d3905a234ea292cbd301e6540444780431c760b4c7248bfb1c7e09ac2928e570b7205946cd821111e22234a3a8e1697f703cc5fd4bd381e6010c16882db0eda39a45e98e5f17f711449c14bd3911e1a9c35184d7092a1c6c35482650a4a39cc2dc81651b3a084447896d12aae3862292c4c30a492ece70395011bd20b4459bc76d1bd920b6001882d166e383c5c5c6a30d4e135c32f8494966f2cdc0014b5f8766208a59bc573146706240c68a32905b125c2b984c100061924416818914652a865e38be307662d7a54fc7a30d461a9c3c7946b092928ce38c86a30e121a9c2988495030e51e2416c82d01aa34c4043850b1cc2028a416c6490e321c4405c85730ad61c243c78195105a33640ca881f1bed27263f9809e91df1e5c388883d0d1d1ac638887092dca1dba32ec6a30d4e134caa544e584b21e5c3d186a51baa182c51942b182ae5432097c04d020a197202cc8ab2549000e00188ee8017013402886068007000c0278e4d00d601b400582b10bda374435186a50dde1ffc743834f1499000e0018da900b2061c6ff4059800636a401d811924e2048c00582b10bda374427280031b5206440c7816d1d3635249e880591631002e0018da911de05840018da90d6255946e8803b0016548c0c8818f030e3a6c6a48dff024604bc27293d11391002e15894712a02393435887110e321a44005804b1b0615ac3b682d11cd9002e0018da902464f5c00549eb99f232e43258d0e8017000c6d486b12aca3744005803b023249c405682b10d2251c4a808e4d1daa1c243c78e87069e20944f588330b0e4fda4f5c7110e3215ac04596e1184123be00587a30f1e1702358c2b1000636a411681e91b061ac475a483382c253fa272c0031b5206c41168d8288ff03f493842df8e125152158c0031b520ac40c78d488563000c6d4822d1b06002c76b87090f1e02740c881871d3620b46ff81b91542048c67a93d12be6598a157c14303f908b60258bfa825f0a5402cc29f053a3894b718e6c8017000c0c98da88007000c02c8e87021e09ac1348e6d17a63892001c2af1d9a0164743814b0006374407d812f1a9208b408a8891001622ec23f422d80b23a1c35186a906320c8418f8e251d360af4122412f8006374407d82af1d9a0164743814b01b6002c08a8319064251d4712400b81f6011476680591d0e052c01986a50d4e222c4488a55257212f42608ec9096e1734097834f2a023932001c2af1d9a0164743814b0066013415882df112213940018d83008621a46d288b710663894190811501f2002c116865d1a9254ac14f96e11b7a3a6a32ec6a90d4e00e432e4833855e3b34272803305620164743814b0006360c02188691b4a0b7c448804d021e1e9435486a70f1e00f441983190682045407c802d011a3524722952a906701640878bd31cda1a8c1a382d11c99000e02680031c4a00f4a0b400385be22444198e6d055e3b3427282b1009a0164743814b00660c8408a80030016505c4348039116e352414d822c9067077c23444e5819a035406d80df1b0635246ff808b27d10b7e1578ecd11760b7c23fc0e1106639b46d68e4c85bf0abc76682b100b23a1c0a580332572012476484d100660abc76682b100b23a1c0a592b900923b2448d86a50d4e11fc25a42b1897a13242608bff1da10abe1578ecb1bfd0abe02c8e870296043c15780dd01ae03447368d491b062f4c01c8195009621fca0b94931dae374447781b5275d0abe02c8e87088a0164743814b055e0812003c033053602849f289eb000e4f9c43442af80b23a1c0a5810f00661a8c35288ab115a327c95a82af1c4a2f4c736826b28ea0c6408a837100061fbc43684bd24750abe4558c9f11e1016601982af166e2ecc7368ecb1bfe052406e805908520ac413f938105be0dfca2594a71c9a2a7c131834885634ee402ccbb31cda3b2c6ff80dd02920abc2b980591b4a043c38d86a30e12111c9088649032e06646a482c70562)))) (q (q (ReplayFast.packedGroup 6 0x76c32e80a70c1604bc0a481f5040608b4003800303aa16e42d880a70c1604bc0a48a9f09fe327c05181171a7e0c6419094751a69080e0ea8b2703b5028e6d28c9f0145076e05395a8825f029c00181d50b6216e454f84ff09aa001c3528d9d01ba04bc6ea8e0928e2347c29b86211b6a364c0da81432d0a367c2c084411b5e080c5be8576825f000c0ea85b10b722a7c27f8007014e367406e8dab03b636bc260857f126a22cc38487190a6210dc1028143025e364a21bc00303aa16e400380a7088e36720edc007014e000c0ea85b91b3a03742d88a9f09fe1a8c354865d1a5a2c9c6cf814f088208144558da501520a5414d95571b31029e00181d50b6216e454f87190e12029c3b68530814f065407686a90d464dec001865d03aa13542dc8007007e1c4438c87a50f1e0d1405381db199e4ba412c804d009e01442b584370a4e374c6b18dbb1b9614f41918a228a4f001c0a4800303aa16c42dc8a9f09fe03eca9794b11122225464f81b1117624144558d8d1ad635bc6bd949d0c9e0ee41024437800e09646c38dd7036254121b5c4c12571076e00181d5014e001c0a486a90d464dec2dc9493022e327c45580ed0cba0dac06f825903b6022c9d981fe86d7000c0ea80a7000e052435486a326f616e4a498117193e22acacb820483b73a3421b8ea4814f000c0ea85b90d521a8c9bd80a701da197426a8007007e36bc6d180df03b601340ad8d1f25d2020c6d58d9f04be0124260814f086e0d220edc007000607542dc865d1b5e037c6d186a90d464dec6cc8d9303b6524c6cf8dad04d210dc6cd834f06d5076e0038143000607542dc865d1b5e16c40768a9f09fe135401f8ccf25d2357c02881b11b5613040ed41d580062e2c0ea447f835e28ba051d42f014510ee13f92bc86db013423f41d58f461e3c2e2818f0f461a9c00186a3253251d43c785c5023e135c24a80070e321c24298836d0eda182c0ea8e731c320544a80843b04c238ea21dc4d70eda39cc01f86a52a02529c71d947d1b82011c704882d1cdd08b6455945b0409075600187a30f1e171408f803f294e000c01f84d70d461a9c24a87a30f1e171408f929928ea1c2438c853108760754003876d0c160db427f86a528fa149c704822d1c620a6c054887d11b22312421c4412ac110ee3b695c704ce098c70d92251c2d08b6a3f822d053636ec4168e28845b51fc44080a9098636946e988ab040a07f421d81b1045a06446bd41d5800e000c26b87090d461a9c24a87190a621db430587a3253251d41b6878f0b8a047c3528d551a7634d40a8826703aa51f46978e09008a3534416c4c30a4907563b68d3b28ea34d4133836d009a07545ff8d2883ab001c0a880030eda34ec30586a501d2075495e8d4d04fe01242618d3f0c3311041a4460b81ba035c69d452782a2050c6ed45258bae21ba272c049008e393a1b6c035006234d212cc0df2949076e6af8dab1b5e14f458940a7806600d46cc4007814e000c0038d6703b61a8c35384d3092a03a4025803f0b02285c064421584fe490a0edc04b0e321a8c38486a709ae1ac40ed84951b4e18ac2d8853101c64fda0edc6a30d4e135c24a84ff0d621fbc6d38e0700961e5c38887090f1e382c40084c90ede039caa693f70a4e04fc698861d01b64bda003c003000e09620eac5551ba9001e2728b270b6216e454f84d50eda197407987970f461c6c3d286a30e121a943c78215271a1bbc919858104be0d0c16280071baa07540ed860a83ab07540644215964e16c42dc8a9f09aa03cc6d38165042a1c242c093f7009a012c0278d631aea35bc1a78a4284b3000c12c84d70e321e8c35187090d4e1e3c24a89d90cbe149212cc7a30f1e51bc12c421594661e8ca37878f042a09660c385c4842b28cc26986a30d4e125432e80f30a6e00fc38d86a90b7205943b68b2704b20844b689501111a555c10a808304be0324003cd5f1a5235d46b98d6b029623c419080d926d2001a10ac06b009a012c9378d631abe34a46ba8d6f1ae635ac3f78141069e0c84134821505360db212cca33007e16e40798b2702ca06bc12c92b1009a012c0278d631abe35d44778d6e84b328cc2698da7271a095c12c82092711076e0ed80c88a4b066c29840a7800620b430c8003014e28ca272c7090d461a9c26a84950e3216c40c48530814f000c01f87a30f1e51bc0c385c5014e062ca918b2718e5029e3d1946f0f1e17145fd84d30a6e05943528dd50f2e029c33284e50c164f3c31640a78f4651bc3c785c517f6134c07981650cba15cc3cb8711014e149410881af03a2074c0b78de11b6a210c7628a710256101412c48ef869e04aa292c06b0a6e1e8c3c785c50a4a2c9c639845924de18844778bb298e701ac3d286a30d521e3c1a08243139b524c51345258e361e9435187090d521e3c226845108a60b1c1a095572926082405e89cc814f1e8c3c785c502ca1a8c353849509fe1a9429b8dd5007e1c6c3d286a90106097c63d842925ce35240c596d12732091405384512a02524c2928d2f1a5a34fc69c888381f60d3c9f14525819e54ac43c888f110614946d54883aa5e045c0a58dc4814f14dc3cb86a50f2a1a5463988831b6a3acc71b8087053e0c8c0534d4983a62eca63dca1704212fee0b2803f294d2f4e29b95f097671a9473d82d118e5220e6a685431ab5) (q (ReplayFast.packedGroup 6 0x2a8c14188671a3601bc280874d18e200fc567406f94e62b3401fc4010c961d1a00bc7391409004e00883c7002600564fd8ad48027292c51286ab00220e9c43381ab002a2c345858a79002610041f3401583562bb43e9836110ce00543ab801714fa34ac200964511f62664581892914221f9ca2391d12ade5b6424b86650ae615444f18ab90ea6594200bc361060a1edc0098c410e4e1f4c1b087b7007600fc34c89f1050e34ac3a388f90c92258c77585c280271c9c3ab87b70d5601bc01c8015002e00f401f807300ea1ce4ab782f90ae60b1437782810e421f9c96d944723a25b641f5855109665794a5a864910461d1c4d589d314ce5bac53640118022289443380650e0e00e401e89970356004c0388b111422507c1d78a7c80e306ac1cc83bb13e2507c50a401390ce019439b86e1007200f44cb86d90026296c4f78a4f147e294c4028283005f1d34280401380e6005492586d90dc200e401e899710ce004c5088af9160609441664013860a1b6443380650e0e00e401e8997035620140098a15283e0932009c073002a492c43380650e0e1b840d5807100de00e401e807500264bc4579941f04a229cc79d911305362d92009c073002a492c36c81ab007a08ac889801304a22c1a009c03d00e60054925822b0f6a0c1403880130fc25b6409a8a3b06ba3102008c039007a265c43381ab00e2004c00a807300222c345188a0f16160eec925838714ae27ec57b822b147604e4af481348023289401c803d132e219c0388013002a01cc3d8825924960e1c4fd88c52db25bb4008813514e629f44f88a37077608ac51d4011802a00e401e89970f2a01c400996d9026a01cc9258a4b002201bc061886706c21f4c0178a11138e0ec47a7913d1f922204168845322ad00be183880b07d600ec01c802f007a00fc1d7940b14763d248ba90351cfe44f47e4908711f2089c14d8991008e021c07d915708da214c229888b29be436a433c66114ee219a56dca4b15b62d961438c3a964f1edc99f4a99883a314a53bc7350cc25b2a433c7c1142d0f9e57b8a792c3e283a12ccaed035709640d58a7710922b5404f8735284a58741f383d5144a28144338a6e94ef29dc12cc25915c929dea9d8a8c92e30f9ca1248cb87ba5662416c50b22d51c1619183211e91140e3e491e684b329dc281881504b227ec396881500e201bc039807500ca1ce46a78a051496482c59383770f6629bc41686491565140e53b89fb0a06205401c803d0e72019454c83dd132d140e5128a050ea2201c1418ad50a030eec396869b045614148e985010c4a26ac401850312d51406280850d2e0a1c12282c3bb0e5a259c4b8895f2502232c4d482a50a0a1892281c503054929de53b881500ca1cdc5514a99908a2a6259bc40926990e6601d803d074e0e645b24b27807600f43e483c323cd27e639b873913f12bce37086d915e52a6640a8a98964b0c1449e4b138e6e0192559c40507662da2127c03b007e093a54fc3c708c5282e36c8a0a94ef205412c4a338fb24952511c6691d9d285e038803b007e01d42e194070b9127ee01e803f0f8a276e39986ba927b1a6c98948ef8b2224f495948d9853a4472462c071007600fc03a878b0f321fa431685c6916b1cb476e488d8a1254aa440c03b007a403c43ed0c30646436a416c03b007e1f24b8887bf8f4e1722367c78b0f321722305c7a70b8d1576a2986348a6304a43b84527a10e45cc0d990da886f1cbc592442d961a297cab896b3061a2a021b6d355075e29da12cc09f108a2b920d5c7bf2909025604a86710cf22aca04ac9d70cda276a02ad52b0a7a3982029c0950e6e025490487330356096485c804720fa015404a87331b7241cc0298f210a1227ec14d8769210909663b3809480ab1ce404a4053812a1ce490480431f2e17fc2aa90b901c6525c0d78537113613fc02981cf20cd014e0298055162506ae85780c789965a4a04ac09500f2011c83e92090d9a096a04ac04720fa48243669209008e41f46f180431f2e02546f0969d0ab9025606380250046025404b86cf2b7612d20d2c7dd2ce9029e053818f014e000c23e87a30f1e065c2e4419f81f64f7a053c057000611f43d1878f014e03640d281ab033e37b2116c9490c2906ae3b681a5014e036406780db00ae03347038d871ce206ac7468ee50f2e1e3c40089c88357058c22d81cf0421069605380cf01b606ac6c3804b00ae381c0b280d91ce213740d2420384fa020a0d5c0cd000611f438c84d90356080ca79865f2969080e001876d014e03640678d7303aa39bc2358dc100b614dc2ac8e7b0bba127ca6789170a1a327c73b952f0b6a36720d5c0a701b2015c59b40a7814e015c698800308fa3202053c057030e34c202bc0a700ae1db4a484057814e037c066800308fa080c12c81ab0096022c6d68ea51ca6015c35486a326f638b4001847d0e321c24a2b8daf293a0a54b7c80b680af037c10180030d52029c351937b1c5a09646d68e53009600e4045927101f211f40d58057019a22d445d889106da375c11694d71d790db6752803906da34746d7422d80ae03341a993ca84071db405341d58aaa07520edc7d906121bf20eac6a50d4e2d1a097c1eb0185029e06e860b014e065c73b40a78c1610b402586490072022c9388007800611f43d1878f02321722001c0070006) (ReplayFast.packedGroup 6 0x109253cc09b09f929ce3d1968d000529be0088ce7143529b63d98e2e94cf203caff47a180221e8418a831305164cba16ec2dd24e659f20f9c13303e524ee3d187990f3e1e4449d4a5f8022136496a4a5b8806340a52bc4c917a1294e3a69266940b13ac502436b80920daa216c1630859028e06b80a2949f1cbc5594501900a1402009c30700250abe06b82ae8e8f0ec43a34a4b900a459a37ec7d70df90e1620383848d67053c35949958fae2652524c7c52d81291640496f0947f1ed4b2949f98e3e27e20c1c09903050db6142836c85430ebc15043258f6a0c9251dc72f16bd075e22981d6946f20bc5e948218e2a20823bec7510ef928d63a79716946319ac9594639880218e24f1c3af13c528963e49212928705044a143e782c60f9a162c0e9058900e62678038825f039c09744e98b2613a247bc68311ed286e3e49230867f1f2419f43458f920d12433c59710cd014e0228052839f073ca1c4a178cfe3ada50ac7c92989284617c83c52a89283e405955e941720249954a058eb25932500c4072b4d27fe0f396408403202410049fb805655e24fcc70f1dd927d6404970e93e31f24ab149ef8f6e31024f6c4132cd9278e3db948293a72024b0a49cf8f624d4a32ec65d29c9217e3ec885e938f004426e827d179925fea6e8d230661250e07d811492331f24a5f436b81be0daa465c01107961f24091817723ce08d493a48c58fca4d5a3e0c73f0f8a124c8ed8225046e0ca4b5b80af8022124c2ce927524f202bc299401f8096014400f85690f821a4c27a968e8f83231400f91df15e2012c02888810ad219945658aa50eb2232c32587c09197232c56e84e313ba104c99889a68f831f0457448cb8fd656f2462d203003d221e2cb8621044d1f063e0882491031c1c386856a803f007c57848299f0214f482f4657836e06f483043df8f161e4430340959e6244242849102803f025455a83df0d2e167c32b801f15ae219c414809e90cf014402686210fca181a414c8451ee62ba200fc01f00da1aac24a88670c42027c422882915d1219e2cf8051009a44dc3c586068caf167c55a874f13ba19e4028804d0cae181c3f58a4d15ba3f048f846578c42027c27787372b9e14ac2db81950cae595a35acf1b0a1642aa1efc9dd0cf21ad443383df1b623a84574818903162a9440f8f5b0a16468a433c67900ce014400c804b009a219c7f98f9701be050c7508aa50a163c0c05b8195031e05ec9ec8fdb12fe29c4574952f075a01c2433c051009a06c4859853d21711f0e0db81b31f2d0f7e028804b22163eac29e9106812b1a54578809513ba0f7c423884915d25b3457043df95e201a4033801d00d601b45478ab511022ba41ef87c31ee6219c5038241144e482c115913291030144025804d108a2b8436c8a3515ba2afc05e92a890cf01a40338051003a012c035806d07be1f0c7b98a070482289c905822b226214f47dd46b580a2012c935469989ae124c377418380220a3c0c1467391ca160439b84eb0eb21a9c35280032a3a11f42b595df287a525a2afc01111ca09f42c0875909d627a42b38cd101ce134490c878f0f461e5c937862714361812282c8e504fa160439b875909d6565429580ed08fa000c9448300893f0414a0d8f1088db15942af872286871f241a1442da91608421f3c45b25ad0f6e0ac8135027617f49f543998022543a004c887123202fc004849e868311ac25f8482866306e40fe42cd8062033c42c42c58aaa031212cc5970fca0cc2127c813061a50a2088c6bf02221512126c6730cf22d0a113c7bb0b89080e0a786b483570c141b08b2680eb4e249d4407383c23b9a038d245040901be0a3812c807f0044101403da1c63e7c29e90e0807700440268942807317c49ed8029096d00be3e4844f067a0d0413a821b0481005e14296791a550056008957b08c5004601780110f92005418183d92bf100560178017002a1ecc393869b100a06ac038803f007a297c143803910464b2c4d483eb080e273cb54879504ae29243e5929b148900e60d5803d14be01c401d8017074e0ecc01c89ee807b06ac576803f00e2005c00a87b30e4e00f41d9828508024b2a01ec03f00e2005c00a87b30e4e00f44118065934647ac695403d80760e9c502803980221f24afc879b005e00e401e88cb089e20f43838717059100fe324803f00221f2450b403b802200bc01e803b15f500be0178a8c807f00bc5468c9d002100be03880650e7200fc017406580e601bc214806500ea283c62993cf13de1074345868d1416280468389fe80eb212c00b407380e2005c17583b9005e1b6456d407180ca29ba037c1ab00e22854175806e80e3004403782e707c65662037c01700ca06ac54083ad085200442168a5f16ca1b64583406580221f2463e403f90ce0192009c7b50762599a008ca2500222a34009802f802e212c56f401790ce2b92009c01110ce1b840098af915361edc0328739142254dc11583b5118e23749ca8a5a80271b8400888670026005c032873713f22a24553401790ce2c4c54240138db22014370801110ce019439c801315222a544fa83db0d3608ac3a682830a09004e370801315122bcc4f68a4e802727bc4f68a0a8023004c51280110f76219c03283a7078e093c57286d90e6e1c94370801710ce346c141803f149e294c0178a3e807f))) (q (ReplayFast.packedGroup 6 0x35f6605840b16512c762078413163935d62078b6a8ce710243394d739ae631dc2008c3e9ae7102498643558fb20d5253fcb9f14fd35be86e90c70642404a6b6c0252bcd35ae601830517892f265e483051811359e2098b1696eb104c58f467388022dd22afc55f0ce657b26b1d12522e60c8481f4619861e09021cbc2510e9a103414383091b220e5a27cc26b0c31072e27c81ca9abf1ea46aac5c108fa000a60ac07707012bf61fb830510121644094898f11c64d8a49dc4870c52171a1e4c66107912206404925887930f24a6a431b9b721b4c906430b84f209fc1a142d791021dba109c66105ae345c32486610b1e16ac32a8bf905ae0c6c109830b127631dc68583ad0d361ecc6aa89a913220c2461f493b98ee0eb46aa89a323d639f45f990c11752305461f430b8616084c16b865f0c9232fc61f8c7719321cb449d89b386a22fca49dc2d7042631dc61f865f197e195467f84e315e20c6c2d687a70b1e192457e83d9013e0d143d6947716aa24ec5d4924f147524ee11a816d15350c2e16b86611a2d084e4d9831b05ae169c2d585970b5a1e9c2c7865f0cc2195468b8aef15d62bc465f8cff187e2bb42718d5f193205bc1e38b550d2624ec1d296df0cd604a40c6819702ee0fac4a7900b21765c248338f21215e2a6c6ae893902a2131c04380bb29c2084c2f18205049611ac454835b0616214a6afc2d70caa33fc32f8cbf09c6198468b858f0c92357c9278d549abf2bc41db83b917e6232c5d44d559a2e29b468586e12bdd26ce16b859719e10c6e16b8597063633c21a8c40100250c6e3e8809f0fb60b5c36c8d1085af355416b8d5f0caa19845fc85970b1e027c18d8be50f6a1b6461681a519d50c6e6af809f0caa198432f858f05ae35545fc83510f6a0c6c36c8c31034a33e218dc2d70caa197c2c7866117f235546af809f06a21ed418d86d9184232e40d2c30503490c6e33482d70caa197c2c7866117f235546af809f06a21ed43eb872d144639ac1d383bb076225444a781f106361b842d387990f2220049778c6f15ae2e841bf86eb05161ce45678197058d0c6e18d893c86a31f5c5f38bdf0cd21b8436c8e6b177a2fac5f68951129e218c3d987492b4a4b3c4dd883506a226ca6aacd550f4e16b46af809f15fa0b5c32a866117f2163c32f8847191a320c60986d90cd21b846498e6b25de25444a788630f664b3cad289bb13660d444d34d558f4e16b46af809f15fa0b5c2cb884719152bf61ec91e485af357c32a866117f2165c2c7865f05ad21ce183893c85af192404f8cef19fa32f46ad84e31aaa254443192cf13761b8436c8afd1a12343c3948749134e54fc16b88729abf19543308bf90b2e1e9c2c7865f0c921f344228cef1ab64eb467e8cbd1aaa138c43189bb1ac633643a791e907d6357c5d3934b1a5e31d26b1c9bb09c62ba49d687cd0eb2359c2c38751106a0fac6b58ba71abf1cc46b18d5f2d0d35ae1ee960f05f208341cc845e9acf55bc5d387311ac6343c3698d090ea2357e34d8d5e9ac71a743a48d5f850621ca6adc66919f9355667e8e67197912be25785c49aa3188404f4d4f851254d26a6c1ef1a25352613d8277058134fe19f830f249534ee24a87c50b8934e60a384c30bae185269ac0e10afd1be637d86f92c4134c6424809e94931e6c4088a490fee3b02697c40926dd34b622f8d2984ea0cfa691c7d90fca1884520859706ba0d5c0928a2a9a3f1e1c1c8480d901a1d5439a8722816f024405b43cb87960a2c186933d0e7e08f40c782c89a3b1b2c9064d0d89d650f40738e090ad5341e399876e9a072024b584ce7816a566c8e34cd1882e314a667c20f041a2f4237ac6f50c6532763f0880099030c149884c7d8f6a288a16ec40f05b931ee3af841b2c5d31ce3329260988300ac10c851b092930eea4e83231176177e44889428a8b1f6c24e874b0cce139c2c885df0a892ffe8df85091ed1004600892ea97f700446734bd38022548a5e8c0112561072e00881ca979b00446864bb380224e925c5c011265d2df6008955496d300448f04b5f802259225a1c0112bb12c4e008957a96230044aad4b0d80225542585c01127e12c1e00893f2960700449744afb802254ca57cc01128a1042e008810a95ef0044a184af380224ffa576c011241d2b96008937e95c300446be4adf8022413a56dc0111b092b560088d6c959f00447254acd802249da560c01117992ae600892e6956700446c54aa780224a32551c01124f12a6e0089274952b00449384a918022489a546c011243100b6008802c810700440414a89802247ca292c1470a492946008873927fd26563a88994838f061c0e3482d94a220b48b7850922d920b6286882c94a33d147a185071e81071e0c581d1038e29f452880f101e601eca39818d1512140c20e4a8994fa1dbc39b86e12aae00ac187849524721ffc2e14a51831600443e48a5125620dec0b29239150b1e6c4004a5183a2071c4efc0690421071e00881d107d607d42268453105611440c391e524ba0cf4181879b0f4e0c3c18882250f7a059413c86eb0dc2555c39c820f29f24ac40c28a71031a062416384272da649441408a170cca277c1cb88fb11fa07c445281c7038a2944aae80bd15752946560812914a1277e4f289d113be5574b4b896685bb094416e4a81853a0a6477a4a7d8eae) (q (ReplayFast.packedGroup 6 0x37b61438deca17732dcb0f8c5886671034199502d87ba06b2591c0bd184d13be27792c4963f2c8c58a83b3163d406e85d902d063a406a737c0dd1cdd14be2d8852e9d1b1d141634e4f9c9e3a32884cb8907762f62883c43f0872433a881caa515d2192c565403f81da00fa642c06d00d218b25eacbd5190a3124b0f8b84a20309e488f50f981ca574a2aec5910ab941960d981b71f153ea683281bd1f5138662cc96d28a5714ac0d38e18a1ef12bc15d50e1a2ca43440da907e8a571c2438c852aa1ab1c2438c85328c33186491c50c595461ba480746198c320cf2860c0fd2cdd42ee6998323063e445a85bd1c3036a42da82fc23500593fa6260905f2a4a06c47f44e71808a39c26abc30f06850ae615c8d56a167020487b4d9d84fa36726e6d4711b9942be275955286df0d341b750ab8e121c6c16442bb8b325564750932285570aac15d87229e771c3497247078e0e582a776ceed1e7542a626784b8a143135424a5083812e032a840c2852919091610c8244a0e31f14ad5506da9fa53e40c249a1934257cc64b502f954e15aa699d11922ae0c8481742bfa10e45cc1a9913c855b0afc15645a98b5234cc24a50118f6e1ab4b32896696372c5c1d88b1aa01f00b454d847aa01b21f4806900f063a4042797c3dd08b93c2e019803700623c2a780cf011e5d41ae0d981b11fc139c60248e70a0bf130426290a89e773cec7fc8145201d4156345867f030923c6a9788f120e13c0606e8f009e5f3c0407080d91e5d413e80a84fc9e0b00cc01a80311e0941360d9904ca02b0094ac94ff387421ea27e3c5e90da129ce3c78a729f8b0d341a991409f832ce47e08b488f7f1e4c3df43f987f20a4a7e0c64b16a53e462ce85992c0112d625a8d338d4e34ca08bd52f022d3de60228f788caf3e4432b90a09f5f15b47d2c56909e612da7bdc03701be3dea727c0dd1c9d375e06f8dd69d1b3a3472741179ee6045a776c1491dd90e2e0b3838a9d1b03847464f9d8162020a7cbc895120a193a157c1b5055d3e3e7668c969f0b1ae40164f7b898a0d22759c26b063e3aca7bcc04700863e127b9cf7320d60c8c843487d90fa0c7c19090c49ee70c7c190906c9ed33f2c0d98f889ec31644a3b4f45a10214248414e039c06181a7a1c03324bd1aee3e487070e260ce435d4f41810e537279dc14b0292050482b4f39898a120a798c43900e136760258d9c847708ec1b9833c9e43036c7904f258b9212bc97e80829e43033c7bd4f019e02035c06f8f429e033c9406d90d49daf3b5c7ce80cf1e493bce7808ef31e413be677c8fa49de7036c06a8ef29e433cbc0678fa49e03035c06f80d11e013c6e6c4856a9df3195c87c4ef5836206d47e34eed829e050c7ff4eeba1ea2b52727d387270a3f12038c14900e139167278e451edd39ee0918e7b26713b767ce9055037e436276bc0d701a23be276ac4ff2a55283e3ef8a0e9da330bc41a4ecd9906192c6464ecb89c65a2a764d015200e06c47bd4ec5887a35c2760cfff201e06c47ba4ebd84d63aca75ccc971d6f0ecc5c44eb588ce05941078082961b203c3ad86b916192c3e0a48b0e9d67052c9e983709d3708e454d4e8d81a63e92744c52129453a1e02884cb010539ee13b83449ccf013c7334e73853602a2738c0431f1d39be06980d91de539b60a495b7022d39a623b85c88a4b01142924ddb810e376a733cb07005a085c1a24e61837206c48054e5f83623c82587c14d0282418a05fcb0f017d395e0a181512011393e0d881b7200539360a48117248a3882725c7a72671392608281389c8b06cc7bc4e3f83c2371a038c071022d38ee3f780749c6f052c9ee81169c631cdcb614d859b0a2fca717c62d0b9a38a64cd93752a5d38960ad862c9a5b0dcc6964e1b901e20443494e198e121c642974e1785665632709c31f06464482705c14f2a79380e0f186009bff1fac303474186c209441aa436d860e0ebc1b6874113dd37b62718d469bcf33546308639184d2a065408fc31df20a7c7d74bff8ae6379c5ff91b89bcf142c2838f609bc73d64284919a9bc34e0c10881651001376eabb80a08dd31224016433384a219d424e83328dcf1b9c37480829baf03447eb494b929647ac94291cc9ba7058c0798398866702f43a992c719f6239c38183328023012c008423f843208fa6e8c7930f4e17026e6c7190e2215aa6e5c6b72a92528a6e2c0ef09a6546266fc15119bd370635b94c10b2e1ea26dec0e90096059c1cc42b5842e379c02784d70d6e36e415a8aa329e136ee9f594209b6f175c07d93c49b6b166427a86550c8d36c61b0809e9707009c01082928ce719cc5c14daf96de04a45cd4daba20214347974da9a3b252ea6cacda916f5361e6c38b9c985f1f643ea87d7185d2ede5db8309178935d61838d94970735d45c14da988022dba105c20b02d1369e264861c9b3b039c0414d839b062d54678866b19fd366e35b94109b3311f4a0680031a6528de3b680f308c925f64178537146e1a544be4d95860a302a6c9c04f04e6020a6c8c1e90d25362e4d38bec9b0f19a45cd4259a96e031c12c4d8597ce19a45f24d839b0651845a44d838ce2581246cd43f11b20a6414f8f4691b3236479c496d964e25b48e9454b8fca152a540ca811f660a6c77d42a19a160a845d44d7d9afa30fc2068b549afb35f420284111655) (ReplayFast.packedGroup 6 0x1bd603f93aa89730a24016422990224ab20edc4b903b608a489291a90a0b05bc6c142298a0a12e40ed86f5045201d437c843f224a443a37cc2291916323464c8c97190639ac43189bb0db2304c649840f134d08a61148d870772270237ac5050972076c5fc86f514fe1a3c778910f087e322c6468c99192e320c6438e6b0b221f5c40c894f23d226441f5830324691bd639c87a12b9248d22ecc0ef016d141625c81db17f2141453f868f221e3bc48d4843f190e322c6468c99192e5aec273874f0fae164440e881912a2253c8f4896b13220fac14092ec8973176425c9661108e3e3a25cc1db0df21bd4282868f234e43cc03a87ef09fe28648d18589127a322c64386d9192612e424e919e927b43cc223876d22c91be62828a7e8bb317640ed86f519de33f465e84e3224a01d468b86690b22325c87984330df1176668b8cef19fa19a43eb8591192e1bd40ed85050d1e336487984e70866176237ac81f19de33f464b8d170b22356c37a8cbd09c601d421586f98c76218c4dd86d9134e343a37accef1a2e1f5c6ad8cfd0b22325c0ed842b0a0a336427385d9929a59fa1f7c1e92439080694c81230f4e16742cd81ad068a023482f41db8df208040ed90f107de10cc20f919683b71be41f785d919de31d467e8d1707e6076a2ecc0750df20fbc423966102464a642e181ad0f4e123c05993391cf60dec04143ef991632646278c8d18263d145f792de84031be41f78eaf0402351c37c8eaf040246948788447088a10cc8b1917b04f6262484e85d919de33f44a98d168bb3211c9708cf117e616442ec83070f6a2632100cbf9191632346278c99192e2f6411487d70b220c1c3da89850402218c37a882287df1be403a893d07de351e9188c7687df0fbc6778bf119fa345c18383f30df90fbe42392e119e22fccb3085910dc24bbc1f7961f1752576c66d84e7050e29fc6a3493d97f2322c6468c4f1932325c5ec85910fae0c1c37092ef127a23e459b46f980ea4b9c37c843f0856107c87e46f997f2322c6468c4f1932325c1148c131e8a16443eb881906121be441a86e1136e4d3c97752e7a5ce207c2158cef18ea33f468b81db83b630f2973d2c51f1e313c64b83b3024656045c452e59ab6345a970c84719fd4b1ea278c76a58b4b1c9628c4f25ab0ec45ec52c798ea2fc41d48c96a58b0eb41db8bcaa57f21145a95067a4a231d27d5cfab037a419a95ac0e92d494a3e39c928ea5671d642c096e8a563304cb598c4ea553162c07b529b8f9a34da949cc772d6630fa2bdc57b0edd4a3642180dd2d114a166858c6f08de30da940d63d24f32114928d2511a2d3cf65aa8b2b08de2ca277bcf3d059e0b4c77b4f3d9e7a3bf293bc75528f549d661e836117e14356001847d016a4352938c8f911ba49c447d5273936e23744dc927183e208ac194d1d32d720ca2935cb3524cf212c5a95119a2323162930c7572ad9497e2c68aa329693e164289015020a3e12825d04b21fa54148525259a1723ea497050b9a17206cc0d88fe4a17342940db8f94a09b42e40d991aea017413480552558eb215c27a3c0dd01ae3d1a88bc4d5222d49462378c3ca49f3674008876ea48b2d9456e42a9855243fa918c84718e9489e02580510ad148965789219908e2a3a90ac7572525484e17a82fb0105484620e87948e1b1c3438a876ea41f211c646520d908e2d4a904c8032a6d145e28b876ea3e7161c04151e787de0e421bcc37901052eee1848307177547865368ba0a39b476469751bf8e4e2e828ddc19923bd46e60b292d6a2cf56148b390bd03623fda8cdc0d701a23bf27a2d4a92e153c4e7a28f12a3072454251412d915222ac52a8da5277a04b28baccd916a627b468b47a18f4a1e82198c0d1066125fe06f897e805f112c0174055898201526bfc1491afd45beac19586856f036c15b4e7381b239ca838c40503b524ee2cd893a859b010c166424d8cda09326e6c261276d1c666e6871887af166c838438b8ffe0e2a11dc3d70475395e0a48e569b9709e46e5480d8d4a2032509c261142545b62769608a2d71d64b51449f83be127a0ebc15703ad33ee2068cfa96bf1cdc5af4a0b8ea6282a56fc7a715bd04463a5811080ab036c02a4d7f81ae35fa4d2c3f513492df61ee8b7c95f7204c57d4b438e8a2d0a359c8ad0d65459e0da81b91f29455eb7d910e98af104c20383fb18ad44f664c8c870cda323238cc7190e2215b2899c6890ad141ee1a6834b20f53cf61688f3c9ed71c841118aa69b0f361c5d44f2d8f8a4fea78ecf2d23863db428491bc8147327ca9780a31e393d9e674938b1a1536ae65f8caf0cd232b204acdab01293d367a6850b0a1a460a796cf2d1ece141c7b54f2d8a1614348dd4dab9e5a36aa885d10f2216142c799512582de05ec3494221a9f60c5c11082c288430e84210511d8742109a81ec275220d408e821903d063a408a88ccc690c9631d2883c619048d41b60748f109f0f0ddc2334817902e207c7c386ac9d8b10642324d719d8a35c27c3c96723d60e4277ac1e51db53b7628e81ac9daf3bd476e4e6f9cde3b5a179c2f705e641b277acef51f0e42126b8d1071ae1445e26c852c9e5b142c2838f2ca1333f5c0d89098a0370cbc13c93c29a67406c6994ec9847e1c8a482c905112923c6764952f11e2422a7f9c8371fe5444e222843f1e9d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24f488c96610f9e3ac43e78dd7050e2cdc3be87b5146623ec40d8c3113a6309a205c429035e07fc456930102a224f488c96610f9e3ac429b8dd7050e2cdc3be87b5146623ec4228a57186230844908ca70a210bce8d491191f82102c37e8845013e1eec7788dc701fe545c8b741858402076c7ab818505da02fc0ed82f30aee29fc9638d850aae469421481af21e2054414a82f922c64a348df82671bae35cc2ca4557acc2375c42285568aef06bc8d491a721e6598488c893d02a210a414a82f922ca4a348df826712b6375a179c7e305e64b1c6c283b125c90bce0d782f3221e471421481ff115a4c040a8829505f245c48df80611bae1874422857685e7446449e83b11bad061617681db030a214405a8745035a03fc08f8aa30dd255d46aa82f2830b0be439c81850f8a359a176c17105d91f8e6778c6507622f92248cd7d084e4662176c0bf03b610a42cc8e8f09ea1f8c66b93fd0f9e469c879815105da1f1489b85c51aca12440c79565023e467c55c8f47213e34f469c42ed9d1e13d466b8ea105da286404f4cd7a8be33c45aa867519b50bb617686eb29e128663e78a1918ee345c5d48bf31a163fac1428307179308acb114a19908a28623f1ce8f1d42556417c8f3b1622063c3f1940d0b8514965dd8bc8817f535405f44cb929e18ea22ec46908c508a685c8fa92bc102fe0ed822908ba10a434785370d2606bc8928d912192079c6b991b121fa3f940a880d1017e021c7ae818f209508a6114817b27fa1f3c0b8845d1afa109c8cb422988ba05c434b822905122be40ed81710d2e132c04f82f902f64ff4292846719ae3524a4c8d7d084e578479e4feb8e4e575a4c2c46f1861155e04f84cb8eb22614ab7445d89961a3c3498557035a44946c8845d03b6048c08f87cf0a6e06bc2148463157235cc2c28e3da1d6465452b9192899711742ab8feb224a4ff40d6811f02e21a5c322810f0cca076c3ac8ab9143211a42c2856b09960bb489b809f0f8a38f4422963d1752278c6854feb82e244945f781da92b710242ca445d8402155c0d680ff224a076c4ad8d9108b9375e63a8bf11a2e0c1c20486fc88bb0be416086e908ba0894b309119127a0d7418384090b2a1bf24adc55702e2256c34b4a1996a633bc63a8bf11a2e1f5c50c495b83b60be4114828915f214943cfcd4908cd15de63b83b117e5155e0469125031e155c2bb86930d1e364486481e712b6375c94c879f0f4e2a6c1a282390432550c1b14dd792b61f3c0d78d7321d6424c81f8dd72a0938f65f8884517e5256e40c81da8dfb33f437e8cee927b2fc45f3864b17bd20663ac956e8f9f20643e783bb1c7920665f88bcb07662d8a3e7cba7075e31d22bbc18f1a8e027c0b891251de21f142e193fd0d2e14dc32288110c5e155c0ed84290eb23fac40c84ff016614a428d864d12b6255c48d88ab1e2227e42bb84bb0dba3a1c09f87cf21de375c10247cf8f9e24f440f963d174e3424b0f8bf09fd702d40588229018e27e22abd12503b6155c34789850b02027cb30911908de4944618864b1841176685681b11fd5155e0b886970aae204489281db0b0217645f751bf9c4203749b54153828e054c82b508d829e050c846476b823e123c55c45d98ed60be42ec50c983c61a4a7ddcfbb20e606c48645147835e55948b341fb828607ea84ed547018d418e1ba8082911f223c089505f8f3217027f8c4091c551ba63a28f3b254614cc14682890dd1352617c8739132e0b1c6a4828904853d5e17c8739016a5b440d68f3b051a0a2407f86e90a6506160c28ef19f2217126f5c0c724a9359e39c9015281a170c0c2c18f01fe0b1c1468184844308843d44d5589a614ca2abc5570d2d351e2cc822698af45e48a3834f21352fbe213846296eb03bc2e54b5d828a418a58ac1b11fa128661838dea94131ef43cd91e493db134c266847a93131cbc8df40918e460244b8149858b0a161c544894d8eda119a49ec93d129a2dd41dd8d66929b0ec41d9840b162924f62048413165d21ce1d883b316b920660d685c31136031c2b545258f8a123489b41db83b6121e3c787a31aa9076ea6a81da87e7202c4394363a532048c2cd85c3253a2b520fcc1b11fe1076e0ed817b03f10bb63dd913683f324f440c8d47103207e49068b5483f30d8c0fc881903b60bb44238ba907e248fc47d88d11b6a4d7c66d42ed903207e44a68cef1a2e2e9c33b82ec86c720646a381f9129a20641f98a0910320fc44a681f907e6211c5d4842321d60bac8ae958f08d2531c1b18fd487e719945d382ed850a26120fcc94d1032076c0fc8b1100460a24114842301960bb463b8c6113da2caa176c2ed16aa0fcca2f919885db0fc4b0d41f9929a20640ed88110cca1a5c21184f5251e0a041448643130a211c5aa8af91c2a315c87581f9232a1eec113811f25c644dcab2818f2322121c8498f570986484c018852505da45724c2ccef18ea345c5a987d7239a578a4a6c819271e0804962481983b620644a681711932322c6278b35081619dc2119198929b206464c8c4f127a2cd42118697129a102c29b90eb232a464c0a880df09925bfc1024953908a027a4a6c1db103232646278b3508461a5c205855900ea43ac7ea81b10c86089cab29092927b05c40ed4819992e313c96283b304022e221bcc37b06f11be62c585890105) (q (ReplayFast.packedGroup 6 0x165c3034b0f84ce09ac131911082bf057cb234ae593da1632371ce570dc51e46301805115c918163c587910c0917be2f78d408dc72c3c37181471ff1054e0a881528a6b130c26391b68917122c29a4221813e2fcc5de846f1795040608082209c27384c80f831d206d37ae6f591789c1b0d8460949c3860a270a437c4c910dd12d626884b49bd741041909126982b106c629473d8b321712395c079182905360a690008ba7504413c873d1d91173e2e785d2854b08ac39582a49baf1edc9394dab86c245f21b6c36d2c3d0af624991db057a42ba6c8cab908bd361e21990d89b0b1a743a68d02964b1f7c59243f587ea1d3498b4d678e5e38325c2c72d17090db61f5836c840722a41014d3d8f9234f26aac7990b8d34f61bc880086b70c2496f930306b5310616d93368dbb1b740414b7586064b2a057c745015d2cbe67c8255186111d623a8a78963f577c704916a963710647004af78b22199c728895114af4b3c4f049c18e7a2702380c7010c7528663da88b493bf0274aef49c1892627024e1c361147d27063e2944492fb1ca48084111893a0442380c80b0e01256e31c844316c91e5e2c8898c8adb1e5c2b6495786122ef249ec7b50f662faa490c84b189d225e68783650c71212639888808e7f4a4c42492b087fb0ff439f4819a4ee1dba3fec7df061226421fec3fd1e891fb620491cd13391f8e69791d91fe11df6147831304451dae8c0876b214d14bea1d87370a5d1dae1a791528e7f225c64c4705954e403a37ed6d51c1239a2372c4dd10e91b8e72b8b0f202d10b6228842c8dab1e3c3d195b9000515de08f8123070115b63c787a50f46357a2abcf090e0a3cda28dc06713bd0fe604c83f88a2309e488345058dca1b8c0414503843252aa265c7590db23c6a248c1ff0eb215b436c8fa4817f02fc58f44899aca48dca5944878dc23522205c4d71b250b768b28fdb05a2452a0edc1b91afd06163fe87f90f510346160873f203502fe58d83af07762cba059ce611efd005624394d5030a00540bd850481532a6c934802c802b06140ed80bf085205bc05991a9221e47140a880d1002a13fc16e818f2aca3db485e80d7040a22ac6d2952b01523fdc14a829d092245c40d9861b23690b768d4816f035a02d4248949905b90346091910f02de03440d64015a38a443c0a8817702de10a400a818f2aca3db485e80d7040a22ac4568da5260234e48e095651eda443c8d482010922451c23493c922e2427485b829d294246f216ed1671c7e455a00ac1ad235205bca4c8ff705ba124400a8e3f22cd0b7650882f91bba45c4168915481a3414c8e28151235210a4a4c8ff701a201c4102831f1156463c64f941d2a5e42f2059c0b302460b721b4cf331cbe3c0a16ec1db017e06140bd816f0166063cab282dd06d21cdcaca817702e6204c06584890a5a55d4189811f0ed6123c84b92a915ee102c041448983b602fc0c2817b02de02cc0c7956505ba0da42c5858909122d5495f811f15ee027a244c2dd030a05bc0599565017e05dc0ed817b031e0da4aca80cb22de140c2c4858b0e6e05cc08f8ab30df22bdc04f84890a66497c26f84cb2891140eb098d1689970fac3a887cd106a26d493d881f19de50d467e44899026425c205c6dd0fd90da621496611f8224f41b4840b0776469c8798f5b213e45bc0a880d7036608148cc88af29ae3bd430d891b01d214dc8b289c32345102e6778cbd19fa1f5c2c884e30c76218c4dd937086d32e9c1b1cb9d0c962e42179cfe7214e06c487f42eda9e237aa16ec0b3031e06140ed820185165b22059c18502de076c0bd80bf085206b410080b3234e43cc82282dd05da468c5ba85210b850bb60a880df099201c410294e1115622b464f93012a5e369c84f8369283a45f216ec1ad02de02d46e38fc1293245ba100c18502ee076c281820125320bb474d8362816706140b782f3035a05dc0b981db102602fc2e1854d081602cc2478529091200b4147851b26e6532416e449196a62c641dd8b2085bb1d5440f8cef1a2e336461e82dd1a1d102e0b7949902ee170c2a692a702e605ec21485cb2cc23f0449e958d00f601e403b8413026e3b5c84e840b07461244113859b1536125436a825b1b36088a248c09f2cf63bb4a26927506d20c7c1dd91bf2031102e2b4897d22ea0eec5ca42f3835a06140bb81db02f602d42e182f308e6102c113859b29462842205c81314220ab43aa923285e7170c0c281db035a05cc145881314221ce45c58759103208dc2c28c4083ff13442b4418583fe076c0c282eda532048c3d385c3035a4ce473d848f0166418a0c2c1ff030a1f2494c812306c61e9c778834502da3a6a0ffc18505da1f3c17981ff258e36146c38307050a0e5447d81f11b0e29fc718847d23a64e9c7b341ff83b610a40c287cf017e43cc20581af03fe22b498088ab12ae469c0a891a905e613fc1768bf90c9e193424884cb013e329c30e86d9233a130c704919e89971f3c75887ad108a33c463b8cdb17e616443e884e7060e264426544918a6e160452b91a28817061405f87cf09210bce0c287cf05da02fc0ed82f3258e36146c38307050a0e5496989af081618944e0440b830a0bb40ed80bf05e6361c6d59661258e0a146c28dd70ea214044228f670dc2027a179c7cf2352469c8799661223224f418382f30816) (ReplayFast.packedGroup 6 0x1e1c0ea4827836e42223d2c003101e3fca3d1c28705062c5a0bfd44902fd1e863d988b48f3b098c13391148f1f331433b8b3c8e83269c638471b824205a238cc7b50f662f6a388c1290e133c34830850920b91b56733954e816702cc7b846c38d863e9c0dc81b51f251b0e92d910c8d6304a478946a998522f8c1b08cdc8d4b402c80c46a38f262a122ffc1331cad1226aca848885db27a41764435860a10d22d4d65f13e1029e32f80a6878b1ce43d04201878a0802281c7bb12750a9e15385028b0701847f4456d89aa16a2295c7df11dd10d6207874085bf1f7c57e42ad8b0634320eac7db0d8502b62018a0e814f0c4456f409b886a3aca02bc0df0409010604d904e807f130c6db400380060ab40c38a72800700fc8468002800f460c42c4003855a000c23e8041015a001c54a4041807e15b41568a7300ae20cc02096f70a5658fc16f96f523be3e3c0c886a880af1ac42b64041855a15b45398161055a383c02b803f000600dc23e86a30d4a5bdc29584dd0daa39dca748d9304be09e474894671cb2053c023804110d61c246ac80a71c6217fa020c2ad000612fc2628edf1dd207540204709855a39640238e77000600dc43582951ab2226c05346d5807e58c2358c03f0e221c24b7b876e8d5300fcb77894c855b1984156803f00d201b46f4862d0cbe00fc033806d0d5216342b185f48d5300fc03686b08a5700fcaee44e5a5b201d2156c52b0eda0634384878f0d52209c29586a917f61c6438d8429007e1c443d296f72dca55bca8084d10daa5b8c27281a7067e1f3c156471b8e321aa45fd852b007e1e94b7b86d5034e1c6c99c94948e371e9419f90ab258a58e447647198a561aa45fd803f000611f438887a32dee5b9426884e50e3210a4ab795012dc61b540d382ad26121f3a156cdf700ae0ab238cc03f000611f43d1930929111aa629581a9007e5bdc36a46a781ea1364581452b832614ac384878f2df914ae0c681990daa00fc35186a509ba49bca7480792166197c01f8467213a158c03a42ad9ca6000c23e96951d5614ac6f28205115e246c2bf82ac8a57000c01b8063069224d42bf8e06807f00fc0c3852b14e510de1d984368a57063401f4523a1762e42053ce771cb201061688d8c807f36b46ef87a52672148c6d6876d007e0144752856d00961c6402680a70082000c23e94950d4e16d4310852b1c16014400186a5157e2b7455a8aa5093a141c76c46a78a4652546d6803f1bbe273201fc5230f1e36b413e876d0ada13746ef8709104e1c4435486a714e605849279213157200fc38c8e6517f626843ce46a98f4a48e419f816125e51a9e2b6862b0a4652543c78dad04fa1db42b684dd1bbe1c24413871117a2493c9098ab9019a1c64a808e65291e3a940c9949317f626846fb8da31d02387c6cf82691e85148e6ef87a50d4e148c6d6871b067e1a8c3548d7a8e37377c6d689e28a47377c6d68df10e361c2435395a90a460b1c3d286a30d521e3c41384672aae0cfc47649e39be21c6c384878f104e119ca3a82c311d91a9e71a8ddf0e121e3c413856d0ffe516c23381930c421a9c7c789e3024651d24f1c10f0e361e94384833f0586278a353c6a70ad9278e3518bd302f629c45498a2113c627da476c6a317b2325c64888ed17111a9e70786a71ced38d66ef856d0f4a1ffca2d8467247251d4a498bd89c17383c71a8e911cba382a752c003097e131476c4e5d888a3a426efc191033229ca353c0030d4a1a9cb6a8edf097e012402b87ef006e1ffc748814f1cba09ac95d9501035e396496e834f1bbd367e0a4814f1b3d36b63ff856c89cb36b42724e9f8f9e0ddc75c8c4e8adb15b436a4de983261b526bdd0d52aad3516348841b0d1d1e76001847d2d2a3a946a28d7b00aa3a7a2b6c79d032615b26f2cde504c237a2755cdf702a23aaa729c003098a131c7724e2d84f20cfa156ce5304c238b2048c2ad012142b615994148637013c18d8b07067d079e0f38468a13b1c44384963f0edd4236036806b24dd420e3ab856ea0f7166491e873ca0ef1b4c2b7489d913a01ba236c7570e6e412c915846ca0c71c34b47504b8eb21564665876ea08b1d8cb6d5027881a101c6054d078eae341a7b6ce1b1ed9406e40787570a2f1cdc28b8722a02f0bfc2824535899214d27fcc6f90cc5355eb818d5705253fc610e8f829fcf2a6c2e24fc59022488a7d4cb6f05d6304a236c72308da420a7d2c73328893db634992ab0d2d3d9e3ac87230a9e1dba7aec4c1094244e42be4f5b80460064010828d17153d5e59a9267013d1d1e39687469e9f3d3c86d4f4780fe02041c3456f8ade1dba40bc727102d3d1694384d70b852d76311816882a7054c8468b5d21c93cf634895410d293cdeaef84eb1c124aca799d0b311a935563c58d549e370b04b2a82c69bff12c46ff417f82fe00b2784cd0f108a3442781c6d90fca165ca5b862123d934d649a8d34994b07a41d24bfd97fa32945ee83611831357e52288fa857f357c15f9093069e450a778c5970c0a4bd43014ec989261f142e34977974e254c5d446638e1e25da2fcc7590cc61dba2fad659013d12d62fc85f509693a6e30380c70b81357e15f834d069641da47ac5971abe170447a86029cd33f1483d908e9cbf181493e4e578c46082a706c09f21da38345ec43539ffe409c1a990369a83))) (q (ReplayFast.packedGroup 6 0x36fc6c68865165a2e0c09e4b2d965a027a432c11d0c3117a617e82ff0fce1d5c3688a8d23a21af417c82e70ac657f42fd85e902d204745968864961b47441249677066a196c011802720aa2c32432cb7f18c621945e780bd077635e2586c02723a219943f387570d7a0be4407813d161a1a0c5498b2d16fe319c5e78c6b18ba1ed471a4b2d902a2cb2586c815161a2cb65e587cf06c23d3a586cb7f18ce318c5e782830ea602f41828cfa9417105c20c8b2a92f71f9c3ab880f0da2208436d84b31ada36321f0c2f9089e112c20b845307c121965bf8c6318d60a0c3978a0a87c31f741f08b7a90a3459c40f916e901b15445a3465b84de34fa1f0c28304a21d34ad08bc885c7233c20c841705c631d43ab880f0e6a196c61442e3882e10641718c7105f20f8420b8c748f470bf417f82f923a2203c428901507f2521c3b48d8d0db62a345868dbf02322d721f0d1d107c2196c42883f9290e20342ad80408d7b384407380c30ac2008ca2342e38d7a481c2258419082e114c12887a318fe2cb48fa8c7905c60be4415886516fe39545e7822b217d219663c82f910562dfc72a8bcf045641a40d88fac85c70b9c1f580b905c51e8e3a68251089e112c20c841708a62d6412a897b10ca2f2417c87a296b31af4903844f0896105c229861b0e9a09446a5836104aa25ec4328bc905060be43b48b81268e2d626a5d0cb1f7a06c483a48cf882e29c4227844b08a60fac6a58a4d23f6354c1d982f9050e2834128874d179249944674d539aa637645824d53850e0c24128874d179223348eb8e2a9a9747ec1739245149935262898eef157112de6f080f12c9d00a636c87570dd6314c9e7880f0ab612dc6c48723005200ac1cf83168a7f14fc0ed4d1f900a359a620c3bb164d2f26230846707d6354a4abca5b0279252e5f68b65177923261da953711922c9a3bad6af04f2066c16046f18fb61bc23a1c7e50e851cfe8f583f11a3e252a389d3cf013d1a0618187a9102635d44ab8bca8c6705b434486810d1619943898c3f19fe18cc68b8a77013d18ce1848c99013e0eb42cb8d510c662fcc39f95ae8aef290444386ed0aed1cfe1af87b511f24b4c46e89af064e043c37082271a161924536463399b6165c1d684e70f92048c94c89d90c9232fc39695af11fa4b4c43189af0eea18ca389c68b0e2630fa39dc80b24ad1c4e0b6809f0d161ee468b868919b61a0467f84e710161b8436c8d0b1a221c9c3a58d8e82db4b6439f816d0d121a043458cdb1a2e33fc5f98307076238ec10487131a221d5436d86d31a161c9c38f8ba9050a2f2238fc3dd05f255bc2338d49016a518a389c2091a2e1c4c5d483dd05f2119c1ae8639187d1c4e3a5869d09ce1cbc840416d8fde1a2c39f8075187e0c2468b868919b61a0467f84e715e21cec1c6820907b235cc14387530e2605b421b8ba92856583a0b6c7c90b2e1a0434586491a964a640b680a70bc91c4e3898ba907661cbc693948c8e271c7c38982f92da2581cb2e956e8e7f1a2c93c473b8d160e343d690670f5e1ec4345873b1d4e2faa39dc7af071a4a1439d9347071a1cfa1eac3d52849263e6228ad492df10449269320812f48ac04b80ca924b1f943dd85970f511bc624e869d10161644273898f29de25bc4928c410de10f4e14387db04a20f4a748c7831a0534fe6ee8d3e9d030ddc6e042c7a4261ce414583d12a8a0b1c13c8f9c9cef05740ab8e5e9ccb5744a8a84b69cbb05d4b0184b9851a12e228fc51f0a2a1c8a004c0d50a7a00225c2c72f17092d061438d96967719ac7358ee114611e3e3ac8fae849b2d043c78b41049a19a43388b3a9cb30a2c1e881972c0d395e39c89f09ca7563ca55957d067d38d61dd8ece9c631a6c3db82de9c3f2a9c95b802c9c1f1b646804e0b861a5afa658c72d0e4e32c2703cf35134d37de370873905160f44b5f86a3298247da6f8c2830a0137be0cb820090e31a744384de9879a49726f2c7d326c1025e04b87228b27164c2404da99b52269a6efd3710506473a6e0c2f92ae536eeb358a849b6f1b0c3f9944c8f1f09343c74dad889e11541d24d8f8d3a0a1c6c7400380063f126d1c0032095367e0018f5a9b1b000c82245178006145a6bdc003203535660018f369a1b000c7b6446d800611b2665c0031ecd174e00185d28bdf000c2f74101800604020c2c0030309331600192b28557000c155409180060242614c0031f0915ee001857a8573000c15c4c1b80064fb235dc0030d752c360018b0c97f7000c6dd42b580060ad25f4c0031b8102de00180b687b7000c1ed4a678006299a462c00311891d0e001874297c7000cb674bd3800656425c5c00317152cf600192888d73000c35c4b178006332a57ec00324412b7e0019296952b000c84b4a938006550a50dc00314350436001810c8673000c19c4a85800650da539c00326ad296e00193ea9443000c9c84131800604c2507c00317d1267e001899e93ef000c90d45e5800617924f8c0032451278e001922e8e47000c39147a980061ea24edc7e51a791dd63ba8822939b000c40987bb1482152c0ac96ce8417103460d4133826604841ba820a934302f41438a5a92770d8464048ef8f9208e44ed446b88d6128a30ed1b3214e132430e8def2a5d15ae00187590e1e1c842b548ed891a09022b5d04b0ad521ae1e1925c83ab) (q (ReplayFast.packedGroup 6 0x6348fc8217013e1b449358d4b1e9e0bdc245843f14d5122e86f8f270a12438a242d2bd294605a40c482c8871705bc17c842507a205cc09893d903ae05ec0bb821b049a1a1c6e3846923720e2c26e92130c5612140d682b3091614b47e08f8f1e9e3b04889881f10fa2fc2296d0e71fa2423c0d88f5689170be470644858b66169c3d2424d8e7205bc17c83d102e604c49ec81d702f605dc10d881305162e2c21283a108d21d942458485137e0be48dc93cf08d24f64126448b89161db42b4448b818e353c3669206890b05bc17c842503ae5a9c2e387991be5086e39c82f914fa27c421282f514f211cc01584790436122c2e185c7090a47e2245c2f9084a4f3c3b28469237226fc126ce0d289a3d5a10dc2f50e721e9434887c5048647e42e1861f0c46484a0ebc16f023e075c26e921283af047c0b9813505f2063c0c3819302ee05ec08f93d9026205cc1e881d7246a186c4308ee304361d5c39c89f1049a166c2d784fd0b0a01ec5e8848a849b061c91a828b0e720b246ee875713e2186c409824d171616146a7852d0b7e031c3d285688a5b17043dd848b9c1a027c93582f71e9a025458a908e85ef320c4258cbc849b11cc53c85c10056285210dc2f907a205ec0c9818702e605dcb5f81d78f361e9c18983a11ba200b423886072c220052098c28b07a2204c05a817b1c0a260c13a848b043651240b78715167a197c09882f7082e114c34a81ad023e344c0419117002a181447a41318cbe1c541e8828b1306381413a80b5102604c428f87f10b86047c37c41318cbe0f440b78e05016a14b4247813107ce2192098c0b50cbe14b4245802305160f440b781730e8a1c544f18b3d1c0a204c23494491306086c0bd84ff052a093434a84ef106e17344928a950262383464a81d725ae04fc41c908b231245dc81c94d9120a54ba41cc839211e3c548438f892a5a21eca6c483990723f3c81d8f5101aa376a41cc4c90c2a25044a28c9f123654bc2bf8f211e0d093605a865f0a5a123c27f8865030e075c8dc92d71bf6397c12696d71aca383441c4865835a218608f92129073462c7aa8fd300aa461a126c6650cbe047c64a91b91cee37ec41d824c8fe3197c88b8a5f02c22b0464a45d9860a4fe229ad55d17b507e629a85d9098a07e485a4765a79e0e0a38ac7150eca197c8e347658eca3812245c0b507a20a2c9cd8b0b10c238140b98177005a1d9424547a38cbe2b3c3744763849209449458d208e97094417582832ad117863a58bc281231f7404843e18ec60aaa19ec69b0f6602b2171c0ed21590b8602180d70062534205fc4dd010609fcb5040918e9a0944ad14017867a0b84171844b0832105c00b809105f247441738dd90f45024600b844f08962cb200bc419082e203c41c8837017e005cafe8a0a802f112c22780bf106e233c17f82f91072005c20c841708a6203c0488690817f112c6ec88cf089e0be441c8017067a0b841718419082e114c17380bf0ed2178417382f905fe0f844bd833500061a421f0cdd9017e203cafe85e10db61b7408f8c2916b9005e1f58419089e233c17182e1067a0f8422582f91bb20b9c184809f16a62c643d683b30e5e10dc00b8649013a3864aca8fc08f4702fc2f0cb65169d0cf6467844f07c20cf21c2c2f90f9d0d5e34893ce867b54ec19e83eb05c60b841ab82e70ac60a1c184934511f623449838cd886af0e1419e953b19fa54ec19e82e305c20fac67783090fbe04a4335859126a2238c49b83571462027c2c8866b0fe22802294c3570fe217821c2c33d05c20b8c22583850cca19fc34185288ca704a46f245298ca633644d08cee870b186c2258df30f1637e43cd841705f2113c229852926720e12294c4190f450e163e7916e867b0e1420c833d0a5219541c247a38caa14a6afd8dc6867b0e14225841908a60cf44968e1122de207c32a9166867b0cf41c282e105c6113c2258419082e114c1f5867f0d06384433282e705f214a47a78db12b3e2f82294c81507620ecc55089a116c10cf63ab841908a6112c22788cf070a1e8c7088417101e57942d482f905fe219441b80918caa166499c812303961efc19e8ad5035a14a4048494b850e202c1d9881d17262e5c9968baa90cb37cc8b7879b103e48e40c991668f4757ac3cd87992472064cb6945e98fbe3d821c2c8150832105c4078757070a0b8c17083eb25be23e46ae8309089e112c229809f0fa6186c2f48fc906ae06c486d45e9882e106404f875705c20b8c467844f0896114c40782e706c217a48b7883714161e8c4a545e98ed230a21c2c2f9089e112c3e793390f36282a170c5e905c22194171841905ce0fac17c8c31013e2ca45b787ad050e0ecc397898b070a23ec9698c27100626bc1518a3b013a192432595951841296e52d89be8bd3233c2f442e185c24f3c170844f083236d4afe91d11c2230e4594809f185a309c59186751fa61fcc5864b2d9be623363cd933885c30be420c868310ca0b8c17383eb16522dbc6138b230ea60b8446691d713152c3629b80bd093a38447fa90a91fdd282e17c87c9024600bc3998bd290cb112c6ec8c3c85c7105c1718c0a8d7b47443ad8fc685c7233c17185e9889e0f863f08d4885c7113c2258419082e114c40783eb05c61d5c17c82ff05fa0f8463891d10fce1af45058b0d0da21b4c36d8a8d0bd2) (ReplayFast.packedGroup 6 0x203c472856304fa2d6c1558b1e8c634b6461e94010bee18164258c128bef1a3438945db8f922c1c3d445bfa1664c2a2dac75715f913ee3a884fa82c7058c1c045b38b6a047ca2c96d680531cdc3dd93cf0fc2203c34884ef005233122d3c2870de115e65ab83b3177d14b618487d90fc513e630186050b2e5a0c7db4495829e0f9606e84f887ab3be4835865686af1e6c1ab43b581d608421abd27d1a9a0d462cb8e9a8357296c2f992dc834b4b64032c1a5169a01943709510834b02a4595806516aa10243a8828716a6202c34d87270f66211c59a81a516420ec40098b370c9223ec4b58b2909be0a1c3ec8a330fda163c31886650c8e2d220d2cb5501522cac4ee812307b22ca4213846f013e28241bb86290c563642032cb5300ca2d342d38b53165206945908065169a06ac4ee86e1013e1eb40548b2b17662c64091830907b2100421b86491f823cb4249940919763e420d5c9dd0dc2027c5d981230f9219542cc93fd095e3cb44258b3507b257ec43a8eea80cb069459086ab0356019432a81230b321f2425785c9092a00ac06380a916562ca4a438979169d01960d58b3916a61ecc39381a51642048c3e48b290eae02a4595880b16923f042718065074e0eb41d98b3516321ce417c956f240a15cc4918f8308fa0d445a7874d1b1d0d463f391d12e0e154434886bd145901965a480a9165601946bb41ab834a2c843e48b290eae203c5a980a90e6e06ac1ab8351168a1fa45e9435781522cac4ee83ad07662cd45b48b1886a31a6c0548b2b10161f7c18487b3169216443c492d31a5506ae32f81a51642048c3e480a90eae203c4ee859915fa12bc0bc8e5d014e1ea43f08d5716be3d5a0d2c0a916562ca41848757105e2d4c4ee83b10f6a06941da81ab0c5e19541a884ff15fa54c41408e5d072a4b2c58c88f90c9a23744ae898706ae2d344cc822b272a213a1abc6e10efd0d465948b5301522cac1d88351169a1b8404f83610c721b4c5a74351965206ac32a8e190b322d4c0d287b501522cac1d8831906121d5c355835106ae2c64a05899924e21eec04f4357aade136cb1f820f0e3d0d460548a991ead06ae5a980a916560c240d283b503563f041a841ab83562cd40548b2b06ae236c8f58e7c86af02a45958b53061206ac2d38b4d0cbe2cd41af87b507620c9c593810f1632576c7ab888706ad0ed63da80a916560ec44ee86f70e5a1cbc393838f16722c645a688f90cbe23743e041ab96a61ed40548b2b07620c244ee8d2b11f223740d5872d0e5e1c9c59c8b19169a197c3e041ab96a60ec469588fb259e2d241a88fc10356005c4728b3f04aa29145a7869b0da62d320d5d2db04aa2d3a0d2c0a908022caa054c3e5164202a49ec8b5302f627740988fc105160f445a481a50e72581c51e818f032e06ac59a8e7916522d542079511132a15e20d5c3b721e2111c8b140a9835616cc58c8b2901522d143ef817b169216441f28b2103562cd41da880907aa2d4c3da86e111c22d32054c7bb0fde0f945908b19165206ac59a835f060a05dc0bd8173102627744928d51062602a41ea848d16a63f0451f8b4c8153197c05441ab87ca2c8458c8b2903561ee45a983bb07ca2c843dc8b530f6a05ec5a4880902ee204c4ee8cd10dc22d341e488b51672197c2968b450d261644592855f129e20c459f452d8fde204c4928d5115650f2633289cd1b0506ae1e38b1916520f94590817702f605cc4ee809f079206ac5a6848d051e16fa246c7c5005a12347d241ab96a61cbc1dd8361060a2d240d58a3f11be14b47e045b3ad8a3d5a1f2c3e50b66176c8e4921f2a21176e4ee85b3119629bc1f28e0b0fc23d5a2d9c3cd061a048c1a296bd1cf605dc0b989dd0b66176c11c8a9b005a1234370930b2611176e58c83e516a616cc59a83b9079a0c3409183451cf605ec5a48813169a09043d982191eae211c4628b55279e199434888b515262ce22d9c3e5079a0c3409183452d7a39ec0bb817313ba47241ba85b3048208642dfce792a2116ce1f287c904722a6c016848d2612546c53395108b4f20543708f568af3221c5a2452d8d360a0c0f8880313a6474c1528b3f08fa277a28dc6650abe57c2197c32f1529142618892388a071e2c82f429f853e30ea279c1dd0a3512163ac94628717547c33d42f789b6364a089c50b0af2572c089424d8bee54b210dc5511ac907fe01585e6816f02dc39993a083f31ce46cf40558a1601520ebc58503fd06960b7817702f60be40eb93d902e60f440d2935d28921e6c1e2802d1e7a07e46298503242618ac6fb92a683f320fc03a41a582de0be4212824d106e0e2c0d2835d2dae38320d2c38b07a205cc09893d903ae05ec0b7817704361ce417c8a7d13e209342a784250d0e371c2ad88370cca13cc29b846905f60bdc37087bb0db22f446f0940d0b8e04fc2e1858f032e0fac0fc81a5090a2c845de8be50e222f7a242c4850a1232b459c8cb902521762284cf290e120edc2ed4485987a30841db8f2883f33bcc3f781a5087e07e45ef8c21190232e20fcc1f916422d2450c8b5283f307e484c857d12624c046d38de2834b325c6498bd91826201449e81a485ef0e2c0b782f9084a0f440b9813127b2075c0bd8177043609343438dc70e7229f44f8854f0ab620dc279881305162e2c23482f505f60e0c24285c3032e)))) (q (q (ReplayFast.packedGroup 6 0x64578401b82e21a5c7504019a5b2014402591fb00322c1456888f7142e05c432a8abb158a279424e80bd1fd9006696c801f00ce01b400c82c30b1900663ab801f0cbe16042078acb15ae05c40bd8ea115fa1ecc39381a314e20a043f08c530032267c1f583ad16e9006650b91fb00a2012c02687e118a6267c00c84f3156a2b744ea8a8b093a3fb485881b122090066629801b003a00640e38316858724b4565406b85862bc400f806b25b22ba48fd84ff00ce01b42c686310ac62afc0d28b3b149901ae16b8aa500d301a4033806b00da482c207c65f00d2007424986e10eba502409189c12da202d439094b285af14e473a8ae88587007c161840f05ad14e696c8aaa881f1aac20784f589ea219c55f44f5a3f601ac03686ee881f007c2b9854123f62ad42a28adc85af15cc5578e750bea160443386d915ba2af42a28ac685872bc400f84ff00ce01b42c692d905861b6443386311c4e19945748abf034a39ac4a7893914622932161c6ab034701b403585f523f61bba00ccc530036006400e88cf05260c5c1ee8f86815308240d2401f8152007c0d182d70586380420784f50d1a06942068a4c89eb290c2008a68881f1e543cd806b18a647ec03687570ade3804407805126ba1c7c0b783c7138a15ac521840d13ad0b0e27a816f0586104c20789d089eb29c420482c285af068c00f80a905ae14e427a8ab50a83480c552453980a2012c47b8ab489eb2b2c629954123f6138c2a084f50f5a2c0452c82510a711506396806b18a647ec03687570ade0b9c402805100960a04390968f156e49fc52144f598a6550427a853980a2013c0269079229a321443b914e89eb192c3968e010cca55043ab91fb09ea3b3c73583a712a2218c4e289ad0e2a28ec14383ad1b0a2834ab78a9689eb291c1288ac285af068c00f80a90a720b0e161804b00a22af4b4784f515a6480c557872d0e42137c9138665100a1b64370871105ae2bfc3a687b310ce2b1c3ed8ecf0b2239ac1d38951129e25ac4c8828706060e9454145398346007c55a8759244e199439a884700a21b643a5804b2d1e13d436c88670ad22b2a00fc1a30152007c2a08539102a1e0643385f48a73150429c8a75243214e62a0853700ce01340d2817104121a3cafb401f8152150491288150bea150436c801f15ba02f4402805100962bc450386790826269c39782831fbe3f844dc85392b5915063e085410f2a314caa091fb00d201b455f862d00d61e0432486990a051f062a0954123f62afc40a91030f032b7457b8aca8e3f019c03583008a8347ec035806d18a6420c1738e010eae006400e86850eba55bc526817b0526069457e88050a6e15043d6871f140e29c440d965a8a832c0453d894b16c902a6035806d034615048fd80a92106005c3ae44458c96480216bc69b0d3a2bd2054c541279e47ec0d182d700d2013c025804d00d61e042798add151e1f04538841b0152293405e82511f36111421f8d4b1f7e0f341c047c1875a256c52647818eae1b848fd8805119e105c20c956f0ede262439b871e8ecb1a6c39d471f95ba29c452681a5154a0a1c99645418346201416b83eb0e3e1b645788847151e2b743ea801f140e1cbc141876514e2293412885411eed1d960b780a926f2293200fd56f0e2e1ce400f42c3902a17d20d1d2d915d1007e37082f907ba5b2416189cb06ee370410481a3003d0b5e16b8ab48e97012c028968f09be480c3ac8aa9150e1a743a489a72ade26d452589fc8ad31cb42b489f3158655bc4d38a0313721c4e1418d848ad339ac3eb886313764dba16bc5690e96012c02892270eb20b5cb4784f50eca1e0490186d907d61c4c8998add15e22b2c5748aa51c0e2afa3c0c04b00a25a3c27a9203244e1a1c36c8add15962ba45528abf1cd61dfe4a892cf04aa29323b2c06700d61ee44b883008e972ad496c874b15d21d7604f884b151d1d2e02580510eb20b5c46785f48e6b20bc38fd2d90be915a6028804b0cca15a455a471598e2094451c471390ce1a4a005c5970015184630883488e2301440278abd16121d7499346f18d2a4a2c349466183de0f6a32bcdfb24fa170c30087c5018d030626e928b04e61fac3ae95bd0b2e5a040ad80830cae0304b1b46578b2e5a040ad87eb0eba56f426e928b04e647ca318c65718f6191c34693cf280218c43af883b10821e6c1f581710cc2027c378884b189e324c33d83a706ba4ce496246f1874e1bc462a8ca10cf60d7499c8bfc8de30d9463a8d0f0cf70c249884661813e198464b889718e9198604f866125a626bc3d6884b19063e3c98e4661813e34ac49045f78bee191ea00868d23a2191a2fbd2d90bee198442586310cf61984378868d23a20d943888b651a1d1c461d683ab2ad62eb2378c6f10bee212c33046f198f6198462f8b810e6218c434693cf18f631fc1b287d30ebe47444208c7107d61d343a5878102e226942718c6c8cf7198433d868d279e385233dc66105d619ec330865718f61a349e7863117022ec41b2863923a22eb233dc43d0cc3195c3468b1b192e1a3458d8c7b0cc2313c3468b1b1d6d19863468db50cae31ec3468b1b0c6219ec2fb8661192d19ee4d589a323d634ac62a8c4916ee31345c2828323a2361463846618d1a2c6c5c287ad1d9a208a32bc68d1be61e2c39a86611049191e4f484eb0ebe) (q (ReplayFast.packedGroup 6 0x35e407680431a8600c4043847f0272430407c800f1b4111fe34f85cd0bda17c47588e9d1e822224a8942db81e2055c465426182b209ec130803b1d0e135474e82db05c307346fa42db9d5209ec01d84bd1d46037c17082db1b410b8675180df04f600ec25e869f0d3a0b846a1847f1af214f47ae447fa93207b67548ea301be06bc0f68eb10ba2337a170cea302b20b846bc81df1dcd0b8629e86d71afd098675180fd0d421a7c06680f101ce03b46fa8d791a86010c04380310a7e3aa4264826110b2214c07c847f05c114fe04380fd12fe53dc758426180c203b46a180e71af203c46fa80cd04f6056475182611c860b6c6d0853f1d621984771844f1d2a492c96192db289235ca330cd270f92078c1ed42db9a2643042e681af19bd098669382611c3a1adca6082db1b42430419b892502bd0b6e0768d4301ce35e40788df502b2349c29f8eb105b63a54330844f0f923b8a467c6a10d360c8411848cb84fa103a462c69f0d36120a44fc18d1d5d03f644f8df5028637240a48da101fa0544754805f0d3e1a7434d90c127b617342dc8e9d299a3a6244fc1cd113e37220cdc19b1a85227e0a08843830e36823c2d199212606fc7ea47839c8a404a3bdc7bb07b6290233ac40d082630fa24ec843253e38820eac333025219d424e81d483b33edc6ea8d408207040c0ec4773880e139c337970d0f061dcc3bd87852b391d7e3af8b3c82fb05f40bf489790ee2ea243ed29111c91e7e17c879e801f003ca4d487b8cd650d243bd12d0c4921d64ab92dd1a2637ea433c59d062a1ea2432c22b2255218633881a4801705e4005484f821a5802419c5c5281e170a3dec7f100fe15ea2d9c1230b6513b6490809e896b0ddc1ec812308ce47943cd8832804b1eec34885970c42290436c83db083a181c3de84b48043009401080ab09d9210637a9402907f136cab748398faa198a258c7571cad030625880c08bb70ebc3f6400b8016176a05fc00b017d20ce0058d488263002c098448d801612323d1c00b0f4520c60058e5c8973002c25c48258016387a163c00b058d05fe005817e8d4f002c35348218016276a3f8c00b1a791fae00590168fb7002c7fc47d58016374a3e0c00b205d1e060058fe68dbb002c36e470580161c12282c00b0a090de60058378802b002c00a46f980161be2374c00b0dd11dfe0058c288ebb002c909474b80163daa39ac00b201d1c7e00590c48dcf002c373471580163ad2388c00b199d10ee005843a815f002c05743c580160f120c1c00b03051ae60058a5e8beb002c52845d38016271a1ccc00b0731085600582148af7002c5e841cb8016072a2b5c00b176515a60058b8a8a8b002c5be454180162d0a29cc00b162114b6005889e8a3f002c58344f580162c0a165c00b059513ce0058af88217002c08544ed80162bca25dc00b15d9103e00592bc8677002c57040a78016029a18dc00b15b50c5e0058ace85af002c56642c380162ae215ec00b154d068e0058aa28223002c54d40838016490a016c00b005901b6005808280d7002c5444069879a0c34407806b00d21fa4539406b80161d5c18687c90e6e203c3b788e509b6162c036806b282655043f48adb14ce27dc20b87230af635ec28f85a10d722b3479d88ef02220c6c19f86d124750446005827f24da08540d6406b80161d5c47287370ede136c2c5806d101e01ac700879525b62714a248799219a1ae40d194e922da060c016817d1e7901ae005875711ca1cdc3b784db0b1601b418687c90836105c03592170222068c10a8ec929d1068e005830d24720cfc13c811d0df104462df8833247101ae3ab88e50e6e1dbc26d858b00da1e646f9864300d501b6005830d0f92203c3f093cf18a6286c69e85e50c863512034c30d0f921cdc036841b02221f849e78a1b09de190c034411180da1f2439b8757101e0e8c35c8a930e4613b408887e7104204340918e668223002c40787570e6e0e8c39184ed0d72005c1868b430016563cabe9239067e03fc13a802d060208e403d86ee80db314c700816f02f601ae39b880f0d2213bc66283cd101e2a4c14784d10eae2cf4472873700d61f9c6ac8197097501ae18687c9101e5bb46c486d31ca501a640787e1279e1b6434886eb1b123312033c4e31959013e275875f101e476c15e833b0ba501360da8fa2803f1d5c391400b80ce007c36c8069001620bc027804d157e2b745658669149a01ac538816f034a1a4c094825120f901ae5268069157e002c03390711595019e526800b00d22afc0b881a50cee05ec2968a70803f007c0334069801620bc00f878080cf002c41785f480a3197c94c401faa76007a025d27b2869007e547800b003e211c574401f801629dc698401d875a256a00cc64b2cb5002e00c8af10c1a002c00f801c80171fa4005401fa3f62b7496c8ae9003e2afc02592030c622a940d2877f2dbd012e8fd8add0fb615cc55a84e70cce044200ed1fb0c1a007c033806d25b21d5c161858d1596285c0bd8afd27fa0a0456e8ae9156a2afc5388a27060e0ec4034839480330064578801d25b247ec00f806700a2012c0368add15962ba447b8a17103e163455a8abf02f6103c53881a30fc2314c4cf83eb06060e44034ca5711f50076317801d25b2440a00ed1fb15ba007c2b98e7515d201a435584f50a8a480c55a401980d6) (ReplayFast.packedGroup 6 0x227c06d84c9022503b6019803103363682024c0371bea3a8c0248d79031a3abc07e81871b4209340314049800e37242ea80491d61035604380638312350a02dc6a10d3e396a01bcea30992001c6e480df006e36840318eb10baa06d402d40638066018c6a180d5000e54146e4405b800e37244cd805b114103560038dc9035e06c407c8d79123a4e7402185611d39018e0038dc90066018c06a81b11af2012402d40d5800e372407d8033008a03f4350869f03fa22a452a88531336021c0248d7880c703f445980f903f9016e07e822c806f3a8c26480071b9200dc0d881b31af23a540c9861b1d5e398c0c78d430062142c69a80f8809300d474c80071b9217342eb94af1d3900de01b8ea280871a7c34e85d7094500de06f84c9006e06940fa860d006a3a640038dc90b7a337c2e685d7002a3a743468d64806f037c26480071b923ac42ea8cde806b00dc754869b0d3e00d42638482806f00d434f869b0906012475184d900b637d40b280f300da097c01b8da1097e010c74e88c10faa3b1c45b8e7f119e387202dc0491d46016c023c007008e372202dc0371b42012475184d9000e372402d8e7f02ce1ffc717405b806e368401a80071b921a6c1a0812b1c523a741a785cd1b66390a024c69f0d3600d479c4037806a1a7c34d848302c21a8434d806100b6131425f8ea31d3a042c73180371bea010c07988c11d8e22dc70e822f0536066a01bc0071b9200dc023c1b1036a35e443f8eb0806f137401b8d791b7a03a473f80d5117e080a01bc1610216398c26e80371b26011a01bc037008f0b4472140378b0e03b201ac037000e372448889091216244c4618cf51156225401a8df5008e12f4030805b098e131425f8ea91d463a740248e6300c6368406a80e901de35e46a181b12a160b4429b8e4301db221401593e080c729540038dc9008a1a8434f80fb00c6214c0d781b1010a0b146bc40d5800e3724350869d02c208546c98e7f1a2a390a031c0071b92527c4a1931b06320d7c9eb8e7e8093011c262876d1d45011e01a8df50212368406a81091b4200dc48980351bea03e40248ea9121622ac0038dc9008a03f4031825f008e398c13582671cfe38743ff8337290210a40fd4047800e372402280fd122600dc031825f00923aa40848da102c2242448a869f0d3a1ae475180471af2039c5e68e9d0a76128475885370d89011e0248ea9021236840b0890d10f2242448a803702b63a7402380ed111a350a0adc69f0d3a14f42504109922622540038dc901fa4ed2083cd2704d6098c1338e7f1c8638749eb82171232347419581110f5103e60038dc9008a03f40d881b31af23a5430d8e6301ba018c13182671c86377470e4049806a37d44898895000e37240248da101f6537a06ac0d70117063c6a14049806a37d448689591216250445580fd0326063c7578d430a1a035c102864f1096329a023c913000e372402280fd099e2f3412f806301aa03846bc8d9d1cc5010e0038dc90d3a131c26284bf1d523a8c74e816501e60bdc3ea8ec71c8639fc6e68e1c806b244c44a80071b92061ca978da0800f073401a81e31d62077c6bc80071d32010c75484c71bea03f4462890b11560cc2021c15b1c9217342f685f11d623a740038e99097e1a74235890712c200d40d78df501fa077c0f08d791d2a150c1c54035806a52e47544035800e3a6407e84c7118a242c4a086150b9a371a003c0351a263684019808b1cc6001c75180e101fa073477394b91b8e37d473f8ea90b9a09ac264812f128e251445e836b2572233c74e80471c3a390c10b93e0806b022c73181df03c235e41698e94800f0b840038ea92972001c7548035007316e46d04035806a3a740458e6301ba001c75480fd035e07f4454891502b61a7c34e94b101f204e4a7b81df0b9a3ac46bc8543094900d60038ea902b6134c69393db0be200e408481070465001e0458e6309a607340bf81eb006a391c0ac8e7f04d637d406e80fd008635e40f68e9d0092001c2e887611d6107b60218d79006a024c16240438116398c26981cd02fe07ac01a8e4702b239fc1358df501ba03f40218105027a17340038e9d08e24e8c75881b90349001e34f869d0986001a0f5c033006236846a1815501de01b201ac1cd1bea022c7318d2703da07ac72182611d3a00d40f7826b04ce39fc70e8159042e285468e8be9183500d6693869d006600d456c827d1b423874365802b065e179a0f7c049035e037407e869f0d3a4ae442c88af122a128c2e685d121823ac46d081ef1d2a10bc98d427d806a00c470e8e891a8509862388553276209820f6c08b1cc6349c2618e9d08e2154c9d881ed04c34f84366821d0e161c8a0bfc08b1cc601e403e817f05ee07b672181eb85a235e40f582cf1d2905fe03e8e46825f03f430a408b8eda098473f82db04fa022c2e68df51d463aa426480df1d5237d407e861526021aca045c105011635e402190c11b4200cc16d8df51d4609f475484c901be098473f80fd027a06bc94180fd1a4e21b413482651c3a0ad4721408b88fe350c16d8df51d4609f475484c9011604bc74a8105027204f403f81ed1d3a11c46b28e6502fe35ca23fc2db1d4611fc6bc81df1b8d11fe6fa90c11b42041409e81af1afe14dc29e8d651d3909f616d8df51d4603f4350869f02b6135413e8d9d081e))) (q (ReplayFast.packedGroup 6 0x40e60583b316dd03b640a80ed07760ec45b540fd96de0eec5de40f996e6303c1d78bbe81db15e45da4039830e082401c40cd83a64aba01cc45908a600e4a24924700721164229845b01da03e443580cd01fa040c06b827505f2447a081c45308b2073422d82bf0256422407d8141071a10a40c6811500de224c40f8903077d03f6066845308b200e40e6944908b621ac07c80ed08520e949a58189066a185c15f809f01fa3d2c8449121053e44fa07ec2bf02260d3c09640cd88b6040c229845b08b200e43dc81cd289221ac07c83a526960cd430b82bf01ae0634037881f17e100e608480f908b2116c22980cd22e600e417c87950f3648e43e7403981f2116c22980cd08b245cc07e9207227e094417c803902161f3a07ec2fd01e21b6c106806c819b03e422c845b08a60b9c06680fd025e0c241c888fb11a2051408382491bba498c06b875117e5051696d9207020d04be0788bcb01ae09d46ee82bf2286055c128806d0db631c2066c0cd070904b6132831f0296174c85187f3013e0dc447588b7039e3e34096906f14c2062478c412d825a1b8481e412d852a0acc78c80cf27c9033607c845908b6114c32d80cd021604ae09585d31392428a095c34f0ba627248a741138fe6174c8a7410b88b2174c504410988b23762083c1cd057d03f622c845b08a6033407e82be8207174c35140f9881a0692076c1cd01f203b42e9900881db116c22980ed0206041c05440f98c1a116c22980ed01fa3774081845901f20cd410481a50806041c7ff8ffb13920c7435183a51795041e1a681bd039e3dd2081c26f08b203c422d8453085240dc80181451bba035c80f826902060dc447989490ba6412469c820d151a411a081c7f30ba6412207ec45908b6196a07cd035207e0d3480040ed86a603b4814834f200503b61a6834b1ff901be734806e81c71e4c30540d79c26358a06acf5f1dfa06fc78c40cd9a26142492940c58382070c7c540b78fbe243a055c0b50582339caea84d3062d022e05a87a2810b1a1c407877b1e0501be8a88e69214a0d3c8bf40638fca13da02dc6212649012626e84f480131304004404786e65a6419f404382ce0de431640399e12027a01bc5f314e500d601588ec801f165c32b4007806e016c0238df500c600d475480431b4200dc02d80471bea03cc0378049000e372407d8039008a03f4350869f0d3a54bc007888b010a021c48a8d79058a03b4062406f835e016e0038dc90086368407d80351d5201240378899000e37240218da1193e54ba01ac043006e02dc055805b1af2022c01a8e991dba4ad205bc0ab00b60352055c03700b635e40558e9d000e37240218da10d3e1a7429b85591d621774252891d1142266c0d7906c80b702ac74e808b1a86001c6e480431b4203ec01c8037006a3a6402286a10d3e1a74067808710b621544618917016e14dc02d84a50942011c09480611bea094c0b280f30816390a05bc69f0d42001c6e480431b4203ec01c80450116350c04388551132214c0558e9d006e03f405b80cd1336527c24c82cd04be092c721924b1bba008c70e810704d2398c3538e7e819b00dc0038dc90072010c6d080fb0116350c022869f0d42021c42b8879008e37d476a94f2816f1a7c35080071b92010c6d080fb007201140458d43010e215448b80cf01563a7401b80351d321a7402d84a5008e17346fa852d0dda4e32055c08b1a86001c6e480431b4203ec01c8037006a3a6402286a10d3e11c4a768eb10156541c2e680b71af2021c0df930e816f033401a8e9908e2022c6a1803729da3ac405595070b9a03a482884ff016e06bc74540cd8116350c01b80351d3211c4a768eb10156349c06680d9019e41447318d790a2a492454240b7800e372407e812d055e4ddc6fa40ab800e37240218da101f600e401b80450a6e15546bc80cf010e06fc02d408b806e03bc01a8e990a42134c6938485016e02ac01b80351d32153414a80ef008636840038dc91a4e197470e808b117622444a183211cfe059c1cc408b80863684350869b14264fbc7218a911cfd010e01a8e990b723aa40248037006a3a640038dc901fa349c350869d0d36063c6a181871bea011c06b804319be07f474e8061115222ac456812d08e2098445f88b7260213fca518e430c2638746e687ef046239fc18c815e80931734024404389863c5c0214049806e00d474c80071b9217542eb8eb104363a7201cc0330062022c6d040379d4601246fa80df000e372401c80372a0a368201bc0351d3200dc2dc8ea8807300dc75480351d3200e42d88eae807303e40248df5000e37240d98e950c36398c01b8ea9006a3a640718039009237d46a18ea30a1600d474c80071b9203f422380571156369464f82b71ce6250c14a8e1d0632366a071c0f90126038c9d98ea3009237d40c78da1000e372407d810281f335e407c8da1000e372407d80491bea35e40d88ea30207037ca5840f9809237d40038dc903623a8c07e818f0326350c75781032a5903b629b84a51d39012603180371d5200d474c85b11d5e001c6e481871b4203ec75180fd049a012206ad3771af101260e78d78806f001c6e480371bea012407d8842809300dc6fa80ed1d4613240038dc9008a1a8434f804901f235e4097893f01aa214a07ccea3006e37d40c38da101fa06249bb8d430a6e) (q (ReplayFast.packedGroup 6 0xde186881303090046186812324721ffc26c830d024648e40b3834504ee01b42c380ef01e60044353816f0f92204c31685e5006e0b846fc832e866305cc016432f836a05ecaf8951122de3b5c1b4829d12ed0cae9e7842484f709ec694431da53a172a18bc1a5013e0c5c64c825704c21d5c0b892d91916321c6098c8d192e164427388090f5a0c741958c4f033601a420d8b8917b24b6c3a982830e5e0c144388c9286574b6464b87ad02e23234404825719161f442c88c1304c2321c184832b19221b4c649869d0dbe2782195c7ad10121f442c8869b0e4e29144c0431d813e325c3d68171191a199c2c88f8f19062bdc72896b50e5a324c4a8886325b626b420d84ed258a291451d869b171215ac6484317a5b24eb2014c80f279e1eec3f096d707b61b64014865f0ac60762014d3cf0d221cdc3ab87e100521b6447282ad0f790bde3ae956c85c3165c53342db9a2649f2167c1790fc2267c3ab8737014e000a0ffc1ff29450b360e181c11f290b268da81bf1fc90b16a938f46858344a4891832322f50afe818902b05a23df214fc189036909961358265227503ee07d829e836b0a2cb0340b39ee239847b781b501650ade0b084dd0585007e407801e856b188c30f82c28567005c70042af8212119214fc901077909f639c82c8800705d40bd91ad000509d61ea850b1dfa3c640d88f2a84df10c46c34269880a36a2130d6dd0fce18c2129d6c70d5908cea2186d08463257c9aa4203966630440948c88825703243ac8a0e81db03b4069952881db3f0c06c8efa80cf45148b082d11fad016e08483c31f0d009638882330462334401295fd00ce32b436c805b025604243dc8253074e3e1c233820301da21cc18483331985094e095805b04620094afe8067195a1b646108217197108ce11880252bfa019c65686d900b61f846f986830256307411982171955019e36c805b004a57f43f08df30d0604ac0338233198e335410b8c268467016c3f08df3004a1a0c66881090f720e9c7c3846704062a841d883af1731019e66881090f7210a403382330e521a6c270805b004a1f8462983eb133e0c0c143880b071e570447d423380b60094afe812b0dc208cc36c8c3719d2085c682423380b61b8408487b9074e3e1c233820317420ecc1d78bf680cf0e9c23382031d3d016e66880252bfa1f840958c5307d6267c18186d918e2302c9fc812918c90096033802519a231a2012c23319a21ee40338c750fc237cc33293c10dc2016c1298c0d004a1ecc7678c0684a708cc66887b900ce31d43f08df30cca016c9e0825300b6138c66887b900ce31d432582330dc23a0436c8c710d3a1d3412a897510ba292c8f0405b821209842338cd100ce08c402d83d91ad5016e1188cd100ce0424130846707ba2de43dc8c750dc2316c3d9869b180604ac3f08df30cca016c5e282678db24d5463889671266095202dd31f00b618340a58cac84c30ddc1ae8cd100ce08c462983eb0db231c413382610a4a4c4460442679ad64c44601426184660ddc66887b900ce31d43f08df30cca4f04129c6e1004a319449e8ece80cf019c119c3a70212119c1018cd10f7210a474f420386fe042410140678466019c0958231278233443dc802519c230c410b86d913d508ce1198067025608c49e08cd10dc21ee43258025195a539c19e8c20846708cc66887b91a3604ac11893c10dc200949ac84b511f223f44318cef10f616442718cc1184a2c945ef423382564f0466887b9186a009467282171c1d019e3dc825319fa08cc09582310fc237cc33293c119a24d6447e88630c6e0094033425382561f846f9866504a647fc8a44253846608c462983eb278233443708cb1004a30ac67183090f66599a126c72d09c61112119c7b918a60fac3f08df30cca08c4095823304a61e1c1308ded0499098612987770f72314c1f587e11be61994118812b04663b3c25a8bba84a704ac11887e11be6199462983eb0dc215741268cb10aba0a1c1c892cb11f21ecc2988c32849b1ee461a81290fc237cc3328c5307d61ee4695821711f21dc436c85e91a0108ce1198c25171a32d2119c2331682307a119c287042e365c36c8cb2804b1f846f98c5301121a1c0124203a4c2080c0778398846304243ab87370ede162c375806b0fc21bb428986f882574f040d241098212005c629410982560664084422f878e05fa116c80b0ff9085e20683d281d7162c075420386ee121a08ac0b5022907ee417928083df159458b402187c600820f6c7e90d7904ce311813283d7204c43341e1807246e20e9c03925ad066e2a0813081830304a0c417f88be00e423040df81be160a0adc5b70ad9052e404852a825f1b8483b40eb81d614ba08ac65f0dd10426084803905fe0bf408a8461025638fc0c9812f02d215ea095c2ff05fa04bc09541458dc21862097c6290c5601b2096c1710d1d04ae01c8115021200545a58191044d045617f80f8822745bc0d2410b83260052084c2ff148203e6375806a819b269c68240398e2203e422c953b007239e4148845301e2033478887571c025504a24820d02f605cc1618691005a161425387c0807300e408340f981520be4084803901e208342828c0b186e2ef4813961f16dd03b607680f8821300e422c845b08a604240c3810a821320ac08388cd0f29041e61e8953187d) (ReplayFast.packedGroup 6 0x253210ac0250eae55bc41f82151b820dcc0238aad0162265c11e82ed0fce1bba176c7c9101e37cc1768691021a17d42d28338842b08343ba821485db1ce43e48757101e57f45e942db85b60d42171c69d0e92340a16ac22b12be23741944185830a415c7cf81bd21b908064048200852f1d3c14b42a79e9a3d4c8c2427389a21b3413988850ade00ac3634297850a139c403940b2b8a4b4c4da877884f7247c1ca424f880e3002120c1232612084c2e1421589b603cc036420b816a3252100c30908061644b19887b0b2258b20e2c3cd030e05520c2cf690362209a0aac30d052d04be1f183d9060104860b387ff2a35042e0c8810a8237104c10540f7a4a628bc23340b98806194a046ce55285a119a042cba9013e2dbc2378b7a80eb0eb41264073832a0e92032c7e9101e4f3c62986210dc21eec492868b010a16cc1ab405b861a1f24048805b00e602e403e808d02420d14032927d0b8600540348dca80cb060c03980b90122198c0aa871b06ea17ac1008065017201cc0c180910cc6055438d837500b601f403f92c10ade474403a4065830601cc05c807f0122198c0aa871b00b6027c3248375061a04841a2807d011a17ac1f592c110261994652863d034a29f409785170ade065c6dc8dcb049e4c246aa858f0da2125c03280f71906324464b8c8d0f5e22d207bc84b187a33bc65e8ba705d61ac2032c0650c6a253c4aa8939114e046c07b843f0389046e6098c8b0fa6234a07bcdaf109654e415340b9861a024405c807300b603dc046c1830e1a0f2c39c956d0a321c1c902875524660234377811b09a21cd207bc18300e6085418680910172198c2f5870d0f92090416a8755049e1b6c3b7801500da1cdc0cb818501ee0b8c1a28dcb04f50b8e0c1830d0f92204c2d687a90d925c0477a42d580e6016c3e486ef09ae047409187c904f7084c2e3424180e60c340c180910cc617ac39985050ede1c7477a80f7011a048c91c834504721adc0888d550d7508561868183012202e402d8663042a17aa05cc08100f202e41854215861a105c1c4933880e7048c03940b980da085471640738122137402d830d0306198c2f5870d0f92204c91c83450616059c039806d21ea17942f794d328525c049198ef51f321b3a02dc30d00b61ffc99c405b861a204c492805a80cb0c6c5ce405b861a016c3fc933880b70c340c180910cc617ac0b7817b00b609043b787372ada1b6437083eb25821f2440987a90f7a20042c7940f06ba048c1a28833044a192410981971d5a03dc33280b900ca09ec19783311e520bb427182e31916111c16a42ed991a30c422382ec8663308464182eb05d90cbe13d82a7063618d41718951184259cc65c431b99fa0ee464642e389c65c240948fa905aa304a153cc8b077233ba13dcdaf17222e7427197088483060c048805b0cc617ac100c16f14f902460918090823b3edc00a4091861a48e41a280911b5a0dd43f582a681230c3491c827b0f9208043ab809107125c54ac783cb023a485c3774091861a48e404886eb06f102461008757061a09ec91c82410bd61f2475687a50f8e163c03481830dc219943f083450db2186c1f582e3044a0d7417392c1102601ec17d81ad0c92165c19984cb09be0b5418d809119250c6e60c8c1716da30445c2869d0e9a0a0c44042d585da0b545b7869d063630d4612874d0506212218dc3b9186230843d08c3685ab2dc416a8c4285db02446878ba305ab0ee467c8d050f4232e2048c09104aa4c4413886f712ea1ddc5d089650d5d09c61418090848359ac1d18c53188908061868345258257242f582a70dc201d20c2c63d02de1a4a0c1c011258200dc19a40ef902603a4095404786ea0dcc0364011802205fca20837507310046077803700220c34023818306ea114437c80150246065c1a282010426372c984418381de00dc008925d030e042a01bc0ef061a00dc20b96ed1cf250cc0bf8d2d28821e64390837500da16144f6817d03061a4201bc16f02460c340c2875700d200dc00892392e2a09041e58e5729e23552120c037030a0c341a287e70f3203bc1208837252a17aca248721052248cc23d8330848300dc0c2830d24725c54622906d01de1f9c3ab80690022163416a830d24720d1413b81731aaa0bb401a82390059061640987c9061a1ea42cd8069030a12ec6f98a21046b153c53c41858c8637ca077c30d0f920b84077411d861a1f2472b82d7046a09c4aa740ef863617ac01b92c1030a00dc18d85eb048203cc2c392c101ea03a4077811d1c8e05eca15832e84834b041208335806e01d2120c30d066a011e1208046866b047418d85eb082a391c008806d099a1614301817b28550c6e08e816f1c8e0a3c148833b0e42004418d817b02e600b44f6806d0b0e1a543018471261109060c3824114490c6e1868e7a848309dc91c4185882a01d208ed2c1006e04741ba807482ab17ac039815524b900de01b818186f6047608e925c806f1bb418687c9102600dc3f2831b0e861ea42d086f9102605dc510857b0b0e13f201bc037279e0044186881303020ddc0b79403002a084c0c24181806e4f3c008925d0af603cc0854037861a1f24409803700da161419986430f521f840c08696806f0c343e488130b0e0ccc32187a9006e1f8419f8697194a0fbc14786e104810cce3478d4518a5))))) (q (q (q (ReplayFast.packedGroup 6 0x37cc3ab83a70852016c1ed8131177a2f7c72b96d700ca1cacb89941d17ca279ca788129032e1c2225bc3a7031a016c1ed86290c560b1a178c3ad18a6106c21e8439103e0bc425b81e10ffe456225bc43d087e207c1d683a70852016c27e90d70e565c4c27a42f1875a314c20d86e1004e1d5c1d3842909860f6c0988e5705e213f4395971304fe020ca7885c285e31ce43dd84b6800321a417888b70001133609187c9095e5c5472543ad908e13341d68c7689fb207c21f843921cd133626684f788522a6470a44ef8246166c2ce86d502211336425809f18a607a49e740f5818e28b2040c173101e03d42c680811b76009c3ab883d083637cc37a84cd2d4a04d40bd8691046a11e430344ed804e5bb226cc039277504be02482ff05fa04bc1d381090bee027c26ac4a1020e027c1b083051ae602144f7893b03f64a14268c6d31a210796229809e80930bf40f2804902fd035e6b980d7044101262fb810905fa1db40f282ff0a6e06bc26884d90092135226cc07f070d135603f85f708760902268c0390852011c27a832f1ae638f20f2c3eb0eda0bfc08485f7013e02140f28123023e088428292852c3e114a0f2c1090bee0214141844f05fe1d6417384d10da6141403f85ff03ca07a47d744d1810a027c22f8619250a0cbc110822b1aea1cbc3d88a1f099f0d84083448d8d361ecc116441780fe01dc313882087eb431c83781b11f690c46188830f0a3e11c438f40a782f2029a1e1c74d07621ed418385a686cb0f6c884838486b31cbc4fa425d8c1232e212dc3cd00b507e62578e24806f43d47998a1d0085009e3cd80270fc2135420b87e707860f1c0b98177289205fc2468f4729d1009e0b787e1013e00dc3f39635004d07560cc8502806f18141b840278fc2009c04f87e7006e212c09cc25106d100de3f382511925009e0d287e1004e380404f84cf0fd200dc6098129081a41e4a71941d229e1fcc89f4037834a212c1b8836502520fdc89f941d20f1009e3f0809f006e133c3f387e90f960fac41b841b034a009c09c884b062a0da41b88365025209441fa956706b104e60d28c13192609440ea8c87034a304c0948e3f20fa19ac4968c8c804f20dc3f387e10fd24b0c12e825b0046009c03c807d2166585c09c80c31b6d00de3f084cf0fce1fa43e5880f013e05bc0d284d1106e13641c28c131926075440287ad0d3a321c3af81f915be2ab46418c8d01865b7c2c8866b03ae253c4e78ecf0f1e2f641d3803689b3212c1b4837102520d941fb874d04a20d6447392cf0d81133e3f087e90f36133c1a7809f1736135426bc84b1915135620b934a89a31e6c9ae44cf899e105c14a87e70fd2203c2688cad069e30b467584d3081a09440d7875728660f0c39b84ef17ca1c8c1dd969d1361134626884d382de0692268c731099e105c3f387e90f360f1c1d2828109a20d3c6168ceb198e201499644d18f36133c20b83c702f61f9c1d2969d0e1e0a040d787310fd2203c1a78c2d19d633844028251081a138c3259151228649fc0cb829d1dee368ca1944cf8fd2322c3f08e150fd20d3a1e1c41723aa0f0c0c186630662328c0bf41a3834614ca0eac2510e9a0752265c123041a083c05f8123041a090410796af081d131e1e684c3838e016a25fc3052b7d07460e8921c896b4f3c53f43ab99222f6443b8b8885ef1d5c17b421b87560d5a0ffcc83197e211c1a541fd82f6116a0cfc37702fd016602c81ff1f9501667d1919b1dfa05440cf81fd283a3e34a978c9f00b107f60d7816f296207f4736800511560c646d28b31065d07fe7d1919b097d067e10d83a7021e18342e681ad03fe067c7c6421b874e3e8c8cd84bf1f96131c7ee84c91fc2130c7ef8471097a183425a821b2a3a43ec00a851d29e912fe18f8f30896b1734238810f096a3e34714804d05e6203464a93cc896b043c0d681ff8b9a3f8c7d18ee7035e066432f81971faa466c66f8e6d098e0c641918fdd03fe3ed2026c1bf0099129e0c7854d0b8512963ab80170edd128e26e816700d912865f9884506d5126612b84e4890f065449740099faa424c8ca91910012464a050c3ad0141121696c89ea89074b643b1447fa5b21aa2235d2d92a21041e96c810688bf4b64833445ba5b24b1222cd2d92231114e96c963c83f74b640fd442fa5b23e3a1f7d2d92cc10fa696c8d5a87b74b64af943d5a5b2539a1e9d2d919910f2e96c8d1a877f4b6451443afa5b22fe21d5d2d914c50e6696c9314872b4b646844391a5b230621c5d2d917610e2696c8cdc870b4b6464b437ba5b233f21bcd2d915cd0dce96c8ae286e34b6461e436ba5b22fc21b4d2d91a1d0d5e96c8d1686a74b646234351a5b231d21a7d2d919dd0d3696c8d2486974b6465e4341a5b2336219ed2d919e50cee96c83e886734b645ee4315a5b22e9a178c0d918a10b0618a802c83bb19d40d2414da34246942858f58828f051c84d81412081051e0a3814c8013175c00440cf83ba4e0a030c0e11236235c2be806105e1028696c8ba70756325a043c087019e3904050400d8582408a004c009001a227219ac4e70c4a26ac4d18ba51a3d0cc61e1805a865f4b643e742ad8e6e1d64156415982b22f8a156c8e5055a21f2194cd5f23cd0c6e398871318e10c2e398871285534d5461b426f84de0aa2176c6952be246d211ed67b01e6) (q (ReplayFast.packedGroup 6 0x24c3a882e70072113c2258017034a042405d82f901b2024c074832f013e0d44073843d1b6a110a074c3eb020e027c1b0837306f20c540bd828307a64a6c4b7918d21d2092c4a68ab12315036600b83570cca02ec08481a501b2027c073c2f90f9a0c542ed835081b3199417c801708960fac01c82e70ea2041c8f889b9136e4b3c6ae80d9013e09543298de502f6084c1b4834f024a37fc34a40d98ea219948f889b71aba26e4967801502f61a54073838b05060362073c2551bca165c1b481251bfd02ee08480bb013d03661a6896f0fb20e242418d368177042400b82f9034a112c22783eb00720b9c25080bb000e0ad4061817b06c6041c3498daa81871ec4229880b133a0a1c47d92d3100623444d789bd260e030c422810b1752336c3978a3b274e0a8c3698cbf1a221d3428740c386ae13ec1a740bb802e042417c832f020e113c2508361034a0ad40bd805706c64b743499090814b40347a7826d06423dcc0d88fb28127005c1ab4061861a0cfa02bc34f17ca0eec5cd4053817605fa000d49900ae3c44a24807900ee03a407380d9036a069476d806108ba000424f924b0236030c3b58f5f22d20a745b6400180c2024c0da80d928920e340298381063217ac18687170e4202942b380c300020cdc352811b1ebe43fc8b490a702920a7407d400181860c6406c834511b203fc5c7802d104a104ca618471170e3d7c8b491af214e44bc8d581270f3a13140004061804e532a02bc45d093e526476d906d08d214dc06c81a50186015c206824e80af3d7c87f9169053a429c0a19169235e015c03088ae8187427c8cc81b321e50296049810503be512441280a48177008c23240a5827601dc84a4053893e014a037c209082a042423140638fa21f7c61140238072112c22a82af00460f1c12e812d00de135422a844b00720f0c17c82fd07b20bc4203828705ce0e9c5f9899d11f623449838cdb00c606bc052823f1a1a19f406140a5880e0e9c09b90dd014a431c7d180bb03de416c0c8832d0f0635bc2ef41ef850e101c332812519da0e4a09bc1af018619f46868b8303de52f4ab2813700fe06540cc864302f25654149802b250d07be0c283f5032239141908bf281871d641d380c3090e0664114959507dd030e0d7877e80c706bc4088e1b1b0237f434a81b11b9e17ec0cc8a0507de3b0a011c12d035e01bc26a8455089600e407383dd07b211ac0f7881100c61a541e185370ab215840618407004637f475f8e851d76185c6b48e2288d70f641ee83c704ba01bc01c84c305e31ccc08540638f1a018c70d425d85e209721e1c3c703c907be0f78e10825b097409682f1821201bc26a8665074e027c3e683d90fda128212ec3c7021201bc0f2412d85f2042403784d508d60f1c63b812f0c6604b2085c09f05e21282037c06f034a13541e187ef00de112c96d880f007255043ca82ff05fa13b43c58799204e13f428381610eda4b7490383a70ed251ec09584870332042c7968c2104ba32b2283c11f0332171227ec44b05fe1e5427e88cb03a913f61e1844b0fde5504a8d448596f60d445e58df118dd0f0e084809e80df066403742b788022f2a037d6d90f321e2c0c8806f0b8907e661c8c3106e22ef46168c270786302a037d5e902125b643c5879903f2183422592db08aa481c27682fd09aa1a14a00866505ce0e9c27e806f090a0adc34c86ce890b141c24241f9a18207e2283cb6508b113f661c8c31185a178461344d58566135227bc109013e00e40d2845308d2101c27b82f289ab0e9c261809f05f20f1c1ec84d489ef360c6da8cd689eb0884042809f0a0a35cc0838e55250a0d84b1244c388aa112c01c82ae888f04bcb5544438cf2027c4228340887b1f34379884506f507ee0fd809e8867033c0c5817e857f3f6415f831f1fa2450416891588863001c39d435b98b232b41ad8c20885700348b190431d7a45ea1adc12906b5107e372820f02ca15ea07ec0fd06e109968ad9033210a459489d8265063e220a1b1c17b1b050cc6641805b069509d61b18314819f09fc25187ff0242033caa0820f09c9078e35a850d0a0e3c7a078c0f301e1033e228816503c608440b7841f08a2078c06781650422095c9e785be83c711443ff8c448353078c77341a79e0221fc7374031886600c206cc03108660364018843121a1036621580318062036421f915c8143016c21480a106a103662238031a1a610f4875400181b20a74018800081e303c407285f88023004419880390cc647540c384511bd1042e0d794e304ea4962080d163088645ea071c187021503463dd85c10f52038c0d481a701a2040225bc7df13010ee696889b91a5d0ede250809e85930b2485243ab87560e12178cba91a160db463b410f821e12fa0cbc84710960b6402d8ba9013e065c2fb8171279e1b8412b8b9516de0ccc4c48ba116f61a6c184832885b307444238ba883a3069402d842905e207441db884b1736027c33593cf0dc21a445d087b31d9e0b645c843b783a200a6214884b013e35440148064875b0194310802885e32e740cb81d182f613da0cbc1711739016e70a83b7032e0eb41dc83a70852211c02d8ba903a20bc21dbc197076e0f6a20dc58514c90f6e4238bf285f70bec97f42f1853e0f9c0f086a32d7d065e21f83ad076e0bc40c684b718a6106c0d286e1004e) (ReplayFast.packedGroup 6 0x26c9e78c530d220fac0bd899f03fa087c033810102da2a0408e82eb1e7e01548af411d97aa2f64285855682030404215409b8d2e335c15d88d904ea45c48c791a90136414a08cc7c31f55045632f80b51d1a0454144828d273e04643c081ad02d65012041c65f016a0f7408e902d010604646298017022904761ee80b500723a34144828d0369020e1ee87bb0cbe02d4816811f0232020c314848f0239012e32f80b50e8a012c8ed8493023208dc0d141f383e60daa120cba912a60c5211fc299053a236454081bf1e1d08d622f83b108a507ee497906503f508a67e9831f1efd06f616482cd1fee06f485e40c58f0a031484f81bd1fb507eea1190588387002423141bb809a06ec0e18f80808b01141b741f98db230e20f9c3db17b1078e00488e4836306c477f8f6309823bd42b08bfe83633d940d281b11c7e078a0f7c745016a197c78d8f3b0a65079e665869480b30f649fe86550246016420f8eea826f0f6402cc3770f924ce402c879b02fe290409b41e58ae241b42b341df85522dba0eec83115f9076e409855e838b071412d41c18e5a23fa0dbc40d16dd06d63dd818d030e221c20f878083671e4430384ad0d29067e1e380090e22118a0c9c3c700dd060618982c082fb3084618864b06e105461bd8371069e05441b5416d862a0b645c441519c620e520a7c05b1431052e0d7916520fe43840df821101ca3f0a0a4c3d1053d050e1de805b078104de228841f100101d61f8807481ff110407f40ab87ba02aa081c10306e102be0578ea0825f1f14769404d83820132096c3e309dd019601280648237191411a4113879a0602087c41309f5037e0048d0680bf017c06f410b8e5a1112084c4010cf5041639b8d5881ff053c24e40e98f7620ca06bc80f08d90356335814a81830c2425b40b38f6a043a048c6890181022e048817e81070f74045405981060162057c6510b3e20443e49299014e1792048c01708cd020e00b8f8680bb0d743068c9c80b30f640cf404ba3b608dc0578f2c8093202c2c8827a807719dc8f194eb11461bec025402f805e035c7ed81b7233100be8758fa1038643ca011c7e10fd242ca004c023005e002417e82ff002e00e402c8689009200ec03f8e468093002401780590d12017415a8049002e550417c810905fe020c03f8585095627e46a0879b074a3d1c27a4083834a042404f8017005e550402e82f900720b0c08f81dd094224bc3c18323065e0fd4a24861680b300bc15a8009009214dc00b954105f20bf417f8039083627a416185cb03e600ec0ee81a50122047c06a892f0d8601343c1805903b6416a01dc03b08c1012600b82f905fe11a484a88b9095a05f4097400985fe57d400b802f2a82017417c81090072002404f80490bf602cc041832f02e206942298407125d012600b82ff05fa042417c805d005e0ad4aa08009009203fc27c80e91dcd03fe0c98655010603a40d295f101fe51240b98177005a12a401d8ef081ff027c2298407021503a6b21838681af06ecb0c4083813e1a54059816d03c9002600b802f2a821db402e810905fa0bfc00b8083001102ce0bd816f0d29020e0bf8f4701050026059802f056a165c0048e031a821a5431e82f900ba00bc15a927d0f8a39542e1810905fa0bfc00b803902f62b54247803b01ad0026059802f056a017417c80170bfa37ec31e8695035e05bc1978d73001102ce01782b50b2e017417e80170c06180408291ef02fd012600b817e805f005c17e810900ba0124017409181fe0692024c8d502fd00be02e82f905fa0bfc00b803905ce03a4324865f0caa01243ca82b309da4b6c07d817f0f161e64332835d010600ec2e38e0903ce00bc19781a5204e24ba017d2db035e18c42c6832f03f200246f382b7005e10046ca833506a101260748655016601240b782fd05fe005c01c8d830d2600040d2817f007603fa024c0b301d2195417e82ff002e00e4024869308c200ec048410b865e4662024c0e90caa017417c8049025e1a3a024c2f9002e01241978d7314fe466207fc67505e502ce17c805d00fe0bfc2828e5501d2195407f810b01661a3c349816f009102ce0848039013e046c6c18469034a044c0598fbb0646128208dc2f9002e00e40b784468217017403f82ff0a0a03a432a813b298e05bc00b817f06ba0be408482e70276027c197812f094229fc229919908120a8207fc19301d3017400b803901d2047c161801501f71d5c162817e81d337ec3ca801480bb005c0bf82ff00ba0bf42514091856613da02ec123002e01746aa87950481017600b817f06ea0bfc21d402f98d230c4ab58cf8802f005c084805d089600e404882f907d60b9c091802f020e1b4c05d8085013e21141388d1081b321ac21340c39f9a422c0d890e281271a74682405d80ba105400b8093021202ee0fd83568127017420a801700720b9c08482f912a60cbc63b810702162d94268405d81260be4084801712a62ea45f983bb0896001c084801701b20be405d81a5089e0fac01c82e7013e2bac577805d01860d8c8be87f3234d036604980bb0212005c06c8bf3013e0be400b844b00722bac5778ba90776017400a86550d250176225844f0ed200e44a682ff085217340748e8321b645e48bb812b02a20174a6d886e81d3005c26740e7a2f627248d240d9812604244a9409386d6))) (q (ReplayFast.packedGroup 6 0x19540fe805f000b061c83d4003800a203c2cc87c50f52000c32a830f02460f5c279403d89b608f42c64003901e37cc2cc80050f8a1ea43998757000500ae0ce907a800b1d5c04c8df30cfe1a1434180050caa05ec322803d0e6e0b3c0ee89ff005607f419d805f834a371c1c18120805702643ab803d03ba16d412282811be61a0c32a8135000a191439b89ff059e13fc0bc817b0d0a069433f8599101e00243ca96710ede3fc41f58e3f00060a4c7bc87a900561eac11984b3025653a437785c3094e022c12f847d034e0e9c02f806318e20e4c47d81f100e2077c1b08d192b622eaa038cb672b622fd2031c06300e225e46318361178d01c661b8b6f1772587c602406380c630dc5b795b112ce24cc8f589e10726301a031c0bd14a5017e04583a71e0a1b8c00484291d8201c46f3805f040a0d24455849b0145017e8678f271f3e430c14d8086807b19540028df30d0604d402f803d00c65a6c6e2902c80ef38340c24063813205ec02f847d03fa018c3ca83eb013e01dc1b58395069625f41a840779fd6212c6278bd920223242031cdf30d0a05ec54c403d901e1d5c04c8135000a19546f9817b0c8a018c02f8685034a1a0c33f803d035a2b549ce831d00f201dc01a813b00f607f404a8d470ffe01fa04acc4500ff35c40528bd880f70094b3d808a807b203c3ab8099026a19546f9817b0d0619fc02f8d650b320cec012815b007a01ec03c8d3b0056511c377403d9be61a0c33f805f1aca1d5c09a80050d0a05ec04c833b1db61e5471f8e71101e056c22481691dda009421486550c8a018c0ca81a7074e06942cc840b266a01fca08840f013e3c1412f809b012a3b040618de7007a08141a488ab098215d4051409b977a2f945f08129013502561b08c3716de0db4605407198e22e8c5f6836d1a09018e004806306762c4a02fcdf30eae04d4002864502f6195433f80990b32203c2e485c30f7643d402f800901b6018e15c82ab0359017e6f98683026a19542e1867f0b3217243dd90f52d4a001436290b329ee1eac3df864502f61a140d286650132017c0158a1d08f6090c316813f02ce018c0fe8e0d0eae3d3cab6833a80c7393c0bd8685034a1a0c33f8665105e10a43ca808b07ba09cc1f583a7032a018c76082a7012a148c03840639ef2408472781a50cca027c04a8205115622c464f898711e2018c416884d161e0f9407f8f7b0aea06c46308c270a16596a031cc2106c22f7a02fd0f52d4a42cc0bd84f32a0e2064387873915aa172c12383a70676088c2148795089209241f5806300be025604a8c5923fa32a202fceed1e1639c47278205115622bc64f891b11e2017c24a882d0afd018e1538cad00c60d6a06dc33b15a900166f986850cfe04d432a8005004a351c87c81e100cf50140c58054800b1d5c41e8df30d0a02643ab842d0d0619fc09a86550dca170c6b2862f02f605d40bc937703120ac40c5806709fe16d40ee871f043a086420e84d9085208343ed825f065e051c07680db000a41046f58c571c6e45e2002c13d1e92001481a40dba2f604043f991a480cf062c6f9867f0562062434193770c8a05ec3428099085a04d432a86e50b8616643178143041e0834033807f95ca51b2033c0090b865a6c6cd840b065e051c03380e700fe036a0a1c6550b3218bcb0b884103fa051c0738f450056090c06d813d00fe45da06dcdeb029a2f7a03fc13d1e9240d406d807e827b0d743f996d7013d04d604c8757030e064409e95e5026904f6012815f011504d60c3819102e255940bc81a5125a02640fe8135019607ea09ac17102f61072090ce0d1e9d026609180990b321f242e4863d1be502662cc87572bca1e5441d8685101e072c04c87230e721f243d481211436016420e4099901e16643e487a9061e026450d82930eae20ec3ca8685083a0f8c098c009042904ae85986ee82430c4404c85b4823b0024272411b86f6483c67f41199c12159c8b594f0818f031cb8041178cca360cb348cd6809b06ec026407f8a160016320864d000a223c4ac404d809a3e340dc905a80fb06946c18693005b0464179400f801e00b41e88010805b0714007401f8e720472007c01f07a204c4272800914220524045827711aa003c00f84e500120a2c0b788130e7205ec0f3401f85160f4417d8739026205cc409801f02de13b43ab802702f637cc01692530422574cb0b818900fe09f46ee807d0ad20b5c34884750c0d01f6015823714f2156cb79402d87a20a2c3ab89c5074205dc0138df309da0e0c706873905f605bc08e81a5003e05ec098817310260e3414a802d005629e408d85370ac6332c2ad813d1e9e030ca6d807d0da64cd436d83471b2609f48fc813f031e3b0408b88931206050c006900d087e10ba03ec2f500561ce491682231a9e528c70b86ef28f612f40a9857d066224d424588b3254900b61e8828b0eae27141d08177004e37cc39c82fb02de007c0bd813102e6204c2b482d7005a1a4423a84730f5227ec03e83df12d2498417a87c528f501f609a807f00fa1f14377411d902604aa007c28b07a25b24004829f031e39640078014821b05ec1f740eb835e2c742068bc08137026c038882920c1026e8038f6f0a7a401202ac7f701121fec08686d90dda1b843f781210e1a198c26e95d3030e0b2c075818d0dfa0becb4781450a22) (q (ReplayFast.packedGroup 6 0x314c0b7862925ba1a4c6c180a300fa41b4409855f113600ac370806d1e3a0664000406782de019a051d40521f21242033c01f00ce020612d832b0d261b8436c96350f76504403cc77d02ee04443d2406d8eb21b6408c406780aa0594a0280670d26074c87c87bb0db2418ca8e84770f49019e02a80f12ba5015600f816f0666019c77a839b25ba18ac0d2805504b60d948b7405583a6501402a4067866605bc96e862b034a01b400281d300cd01b60b7881325ba0ccc25a801f24564ddc708933b0dc209bc036842f075501de64c838519162f6463e8c8c803f003c00f93cf102605bc03b877b1b8d01de064800f003e4f3c3ab819b09620a2c1e882fb1026028c04087390dd60bdc0898c530db248b401583eb02de009c0b980e71a8a1d2c112807700f21eec3d440799012314c1f584df034a4f3c33286e10b1e18ec2898951129e0d740f892cf1aba01e407680fb0722570c07540fbaaba1ed461b936d193503b60d2802926ca053c075c255067901e60d293cf0cca1b84075815100f22faa075c5350671039e3438d6114f211e44c940c9801e007c1d08c52803f05bc14583d105f6003c0d296bf0f261e6c1e28695003e108406486a31bc23b9c002401f85160f4417d8173137e574c0d2828b07a20bec00f84250009036e1418b7a81b320142c887df1e465b7a069c67d1b6902ae337837a80cb081c3ae402b80560d2a02ec75b223500ae015842903fe017470a802a80bb308437093cf000600ac02d805d182a1a3462c8309195e3fac65b8ca90d360ca202ec02b00064f3c0328691034a32b43dd8c530dc232bc65b805d1c6231642638bde8057320c069802b0156069410493c128021d5cb6c80090fce3b14b3d8f470b1a09fc2b740d3815606940158c83019f082420c83d9038502ae055802b805632fa055cc830156316406780d3195a009404f80531841034e0678c590ac632a461080bd0ee60e5c7f586d31971033e0018cae8157320c01584ed197d02062a7808081471ce49308ccb2c7d00ae41781ff01460694015800d078e02ac045835d019e20bc011911d02f600e44098c2117be32bc1828671254226dc4928d5d26b632b2067c02b018b0f1c00840a382de00ae62c80a300562f7c6108ca90696101406289b523ae2cda062c7d92cfe4c8465780c382e20692055c953069500ae1a58845013e028c0158c59069620bc5ef8c2103fe0ec43da86e1196e1a6c0358b91050a52ec5278a3311f219242c787bb05a901ae00487592ada2ab441f83dd00d61c444a640a38696028c09b8952814b034c0e440a3905e07fa050c3dd0f3d026e08887050b761ea204ac09508220ffc609409987ba022a04bc029182502561fd8c9880ff261467f406d834a00142af8eda80c302845c483850766313a006c18700461134228806d00c20034388800f002e13b40e681cf03120edc120807f11b22a0411f81bf1ee64072036c1870046377438884ed001e09042268451035e03641db817b001a005c21481cd039e0624107820d012a075c13c806c812b06bcaf8826505ba0a741dd82291eaa02f423f400d8e22008c2268451002e06bc01c84ed102619941d181cf031205ec0c681870d2a03640f38a930e4a00346ee86f1001e090408383b705060afc04f810d0fa6254c9b8837b06d226e4171834a801b1994007807f0482041c1db8a8105a20c14006809f021a1f4c1b08e3926e101fe69983b68047002454f83c7086606bc01183a5031a061c953402382fe0024011846280730f1c01c83eb038500e61f5822f07d6082403f803909da115c067883928920e940d4879b0f4e05dc0bd818103661a4a03fc1cd07d608bc1f58209034a00e4276845710720a7c8ea81cf01d601fc0db83bb0189021e1e9835680ff104c206835280f7211c61f402986e2385403d8003279e1a44014837080f70dc43708c37279e1a1c332842900e2000c02d87b3184230b47678c3080f3016c3d04077986201dc5eb8c8f0406176203bccf917ce0c141af931080e34f3c3468687101e1b6447284eb055a0f84082406398a60e3420e405d8b2209840d28e270cca314c1f5830926a2238c49b935b00ba28c202fc54712564d12029c66b0b221f4418482010252100c9a888e3126e14a2026c65f016a0824816811f015500d61e68154805b016c96a402b98b20c1c5db402387ce20e2002c04d0059000e0b88023000600143f487e10f1600ac32a8e190e7a048c0c88ef500bd00ae0d280230006001441b87e70fd21f843cd878b0b321b9496e90f50b7e546c0b086551c3217240649233289a0d0c7064023800a002400188371d421f9c3f487e10f3624b432a85391d1e1c843869635044648cc37a94ff0a05001600280030fd21f843cd878b0b321d5c32a812327fa12bc2e4802321ea010c99c834307c600d4279823904322bf4850400580061fa43f0878b0caa0014015800302e206943f4878b101e195443a87e1038607f41c18e0d0a4d00ae015800302e206943f4878b101e195443a892d0fc2018c0c581911bf643d479986c500a601da031c6550b32064487b402b800629243998171034a1fa43c5880f0caa21d449687e10eae025c031807107ba0e0c706802b030901c601387e10676037c37a84db0b1a591c51b4063800629240b887e90f1624b43f0805f01f6037ca20858c80bf) (ReplayFast.packedGroup 6 0x1a7407440418da60da201ec01900060dec2c888090fde003c1a88261068200f4032856b00560e5434d87290f5e0dc452280c0807b1fbc007836b08b6000c1bd87ef001e0d4418387b109ce006433387d10b221c0200cc0190ac600643f487ef007a5b6424c403d8082006401e836b0fd2165c50d87c900060dec1a881a506821d5c40787730e4a2f4a020c0190fd21fbc001884b00ba069405584ed0ac601046188c0b01d61dcc613404180321fa405595410ac613b43f7884b00ba069401e800300822f9c5e58be1061201f2020c7e90ac613b40d287ad100a203c3e4812314e60204181830f017e192432f802b0e5a017c06d8c610082037c9968f8318e25c1c0f680f4808313b42b18081017e197c407800300820fe4510405facb6017a05fc3d902461f2427685970fd2000c4079299109e188c10780be80bf000c5ca8b9d00be1dcc2b980df131102ae3f780190fd2212c02e81a50b2e00f40018bd9191a286c6278563190e02ac5c480d70ee502ae3f485971436313c0018c8d0e5e1dca02ec1af2db20c5a00cc03d0fde0d3c5f287ad09ae000c670834f09da028c040807918ca30b40d28b9b003200aa01ec7ef00061ec4055803d19c2212c64584ed014631946168d75034a0ec43e9836108064b7c47d88f925a607c446e8d5d12c626bc19283271bca070411281410056476c67487f50e4e0fcc2c986ac807b02ac01e80cf00b9035e39687270056012c64840cf87621fa43f780030932212c0678795034a323433783eb1682206c3b9405d807a02ac001805d0193212c646405d807a1fa405583190fde000c02e802b01ce0d841c184991096033c6f980d7034a313c05e801f019205b4a088c9104563ec2073cc0b242a025a02ec03d01560174067c84b2c550176055864b007a1fa43f782571be6199419a816d001e248201ec7e901560c643f7800309da158c6f9866500ba318463480cf08b20cd45bd969b07ba00f2067c7e909da000c6348c0b0ac63184b6c81a52a820fac3d887370cbe12942b9858b0b1224ec2a38c71124e1b4c36e895f18de188c08f872704a5017605583b10fd237cc332954107d6158c001934d11f64b3c02e824d1862018c12a86d319f10176aa083eb01564d3447e886311f2258c6ae88dd11f64b3c49488d103e20ec43f496d9034a37cc33284ed1aea158c3d8800300561cdc252857300ba33346138b410fa60d846f284e9064e1fd46f381411036120436986ad19a5017614380030ea602f402f82e50a922cbc124805c8157000c1bd834f0fd203b4015873701ce0d0405584ed2a825b6425283511aea06942b9805e81571fbc06780ed0056039c1c28371060a0d9c1a08003035e02ac1a8801f02da0324464839481570fdc00180ab06f61ec41d493670e7e23e447e88db1aba218c25f8de5073a3e5ca9740e78d0e039a076c5630fd2000c1bd8319068203b41c284ed2a825b641a88399034a01f602f807d0ee503b61b8836708521fa43f780ed062a003c24c921081db0c14001837b09c6202439889a5119203a61b486d3072900d600f8de9079a00d44c7409b806a096a02ac0e900a9019632f809b02461f241f180b5022a133403281ac81d71cb4393872f005630dc0258b6e81d3026c1d640e386c21f4c07140e7901e191c2af40e384a24f1a067c499034903262cb865f0f8a476c79682e102464402023c5850b0e011a03cc65f0246000c00480cf018e23946fd8078818f0f6400490f521661374021871481470024a0080cf2db2082420c87e71d8a118cb3d8f471e660754051858d092653a2051c0df29d1026e9e7868b00a902061ec80cf026101f63928573094901e63488df280e73bd48b7407198c20ec45f0400b8c7e002a02ac05518a501b601c8d7280ab4f3c0f4805480c713fc666837b19ee30c427087531fd61d9202ac055083a000c0e3800480ab4f3c001869100e200ac04b86650dc2018c02a880900da0e146458c9117b21c643ef85911cd61a6cabf406d80c64f3c001869100e200ac04b81a50cca1b840a8893d1fd6192c02d88231d9e26a46328ce917ca237400f835f060a31040e84055812e06940018ce1191a2f9c67b8c6926ca007c473920917390116271802d021500ceb0b81a506660114036803327060394158818d037a071c0b1404581e60152019c333279e00cc10880e51b0606348b88ff705a601ca019c333279e360c3f7813f02ae05740c691c5217a414c8c79171238600cc13580e109920114039c42505d901b6002801f09b101560008005042206340ae93831696089a002c05506664f3c212800480cf4f3c109806c800b015419981a51b8e3b6c00240558002007c033805500e6084c07185c280e71eec07185c680ab01e400f800100aa019c349807301c61eec4ec8227010205dc03e40818e421b84063407d80fa4ca40b9879b057a2becb80407d851e0c4c994407380f2007c000805500ce360c34981a50fde1e9c25d95cd042616bc039933b074a00ac88583a700ee07dc6e380950d4a18748264079803e0202036c39b0029019e3dd93cf18a61b8464e825b0db250b4961807880ab1eec000801f102616142c3858100aa4f3c0138c530dc232742a8854f03d61fc42bd86d9285a4b0c08f8a210efa03a4148839f0135015602a84251b8e01f202ac76701dd000600f805500ce)))) (q (q (ReplayFast.packedGroup 6 0xc27280191826006400e8003004a006464c81a5000a322c08789b71aba00045a89626800b000c01281a50032326400088110b3e00140bd8c4f2562304c143809f0fca072c0138a5d190e1d648ef867d001612b40f24027800600040bd80192562027c609801d84a2009a002c0030032326401281a508260e140008bd9000a313c1438b3725a626f4422809f003a321c32c91df005619243a3401d8cf24c844d381f88033000c00e80190052211c688402980060064000884702f64a4c36c809e803b00040b8800102f600a400184230002006402d81a507f600b476d801d017a00bc7ea401d80060072017c0030322000400c805b034a108c1fd802d1db600bc44384e4805f066431e818d005d00b600181a502f6583433e91bb084643ac0178469006100a60008171000205ec00181a50032016c4238cf118ee085c61f402582e2000200ec84719b50066000817b0006139400e8350800b05ec000c00309ca001400080191826009c0018c990fb21a74012863906ba2902012c003193232341c2838d005a018440e8417004a44f464384e707710096556857a8033000400c801d8db20da41b8895b0872042200cc8470db2000c688801d187d00060018019000200a463b40018fde05bc00040198fde009400040058fde000400c87ef000200140198035108e0d3c1f487d71a5e0a1c4da91d725920dc201ac03300b60d3c1f48371003e217a019c003071a0ff41c28c8b191a1f5c2c886690ea220d44db89b524f6475c7358b3700562f64019806123ba32442468c128067475c6958c1280330064012c16f189d007e36c813880330014423816f06a100160018cff19e216441ab8c9900b6001400f8c77187e1f7c18483ed00320fbc4c6800306ae1ed43d98bf30ad6342a00cc00306120d5c02d86e1277e342c66d869b0e4e0ca2002c00306ae32640cb8cff19e216440b78c770dc2342c34d87b32b6630fa000c003013e069400c8d830d26009400f8001000a00cc577835719fe2bac64c8cf1032e016c01a8bf30f6a3b3c01586e11a161a6c0ed835919b500d602d81a5013e0f3408981830b52468c84f91a703a6052c07084c9024e0bbc97d4033813e006401a8033108e000c04f8019004a007c0b687bb06ca0014b0b800110261a4c6c18bd900ee00ac32f86e11922091c115912b226a3ee40ce81a1091e40946fd848917f644c401f90728067000c01a8025000a000434983cd0226060c10883b503a603942488847006619242178737153a1dba01ac025000a0dec1a781f5034a00ec1b84025807a009401a803d800606941ab8cff193233c463b805b0dc2342c34d87b3015a01ea01ad20f108e322c6279071182500961bd834f06a241c41b84019813e354400c800306e201ec60940198b2e1eec3f28019004a007c50d816d007a00ac37082db0c92011401a838506d6312c1ca404580060d5c5f988771a1500f632f8576806b000c32581f3108e1b8443b8c90804b000c0128c77189e00a64238350804b000c0d28597003200941ab80870fb24c640148051253200ac3248e328053000c1ab845b0de61d2436c8368804b000c0d28597003202543dd802508b64b7c47c92d31aba26f401480350cca21842a586d917e6049468887dd26c500d6001809508b64b7c47c88dd008a211c0158bf301662762014c003012a326433889a7004f1b6464940258006165c0289299005619240128c990ce23b2a012c59700a200ac09180750cca1b8412c40198236000e0018019013e009402a40198006006401e81a50052009c276805f006a01245f38c69076202e447191d72c51012601a802709da00f40d2801900a6012434d869d18de1b4c6384049806a00a401384ed007a069400c805317960c141b0859100be1eb400183cb00121f442e680d90f1200ac47488e526b61a441f58e00806b009c02f87ad09da00a401e81a500321f440018c0b18622ef41d883070b2219ac38087030dfe0122013c03d012e000c01380c906f5009e01e81a50032014c01a8921006a1eb400c803d034a19ac2c8880900521fbc70687d10006007c01383651d9e00ac4258bd9060a013c3c488e90f2a0fac9ad404f8cbe00a43f783831c1a00f40d2801902521734001869b1d26370c0038c910d224b740274035807a069400c805300521fbc1c18e0d02521734001880f06d60e141a887b105be05440138dc30f8a255a014c03d034a00642e687ef0006203c3e4812300ba0dec02f8385005204a40298351003e009c0348a1b061a0f34b5e8035062a255c0158e7b030631142d582eb0b960c04789405f80060dec01e81a5003213b41a8805306e101760918319007a069400c85cd0fde000c40287ad109601745648c8d1862002427683d90102031c0948c690b522e74184840307664b3414280b72002001c047814720fe426c47c88fd04c639347a185cf114a029202ec7ad007a069400c87d10b9a1fbc2c8866b00ba13b4040807900563b3c735810312a2253cb1681291aba24e45bd8a310bc60c6c81387f3092e1f9c999933480bb212c3d68123007a069400c87d10fde025c100809b189d00f63f781af00ba0c5c425803c80bb00642e687ef014500f61c2801900060dec2c8803d062a05bc02e835100c2017c1ca87af2b660dc202fc16f06a20e1417586d306d22d941b8405d8d36) (q (ReplayFast.packedGroup 6 0xc24000806d086d004e0088309071a001c000846f080a1f6404f813700261ecc00a832f001251a4b3f801911ca00ac3258a23149e4d0c5cd88e30db2348c5d14019800204dc0038be12c3e2e5200ac013000e1c9c008846f013e1a6c00080830056138c3a8873b00020044237809f071a020c0038013005601ac2718727026e1f6434d80710cda0ee2009c001002211bc04f87d9000a001c34d8013010600ac27180150e520efc1dc401580020044237809f00d6004e000801108de027c09b836b080a001cb0f831480230dc400980110002254c09b8bbc8027000c0038727071a00140008d730026041c0be961f01062dba008c003187d002e001800107ba0ec418c8007000a0fcc4d48a6d07de020c08e81ee800b004400d8005071a006418c832f060e001c3db800b0b3219543dd82d50029006e001800500220e340058027175219cc00d85990caa05c408b86d9134e2e8a00dc003000a00441c6867316de006418c832f005e26d200cc0030016001401380110002166432a8137177a2fcc1b58b63080a3ddc96981710db226f408b8d8a8017000c002802700220e3400085990caa002c11087c907b201649fe8123014e43d425780432471002e001801900220e340028085000e027c013823100060c1c1d98285118e26a41528a6d013a041c0058361005614344b6401591f24902002c00500020f740138009026e1ce40109205025a19540b892990a721b9400a40058006004400d836b060e0d5c013834f0fae00143f1401b8002009c008838d00520ec400d809f018606bc4a9803080530004008838d0052006e0b8801a8053000c1db402782e2195406980270fca188444387bb1a261b640ec40278006027c0698011071a001c0008d7d00321c9c0138c3f19b600a4110899907622ea41ee8545005613843a984308053000c0088027187e0c240038019071a35f404f87af0caa167c35580010f924a6409180af0c46172423e8029010a205c21b402980060024091929907b21f2439c823b10323c942139440804f254c00c40118006004404f817b08a50056001865507ba005439c800902f6166468681750c8a12e421380371e5d00460bd800318160044182831918ee001c0008171034a35f43dd85990caa006c1978b7b1bae4c8463080d3022e1b643a0401b800600241ee871117dd004600081371795001e00180110036027c00388451a15001e008801b0002009c0628953000d0076001807f18d1001e001856b175230fc00083d9013e1eb463b83b3000e00b40b8807f003a33c42c8822d00510076001809f18ee000401681710ad62ea461f830902461eb40999409003900b6001856b175231dc61f81a5259a23ec3698bae804f004400d8026805323e469540278006254c5f9802718ee027c00183b1187e0d840018c3f0da618e468840278006254c013809f0f5a00041e3800f02de05ec5d48025034a33fc011800d005200ac0e089ab06161342014c003034a204c3e293a7025e1a540d58072804f000c04f8027044208d44a98003004e08846ba809f19e231dc0148ba9009600b4018c00319e230fc63b81a51afa02e4471802fa3ae4b7a016c003187e1f7c3d6800102e201fc1f7806d0f2d00a6001809f004e088463b8d75000633c40018c3f005206943d6880502e201fc016859111f24d24268402d800634ac61f402981724c0c966402780060004004809f0f5a10a41e3800f02de05ec0d283630d260034013800722ca43cc06e895315de2bac61f8bf319e22ea467f830501aa0ba43078610804f003c4a980258006584a00dc6e1003500761f78d73086d006e001801d0022000449e8beb1a1630dc3ec8305003600940138cf700522e8403586d919a63414b3f91e9136e16446ae8d2319d100a6001802719ee342c0088001149e189463789a3078e01bc8e581a510c24a82013c0030036342c00880291742293c0134029800200442a28feb0026009e0bd8c6e804b000c000801d186e006c6858beb0022009463783b11036009c0148ba107ba01ac2a28cd300561d3c27084308053000c00e8beb186e006c01280111a1631bc40d80270c923ddc96989bd0b3200a48ef8171022e1b6406640298006004400e8beb186e00a40158d0b004a31bc7bb88fb050a201466986d90e9e024cac540298006006c01280111a1631bc40d802707621924000800911ca1b646698d05079e09a46398ce8804f000c0088c6f076200040048d0b19ee0f544728cd301060a5c5d04025800600040048d0b078e05ec03783d5034a592c47286d91742334c9bc8d04803b04dc000401b8006342c0008039080a31ba008c3950002006c1ec801106ee022c106820f0dcd0046001800107b2004405d401b80060d5c1b887d900360dec1b58751004a137c370809f08be003c0b78315034a021c141801d26e213ac4dc89b5005649ec3988e910c75009600183570ea20004036837100360dac01280270eb21d541df83692dce26dc6ae86e101c6027a013c0030e661b844f880ba804b000c00d873306d6000418a801d0eb21b8404f845f102605bc39181a50746008a00ec00306ae1d44000806d06e21f641df83412dce176c4db83511aba010400083c7086a4de404f806f0349006e37080198006027c0bd845e8017000c32a959500350016001834f0cca0fa46da821a8003) (ReplayFast.packedGroup 5 0x1eec3fc81eb00320af42bd858709c60d740d7808902b200141e480390036165c5158681174628fc5f6401b80061d443ac8017035e001c00a8727000a0ebc34d86931da230bc2b389b91bbe125c96786bf1745006600180150026000400b800d078e022c1bf86eb058e1ffc36c87f9035e02243dd819f02b2001409b80070f661a6c34a80730b46019c07e80570d02036200bc001034a005c0c980030002005c09b80a90016001c3558c770ea2006c01584850032026405880f8803700040058c0b026e2f2c003808304ce2dea00bc003013e002c2698452802b002c1a884d30006002c1a8837106ae004c0038671254226e40f88015001e004418a935506d5005600183570002002c1a88371002619c495089b71aba00341e38039026e0dac045830506ba007c1aa40138006004c0028cff0002002c6348c31078e0dec004964b173a211404f806f0db223940d28cf926f23332009c003000200140058c69078e204c1bd8013001e05bc1458173034a003401180170e7200640f38def01ee52644284013800600ac0028cff001631a43a8800706f62e74141850117ce004606280008017000c00280070d3600041c680110612002c67f837b003a1ecc04f8013173a0a141d98a4f1eee28cc32488f9026e163c3dd82d517cd004e009802b000a0e34005801d013e0dec00386ab000204dc5f3806b0762018a009c005071a002c00e809f0002004c1048015173a02d400cc0070d56000409b80a0802b000c0028011071a002c00e809f000e0dec39387b319fe0ebc00082850766293c7bb864911f6002439b81370db223940f8880317ce33e466691d3054a56d4ad6401380060014005837b002233fc3ec8001034a004c5ce8f7725a6002447289bd146a3332009c003000a00441c6800b003a027c1bd8cff00020f742138013026e2f9a009c0030fb210141d887ed1d2e146a005c003000e004c1ab8727002a002c00c81a50ee64efc66d40198006004c00a800100160e340088d730106027c1ee835704120134105822502462fcc1b085948017000c003801306ae1c9c008800507de26cc0018001002a0f74265802b0016000c00a838d260a0002005c0030026002c678859700220a1c00c88fb12e50066001800706ae1c9c34d89d31b0a336c0488d108017000c000801507ba001c00983570f6600441848005075e1a6c2e687df0b220804005899101522fcc4a7812300121ce4105802b1cd62e7c6e080472c75005600180131752000403680030026005466d835707660a14003872700220c2434d838f13a623ea00ac00300260014000801503c60fba00ac00300260d5c00387b30022))) (q (ReplayFast.packedGroup 3 0x41c12089c3076d006640983a31525002e0018009013e002c2294009802e001c00a87b300020024009800b000a1aac34d87ef026e1eec04480191796302c6ba801b0056116406c8c650b2e1f946a88d9901a221dc5bd401b8006002c0008019181631dc00b8009010623945bd86d918c24de463840198006000404487bb002e06bc00a8009000a0f1c006808b02b20dfc1be80190056197c39b88e50df21f6c27881e70196214200cc0030002005c00683c701160dfc09b80150026001c32586eb058e006444b8bf28033000c00a80130c961b640009635026e001c3558017001a0f1c045837f0dd60b1c3ff94110efa) (q (ReplayFast.packedGroup 1 0x2c00083c7001a008c009802b003257c434a8009001e004404f8015108a09041db808d004a2192009c003001600240078011013e005400980070c96) (ReplayFast.packedGroup 0 0x3002e06bc00280070d56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41060 : (runProg 6 (evenMask 217) (s41060,get4 s41060 0) p41060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5976 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h23 h48 h64 h77 h78 h87 h91 h106 h112 h116 h120
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s41060 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3101 u128 128),Z7043,(R u1 Z4 1)⟩,⟨(R (R Z782 u14 14) u48 48),Z4154,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u23 Z1564 23),(R Z5418 u91 91),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2236,Z6320,Z2236,Z2236⟩⟩,⟨⟨(R u68 Z173 68),Z3382,Z7230,(R u68 Z173 68)⟩,⟨Z1023,Z4418,Z1023,Z1023⟩,⟨(R Z1734 u42 42),Z5586,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2440,Z6494,Z2440,Z2440⟩⟩,⟨⟨(R u65 Z421 65),Z3601,Z7462,(R u65 Z421 65)⟩,⟨(R Z1229 u87 87),Z4700,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z1929,Z5830,Z1929,Z1929⟩,⟨(R u53 Z2732 53),Z6725,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u77 Z641 77),Z3805,Z7702,(R u77 Z641 77)⟩,⟨(R Z1441 u91 91),Z5113,(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨(R u120 Z2059 120),Z6068,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2925 57),Z6902,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3175,Z7087,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z4264,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1602 u91 91),(R (R (R Z5447 u48 48) u91 91) u112 112),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u106 Z2271 106),Z6364,(R u106 Z2271 106),(R u106 Z2271 106)⟩⟩,⟨⟨(R Z249 u14 14),Z3430,Z7259,(R Z249 u14 14)⟩,⟨Z1098,Z4468,Z1098,Z1098⟩,⟨Z1788,Z5645,Z1788,Z1788⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6544,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u106 Z482 106),Z3675,Z7513,(R u106 Z482 106)⟩,⟨Z1302,(R (R Z4945 u48 48) u112 112),Z1302,Z1302⟩,⟨Z1963,Z5866,Z1963,Z1963⟩,⟨(R u117 Z2751 117),Z6761,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3868,Z7754,(R u78 Z692 78)⟩,⟨(R u77 Z1485 77),(R (R Z5172 u48 48) u112 112),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u121 Z2123 121),Z6129,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),Z6936,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨Z88,(R Z3261 u128 128),Z7132,Z88⟩,⟨Z913,(R Z4326 u91 91),Z913,Z913⟩,⟨Z1623,(R Z5498 u91 91),Z1623,Z1623⟩,⟨(R u77 Z2330 77),Z6408,(R u77 Z2330 77),(R u77 Z2330 77)⟩⟩,⟨⟨Z316,Z3500,Z7399,Z316⟩,⟨Z1123,Z4600,Z1123,Z1123⟩,⟨(R u4 Z1825 4),Z5696,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2635 u52 52),Z6584,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u4 Z548 4),Z3726,Z7584,(R u4 Z548 4)⟩,⟨Z1337,Z5011,Z1337,Z1337⟩,⟨Z1990,Z5988,Z1990,Z1990⟩,⟨(R u117 Z2787 117),Z6821,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z724,Z3890,Z7827,Z724⟩,⟨(R Z1525 u14 14),(R Z5326 u91 91),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u106 Z2183 106),Z6186,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6968,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3335,Z7196,(R u4 Z157 4)⟩,⟨(R u4 Z973 4),(R Z4368 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1655 u128 128),(R (R Z5535 u48 48) u112 112),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6452,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩⟩,⟨⟨(R u4 Z353 4),Z3570,Z7437,(R u4 Z353 4)⟩,⟨(R u23 Z1153 23),(R (R Z4664 u48 48) u112 112),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u53 Z1874 53),(R (R Z5789 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6640,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u68 Z587 68),Z3753,Z7646,(R u68 Z587 68)⟩,⟨Z1398,Z5079,Z1398,Z1398⟩,⟨Z2021,Z6032,Z2021,Z2021⟩,⟨(R u120 (R u116 Z2891 116) 120),Z6856,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨(R u77 Z743 77),Z4102,(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u78 Z1542 78),(R (R Z5366 u48 48) u112 112),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2212,Z6222,Z2212,Z2212⟩,⟨(R u121 Z3026 121),Z7003,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 (R u53 Z3122 53) 57),Z7048,(R u1 Z14 1)⟩,⟨(R u78 Z787 78),Z4168,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u23 Z1568 23),(R Z5423 u91 91),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2240,Z6328,Z2240,Z2240⟩⟩,⟨⟨(R u1 Z188 1),Z3390,Z7239,(R u1 Z188 1)⟩,⟨(R u117 Z1056 117),Z4428,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 Z1743 106),Z5617,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2445,Z6506,Z2445,Z2445⟩⟩,⟨⟨(R u65 Z428 65),Z3632,Z7475,(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z4708,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1937,(R (R Z5841 u48 48) u112 112),Z1937,Z1937⟩,⟨(R u117 Z2738 117),Z6738,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 (R u77 Z680 77) 78),Z3823,Z7719,(R u78 (R u77 Z680 77) 78)⟩,⟨(R Z1445 u91 91),(R (R Z5120 u48 48) u112 112),(R Z1445 u91 91),(R Z1445 u91 91)⟩,⟨(R u120 Z2068 120),Z6080,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2929 57),Z6906,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3207 u128 128),Z7098,(R u65 Z32 65)⟩,⟨Z877,Z4290,Z877,Z877⟩,⟨Z1606,(R Z5462 u91 91),Z1606,Z1606⟩,⟨(R u106 Z2282 106),Z6374,(R u106 Z2282 106),(R u106 Z2282 106)⟩⟩,⟨⟨(R Z254 u14 14),Z3469,Z7265,(R Z254 u14 14)⟩,⟨Z1104,Z4496,Z1104,Z1104⟩,⟨Z1793,(R (R Z5656 u48 48) u112 112),Z1793,Z1793⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6549,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z512,Z3684,Z7527,Z512⟩,⟨Z1313,(R (R (R Z4959 u48 48) u91 91) u112 112),Z1313,Z1313⟩,⟨Z1969,Z5954,Z1969,Z1969⟩,⟨(R u53 Z2759 53),Z6783,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z697 78),Z3876,Z7763,(R u78 Z697 78)⟩,⟨Z1501,(R (R Z5177 u48 48) u112 112),Z1501,Z1501⟩,⟨(R u106 Z2164 106),Z6138,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2945 121),Z6942,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u64 Z3271 64),Z7140,(R u4 (R u1 Z92 1) 4)⟩,⟨Z917,(R Z4338 u91 91),Z917,Z917⟩,⟨Z1633,Z5509,Z1633,Z1633⟩,⟨Z2348,Z6414,Z2348,Z2348⟩⟩,⟨⟨(R Z332 u87 87),Z3531,Z7408,(R Z332 u87 87)⟩,⟨Z1127,(R (R Z4623 u48 48) u112 112),Z1127,Z1127⟩,⟨(R u4 Z1836 4),Z5723,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u116 Z2647 116),Z6602,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u4 Z557 4),Z3732,Z7593,(R u4 Z557 4)⟩,⟨Z1344,(R (R Z5029 u48 48) u112 112),Z1344,Z1344⟩,⟨Z2002,Z5998,Z2002,Z2002⟩,⟨(R u53 Z2817 53),Z6829,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z730,Z4052,Z730,Z730⟩,⟨Z1530,Z5332,Z1530,Z1530⟩,⟨(R u106 Z2187 106),Z6193,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6982,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3351,Z7202,(R u68 Z161 68)⟩,⟨(R u4 Z984 4),Z4380,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1659,(R (R Z5559 u48 48) u112 112),Z1659,Z1659⟩,⟨Z2413,Z6458,Z2413,Z2413⟩⟩,⟨⟨(R u68 Z367 68),Z3579,Z7441,(R u68 Z367 68)⟩,⟨(R u23 Z1183 23),(R (R Z4668 u48 48) u112 112),(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨(R u53 Z1888 53),(R (R Z5796 u48 48) u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u116 Z2707 116),Z6658,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨Z595,Z3776,Z7657,Z595⟩,⟨Z1409,Z5087,Z1409,Z1409⟩,⟨Z2025,Z6044,Z2025,Z2025⟩,⟨(R u120 (R u116 Z2898 116) 120),Z6865,(R u120 (R u116 Z2898 116) 120),(R u120 (R u116 Z2898 116) 120)⟩⟩,⟨⟨(R u77 Z747 77),Z4126,(R u77 Z747 77),(R u77 Z747 77)⟩,⟨Z1548,Z5395,Z1548,Z1548⟩,⟨Z2220,Z6298,Z2220,Z2220⟩,⟨(R u121 Z3037 121),Z7009,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 (R u117 Z3148 117) 121),Z7072,(R u65 Z20 65)⟩,⟨(R Z809 u112 112),Z4182,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1572,(R Z5435 u91 91),Z1572,Z1572⟩,⟨Z2252,Z6336,Z2252,Z2252⟩⟩,⟨⟨(R u65 Z208 65),Z3417,Z7245,(R u65 Z208 65)⟩,⟨(R u117 Z1069 117),Z4446,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z1752 106),(R (R Z5632 u48 48) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2449 u112 112),Z6518,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R Z461 u14 14),Z3639,Z7490,(R Z461 u14 14)⟩,⟨(R u121 Z1271 121),Z4730,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1945,(R (R Z5846 u48 48) u112 112),Z1945,Z1945⟩,⟨(R u117 Z2742 117),Z6751,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 (R u77 Z684 77) 78),Z3837,Z7734,(R u78 (R u77 Z684 77) 78)⟩,⟨(R Z1470 u13 13),(R (R Z5131 u48 48) u112 112),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u57 Z2095 57),Z6092,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),Z6911,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u64 Z3219 64),Z7114,(R u4 (R u1 Z36 1) 4)⟩,⟨Z888,Z4302,Z888,Z888⟩,⟨(R u64 Z1615 64),(R (R (R Z5481 u48 48) u91 91) u112 112),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2306,Z6382,Z2306,Z2306⟩⟩,⟨⟨(R u78 Z268 78),Z3473,Z7274,(R u78 Z268 78)⟩,⟨Z1113,Z4520,Z1113,Z1113⟩,⟨Z1808,Z5681,Z1808,Z1808⟩,⟨Z2585,Z6557,Z2585,Z2585⟩⟩,⟨⟨Z518,Z3691,Z7549,Z518⟩,⟨Z1325,Z4978,Z1325,Z1325⟩,⟨Z1974,Z5970,Z1974,Z1974⟩,⟨(R u53 Z2763 53),Z6789,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z710,Z3880,Z7787,Z710⟩,⟨Z1507,Z5190,Z1507,Z1507⟩,⟨(R u106 Z2173 106),Z6148,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2950 57),Z6948,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u64 (R (R Z3290 u48 48) u56 56) 64),Z7160,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u23 Z935 23),(R Z4348 u91 91),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1638,Z5515,Z1638,Z1638⟩,⟨(R u106 Z2379 106),Z6424,(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨(R u4 Z339 4),Z3540,Z7424,(R u4 Z339 4)⟩,⟨(R u23 Z1135 23),Z4644,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5731,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨Z2665,Z6610,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z564 4),Z3738,Z7601,(R u4 Z564 4)⟩,⟨Z1352,(R (R Z5039 u48 48) u112 112),Z1352,Z1352⟩,⟨Z2008,Z6006,Z2008,Z2008⟩,⟨(R u53 (R u23 Z2821 23) 53),Z6834,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u77 Z734 77),(R Z4064 u91 91),(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u78 Z1534 78),Z5338,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2194,Z6202,Z2194,Z2194⟩,⟨(R u57 Z3002 57),Z6988,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3357,Z7209,(R u68 Z165 68)⟩,⟨(R u68 Z1004 68),(R (R Z4396 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u65 Z1689 65),(R (R Z5567 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2417,Z6470,Z2417,Z2417⟩⟩,⟨⟨(R u68 Z377 68),Z3586,Z7449,(R u68 Z377 68)⟩,⟨(R Z1208 u56 56),(R (R Z4672 u48 48) u112 112),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u117 Z1907 117),(R (R Z5801 u48 48) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),Z6689,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 (R u77 Z629 77) 78),Z3783,Z7682,(R u78 (R u77 Z629 77) 78)⟩,⟨Z1420,(R Z5097 u91 91),Z1420,Z1420⟩,⟨Z2029,Z6052,Z2029,Z2029⟩,⟨(R u57 Z2914 57),Z6886,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z751,Z4134,Z751,Z751⟩,⟨Z1556,(R (R Z5401 u48 48) u112 112),Z1556,Z1556⟩,⟨Z2224,Z6306,Z2224,Z2224⟩,⟨Z3068,Z7022,Z3068,Z3068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3171 64),Z7079,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R Z4254 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1589,(R Z5441 u91 91),Z1589,Z1589⟩,⟨(R Z2266 u42 42),Z6354,(R Z2266 u42 42),(R Z2266 u42 42)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3424,Z7251,(R u77 (R u65 Z218 65) 77)⟩,⟨Z1087,Z4458,Z1087,Z1087⟩,⟨Z1770,(R (R Z5637 u48 48) u112 112),Z1770,Z1770⟩,⟨Z2453,Z6537,Z2453,Z2453⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3645,Z7502,(R u106 (R u78 Z473 78) 106)⟩,⟨Z1288,(R (R Z4914 u48 48) u112 112),Z1288,Z1288⟩,⟨Z1954,Z5854,Z1954,Z1954⟩,⟨(R u117 Z2747 117),Z6755,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 (R u77 Z688 77) 78),Z3854,Z7738,(R u78 (R u77 Z688 77) 78)⟩,⟨Z1475,Z5146,Z1475,Z1475⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6114,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2937 121),Z6932,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3257,Z7122,(R u68 (R u65 Z62 65) 68)⟩,⟨Z899,(R Z4316 u91 91),Z899,Z899⟩,⟨(R u64 Z1619 64),(R (R (R Z5489 u48 48) u91 91) u112 112),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R Z2320 u13 13),Z6392,(R Z2320 u13 13),(R Z2320 u13 13)⟩⟩,⟨⟨Z281,Z3491,Z7280,Z281⟩,⟨Z1117,Z4546,Z1117,Z1117⟩,⟨Z1816,(R (R Z5688 u48 48) u112 112),Z1816,Z1816⟩,⟨Z2605,Z6574,Z2605,Z2605⟩⟩,⟨⟨(R Z543 u91 91),Z3719,Z7569,(R Z543 u91 91)⟩,⟨Z1329,(R (R Z4995 u48 48) u112 112),Z1329,Z1329⟩,⟨Z1978,Z5978,Z1978,Z1978⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6803,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z714,Z3884,Z7799,Z714⟩,⟨Z1515,(R Z5316 u91 91),Z1515,Z1515⟩,⟨(R u106 Z2177 106),Z6176,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2973 121),Z6952,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3323,Z7192,(R u4 Z153 4)⟩,⟨(R Z967 u91 91),(R Z4360 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1646,(R (R Z5525 u48 48) u112 112),Z1646,Z1646⟩,⟨(R u78 Z2383 78),Z6434,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u4 Z346 4),Z3550,Z7431,(R u4 Z346 4)⟩,⟨(R u23 Z1141 23),(R (R Z4653 u48 48) u112 112),(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨(R u68 Z1862 68),(R (R Z5736 u48 48) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6630,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u68 Z580 68),Z3745,Z7639,(R u68 Z580 68)⟩,⟨Z1366,Z5074,Z1366,Z1366⟩,⟨Z2012,Z6014,Z2012,Z2012⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6843,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z738,Z4088,Z738,Z738⟩,⟨(R u78 Z1538 78),(R (R Z5345 u48 48) u112 112),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2199,Z6212,Z2199,Z2199⟩,⟨(R u57 Z3012 57),Z6997,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3375,Z7218,(R u68 Z169 68)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z4410,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u65 Z1703 65),Z5574,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2421,Z6480,Z2421,Z2421⟩⟩,⟨⟨Z387,Z3593,Z7455,Z387⟩,⟨(R u120 Z1223 120),Z4686,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u117 Z1914 117),(R (R Z5818 u48 48) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2726 53),Z6719,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),Z3789,Z7692,(R u78 (R u77 Z634 77) 78)⟩,⟨Z1435,Z5103,Z1435,Z1435⟩,⟨(R Z2052 u48 48),Z6061,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2919 57),Z6892,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z766,Z4142,Z766,Z766⟩,⟨Z1560,Z5410,Z1560,Z1560⟩,⟨Z2232,Z6312,Z2232,Z2232⟩,⟨(R u116 Z3087 116),Z7038,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3105,Z7044,(R u1 Z9 1)⟩,⟨(R Z783 u48 48),Z4156,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1565,(R Z5419 u91 91),Z1565,Z1565⟩,⟨Z2237,Z6322,Z2237,Z2237⟩⟩,⟨⟨(R u68 Z174 68),Z3384,Z7232,(R u68 Z174 68)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z4420,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R Z1736 u42 42),(R (R Z5591 u48 48) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2441,Z6496,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z422 65),Z3603,Z7464,(R u65 Z422 65)⟩,⟨Z1235,Z4702,Z1235,Z1235⟩,⟨Z1931,Z5837,Z1931,Z1931⟩,⟨(R u53 Z2735 53),Z6728,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u77 Z644 77),Z3806,Z7706,(R u77 Z644 77)⟩,⟨(R Z1442 u91 91),Z5114,(R Z1442 u91 91),(R Z1442 u91 91)⟩,⟨Z2060,Z6070,Z2060,Z2060⟩,⟨(R u57 Z2926 57),Z6903,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3183,Z7091,(R u65 Z29 65)⟩,⟨Z859,Z4272,Z859,Z859⟩,⟨(R Z1603 u87 87),(R Z5451 u91 91),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R u106 Z2272 106),Z6368,(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨(R Z250 u14 14),Z3462,Z7260,(R Z250 u14 14)⟩,⟨Z1100,(R (R Z4486 u48 48) u112 112),Z1100,Z1100⟩,⟨Z1789,Z5646,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6545,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z3677,Z7518,(R u106 (R u78 Z485 78) 106)⟩,⟨Z1305,Z4950,Z1305,Z1305⟩,⟨Z1965,Z5868,Z1965,Z1965⟩,⟨(R u117 Z2752 117),Z6779,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z693 78),Z3873,Z7756,(R u78 Z693 78)⟩,⟨(R u77 Z1487 77),(R (R Z5173 u48 48) u112 112),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u121 Z2125 121),Z6130,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),Z6937,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3263,Z7133,(R u4 (R u1 Z89 1) 4)⟩,⟨Z914,(R Z4328 u91 91),Z914,Z914⟩,⟨(R u64 Z1624 64),(R Z5501 u91 91),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u77 Z2334 77),Z6409,(R u77 Z2334 77),(R u77 Z2334 77)⟩⟩,⟨⟨(R Z328 u87 87),Z3505,Z7400,(R Z328 u87 87)⟩,⟨Z1124,Z4604,Z1124,Z1124⟩,⟨(R u4 Z1827 4),Z5700,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2639,Z6588,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z551 4),Z3727,Z7588,(R u4 Z551 4)⟩,⟨Z1338,Z5021,Z1338,Z1338⟩,⟨Z1995,Z5989,Z1995,Z1995⟩,⟨(R u117 Z2788 117),Z6823,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z725,Z3891,Z7837,Z725⟩,⟨Z1527,Z5327,Z1527,Z1527⟩,⟨(R u106 Z2184 106),Z6189,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2979 121),Z6972,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3337,Z7197,(R u4 Z158 4)⟩,⟨(R u4 Z976 4),Z4370,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1656 u128 128),Z5539,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u78 Z2394 78),Z6453,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u68 Z361 68),Z3574,Z7438,(R u68 Z361 68)⟩,⟨(R u23 Z1154 23),(R (R Z4665 u48 48) u112 112),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u53 Z1879 53),Z5790,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6644,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u68 Z589 68),Z3756,Z7648,(R u68 Z589 68)⟩,⟨Z1400,(R (R Z5081 u48 48) u112 112),Z1400,Z1400⟩,⟨Z2022,Z6034,Z2022,Z2022⟩,⟨(R u120 (R u116 Z2892 116) 120),Z6857,(R u120 (R u116 Z2892 116) 120),(R u120 (R u116 Z2892 116) 120)⟩⟩,⟨⟨(R u77 Z744 77),Z4114,(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R u78 Z1543 78),Z5371,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2215,Z6224,Z2215,Z2215⟩,⟨(R u121 Z3027 121),Z7004,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u53 Z3123 53) 57),Z7050,(R u1 Z15 1)⟩,⟨Z790,Z4170,Z790,Z790⟩,⟨Z1569,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1569,Z1569⟩,⟨Z2241,Z6330,Z2241,Z2241⟩⟩,⟨⟨(R u65 Z202 65),Z3412,Z7242,(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),Z4436,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1744,(R (R Z5618 u48 48) u112 112),Z1744,Z1744⟩,⟨Z2446,Z6508,Z2446,Z2446⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z3633,Z7476,(R u77 (R u65 Z430 65) 77)⟩,⟨(R u57 Z1251 57),Z4722,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1939,(R (R Z5842 u48 48) u112 112),Z1939,Z1939⟩,⟨(R u117 Z2739 117),Z6740,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 (R u77 Z681 77) 78),Z3830,Z7720,(R u78 (R u77 Z681 77) 78)⟩,⟨Z1446,Z5121,Z1446,Z1446⟩,⟨(R u120 Z2072 120),Z6084,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2930 121),Z6907,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3208 u128 128),Z7103,(R u65 Z33 65)⟩,⟨Z882,Z4292,Z882,Z882⟩,⟨(R u64 Z1610 64),(R Z5473 u91 91),(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R u106 Z2284 106),Z6376,(R u106 Z2284 106),(R u106 Z2284 106)⟩⟩,⟨⟨(R u78 Z262 78),Z3470,Z7266,(R u78 Z262 78)⟩,⟨Z1105,Z4508,Z1105,Z1105⟩,⟨Z1796,Z5658,Z1796,Z1796⟩,⟨Z2560,Z6550,Z2560,Z2560⟩⟩,⟨⟨Z514,Z3686,Z7528,Z514⟩,⟨Z1316,(R (R Z4972 u48 48) u112 112),Z1316,Z1316⟩,⟨Z1971,Z5956,Z1971,Z1971⟩,⟨(R u53 Z2760 53),Z6784,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z698 78),Z3877,Z7773,(R u78 Z698 78)⟩,⟨Z1502,Z5184,Z1502,Z1502⟩,⟨(R u106 Z2167 106),Z6142,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2946,Z6943,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u64 Z3277 64),Z7141,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u23 Z922 23),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨Z1634,Z5510,Z1634,Z1634⟩,⟨Z2356,Z6416,Z2356,Z2356⟩⟩,⟨⟨(R Z333 u87 87),Z3534,Z7412,(R Z333 u87 87)⟩,⟨Z1128,(R (R Z4624 u48 48) u112 112),Z1128,Z1128⟩,⟨(R u68 Z1848 68),Z5724,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u116 Z2648 116),Z6604,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u4 Z560 4),Z3733,Z7594,(R u4 Z560 4)⟩,⟨Z1346,Z5035,Z1346,Z1346⟩,⟨Z2003,Z6000,Z2003,Z2003⟩,⟨(R u53 Z2818 53),Z6830,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z731 u13 13),Z4058,(R Z731 u13 13),(R Z731 u13 13)⟩,⟨Z1531,(R (R Z5333 u48 48) u112 112),Z1531,Z1531⟩,⟨(R u106 Z2188 106),Z6194,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2999,Z6983,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3352,Z7204,(R u68 Z162 68)⟩,⟨(R u4 Z987 4),Z4388,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u1 Z1663 1),Z5563,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2414,Z6460,Z2414,Z2414⟩⟩,⟨⟨(R u68 Z371 68),Z3582,Z7444,(R u68 Z371 68)⟩,⟨(R u23 Z1184 23),(R (R Z4669 u48 48) u112 112),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R u117 Z1900 117),(R (R Z5797 u48 48) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6664,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u78 (R u77 Z626 77) 78),Z3778,Z7661,(R u78 (R u77 Z626 77) 78)⟩,⟨Z1415,(R Z5088 u91 91),Z1415,Z1415⟩,⟨Z2026,Z6046,Z2026,Z2026⟩,⟨(R u120 Z2901 120),Z6871,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z748,Z4127,Z748,Z748⟩,⟨Z1553,(R (R Z5397 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2221,Z6300,Z2221,Z2221⟩,⟨(R u121 Z3039 121),Z7011,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u117 Z3149 117) 121),Z7073,(R u65 Z21 65)⟩,⟨Z811,Z4184,Z811,Z811⟩,⟨(R u23 Z1573 23),(R (R (R Z5436 u48 48) u91 91) u112 112),(R u23 Z1573 23),(R u23 Z1573 23)⟩,⟨(R (R Z2263 u42 42) u48 48),Z6338,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3418,Z7248,(R u77 (R u65 Z212 65) 77)⟩,⟨(R Z1070 u87 87),Z4448,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u106 Z1755 106),(R (R Z5633 u48 48) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2450 u112 112),Z6521,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3641,Z7491,(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1279 121),Z4732,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1947,(R (R Z5850 u48 48) u112 112),Z1947,Z1947⟩,⟨(R u117 Z2743 117),Z6752,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 (R u77 Z685 77) 78),Z3839,Z7735,(R u78 (R u77 Z685 77) 78)⟩,⟨(R Z1471 u13 13),Z5135,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u57 Z2100 57),Z6102,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2934 121),Z6912,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u64 Z3221 64),Z7115,(R u4 (R u1 Z37 1) 4)⟩,⟨Z890,Z4308,Z890,Z890⟩,⟨(R u64 Z1616 64),(R Z5482 u91 91),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2316,Z6384,Z2316,Z2316⟩⟩,⟨⟨(R u78 Z269 78),Z3475,Z7275,(R u78 Z269 78)⟩,⟨Z1114,Z4524,Z1114,Z1114⟩,⟨Z1813,Z5682,Z1813,Z1813⟩,⟨(R u116 Z2598 116),Z6558,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z526,Z3692,Z7554,Z526⟩,⟨Z1326,Z4983,Z1326,Z1326⟩,⟨Z1975,Z5972,Z1975,Z1975⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6790,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z711,Z3881,Z7788,Z711⟩,⟨Z1509,Z5192,Z1509,Z1509⟩,⟨(R u106 Z2174 106),Z6152,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2951 57),Z6949,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3317,Z7167,(R u4 Z145 4)⟩,⟨Z941,(R Z4350 u91 91),Z941,Z941⟩,⟨Z1640,Z5516,Z1640,Z1640⟩,⟨(R u106 Z2380 106),Z6426,(R u106 Z2380 106),(R u106 Z2380 106)⟩⟩,⟨⟨(R u4 Z340 4),Z3543,Z7425,(R u4 Z340 4)⟩,⟨(R u23 Z1137 23),Z4648,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R u68 Z1857 68),(R (R Z5732 u48 48) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6612,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u4 Z566 4),Z3739,Z7602,(R u4 Z566 4)⟩,⟨Z1358,(R (R Z5040 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2009,Z6008,Z2009,Z2009⟩,⟨(R u53 (R u23 Z2822 23) 53),Z6835,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u77 Z735 77),Z4066,(R u77 Z735 77),(R u77 Z735 77)⟩,⟨Z1535,Z5339,Z1535,Z1535⟩,⟨Z2195,Z6206,Z2195,Z2195⟩,⟨(R u57 Z3003 57),Z6989,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3359,Z7212,(R u68 Z166 68)⟩,⟨(R u116 (R u68 Z1006 68) 116),Z4398,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u65 Z1692 65),(R (R Z5569 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2418,Z6474,Z2418,Z2418⟩⟩,⟨⟨(R u68 Z378 68),Z3587,Z7450,(R u68 Z378 68)⟩,⟨Z1219,Z4674,Z1219,Z1219⟩,⟨(R u117 Z1909 117),Z5809,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2723 53),Z6716,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),Z3784,Z7688,(R u78 (R u77 Z631 77) 78)⟩,⟨Z1431,(R Z5100 u91 91),Z1431,Z1431⟩,⟨Z2030,Z6054,Z2030,Z2030⟩,⟨(R u57 Z2916 57),Z6887,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z756,Z4136,Z756,Z756⟩,⟨Z1557,(R (R Z5402 u48 48) u112 112),Z1557,Z1557⟩,⟨Z2225,Z6308,Z2225,Z2225⟩,⟨(R u64 Z3071 64),Z7024,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3172 64),Z7083,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z4258,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1595,(R Z5442 u91 91),Z1595,Z1595⟩,⟨(R Z2267 u48 48),Z6358,(R Z2267 u48 48),(R Z2267 u48 48)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3425,Z7252,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1088,Z4462,Z1088,Z1088⟩,⟨Z1771,Z5638,Z1771,Z1771⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6538,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u106 Z476 106),Z3647,Z7503,(R u106 Z476 106)⟩,⟨Z1293,Z4919,Z1293,Z1293⟩,⟨Z1957,Z5855,Z1957,Z1957⟩,⟨(R u117 Z2748 117),Z6756,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z689 78),Z3860,Z7743,(R u78 Z689 78)⟩,⟨(R u77 Z1476 77),(R (R Z5158 u48 48) u112 112),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6118,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2938 121),Z6933,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3258 u128 128),Z7123,(R u68 (R u65 Z63 65) 68)⟩,⟨Z901,(R Z4318 u91 91),Z901,Z901⟩,⟨Z1620,(R (R (R Z5491 u48 48) u91 91) u112 112),Z1620,Z1620⟩,⟨(R Z2321 u13 13),Z6402,(R Z2321 u13 13),(R Z2321 u13 13)⟩⟩,⟨⟨(R u23 Z289 23),Z3493,Z7284,(R u23 Z289 23)⟩,⟨Z1118,Z4548,Z1118,Z1118⟩,⟨Z1817,(R (R Z5690 u48 48) u112 112),Z1817,Z1817⟩,⟨Z2611,Z6576,Z2611,Z2611⟩⟩,⟨⟨(R Z544 u91 91),Z3721,Z7575,(R Z544 u91 91)⟩,⟨Z1331,Z5003,Z1331,Z1331⟩,⟨Z1982,Z5982,Z1982,Z1982⟩,⟨(R u117 Z2784 117),Z6808,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z715,Z3885,Z7805,Z715⟩,⟨Z1518,(R Z5319 u91 91),Z1518,Z1518⟩,⟨(R u106 Z2179 106),Z6178,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6956,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3325,Z7193,(R u4 Z154 4)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4362 u91 91),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1649,Z5526,Z1649,Z1649⟩,⟨(R u78 Z2384 78),Z6438,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u4 Z347 4),Z3563,Z7434,(R u4 Z347 4)⟩,⟨(R u23 Z1146 23),(R (R Z4654 u48 48) u112 112),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R u116 (R u68 Z1863 68) 116),(R (R Z5737 u48 48) u112 112),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6632,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u68 Z581 68),Z3746,Z7640,(R u68 Z581 68)⟩,⟨Z1367,Z5075,Z1367,Z1367⟩,⟨Z2014,Z6018,Z2014,Z2014⟩,⟨(R u117 Z2843 117),Z6845,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z740,Z4092,Z740,Z740⟩,⟨Z1539,Z5346,Z1539,Z1539⟩,⟨Z2202,Z6214,Z2202,Z2202⟩,⟨(R u57 Z3013 57),Z6998,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3376,Z7223,(R u68 Z170 68)⟩,⟨(R u68 Z1013 68),Z4412,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1706,Z5576,Z1706,Z1706⟩,⟨(R Z2426 u48 48),Z6482,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u1 Z389 1),Z3594,Z7456,(R u1 Z389 1)⟩,⟨(R u120 Z1224 120),Z4688,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u117 Z1917 117),(R (R Z5820 u48 48) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2728 53),Z6721,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),Z3792,Z7693,(R u78 (R u77 Z635 77) 78)⟩,⟨Z1436,(R (R Z5108 u48 48) u112 112),Z1436,Z1436⟩,⟨(R (R Z2054 u48 48) u56 56),Z6062,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z2920 57),Z6895,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z779 u14 14),Z4143,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u23 Z1561 23),Z5411,(R u23 Z1561 23),(R u23 Z1561 23)⟩,⟨Z2233,Z6314,Z2233,Z2233⟩,⟨(R u116 Z3092 116),Z7039,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u57 (R u53 Z3110 53) 57),Z7046,(R u1 Z12 1)⟩,⟨(R (R Z784 u14 14) u48 48),(R (R Z4162 u48 48) u112 112),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1566,(R Z5420 u91 91),Z1566,Z1566⟩,⟨Z2238,Z6324,Z2238,Z2238⟩⟩,⟨⟨Z175,Z3385,Z7235,Z175⟩,⟨(R u53 Z1032 53),Z4422,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1737 u42 42),Z5592,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2443,Z6500,Z2443,Z2443⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3613,Z7470,(R u77 (R u65 Z424 65) 77)⟩,⟨(R u57 Z1239 57),Z4704,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1933,(R (R Z5838 u48 48) u112 112),Z1933,Z1933⟩,⟨(R u53 Z2736 53),Z6734,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u77 Z651 77),Z3808,Z7708,(R u77 Z651 77)⟩,⟨(R Z1443 u91 91),Z5115,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u120 Z2062 120),Z6072,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2927 57),Z6904,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3205 u128 128),Z7092,(R u65 Z30 65)⟩,⟨Z864,(R (R Z4286 u48 48) u112 112),Z864,Z864⟩,⟨(R (R Z1604 u87 87) u91 91),(R Z5452 u91 91),(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨Z2276,Z6370,Z2276,Z2276⟩⟩,⟨⟨Z251,Z3465,Z7261,Z251⟩,⟨Z1101,(R (R Z4488 u48 48) u112 112),Z1101,Z1101⟩,⟨Z1791,Z5650,Z1791,Z1791⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6546,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z493,Z3682,Z7522,Z493⟩,⟨Z1310,Z4951,Z1310,Z1310⟩,⟨Z1966,Z5872,Z1966,Z1966⟩,⟨Z2753,Z6781,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z694 78),Z3874,Z7759,(R u78 Z694 78)⟩,⟨Z1495,(R (R Z5175 u48 48) u112 112),Z1495,Z1495⟩,⟨(R u121 Z2126 121),Z6132,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),Z6940,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u64 Z3265 64),Z7134,(R u4 (R u1 Z90 1) 4)⟩,⟨Z915,(R Z4334 u91 91),Z915,Z915⟩,⟨(R u64 Z1625 64),(R Z5506 u91 91),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u77 Z2336 77),Z6410,(R u77 Z2336 77),(R u77 Z2336 77)⟩⟩,⟨⟨Z329,Z3527,Z7401,Z329⟩,⟨Z1125,Z4616,Z1125,Z1125⟩,⟨(R u4 Z1831 4),Z5717,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2645 116),Z6590,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u4 Z554 4),Z3729,Z7591,(R u4 Z554 4)⟩,⟨Z1339,(R (R Z5022 u48 48) u112 112),Z1339,Z1339⟩,⟨Z1998,Z5990,Z1998,Z1998⟩,⟨(R u117 Z2789 117),Z6825,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z728 u13 13),(R Z3915 u91 91),Z7843,(R Z728 u13 13)⟩,⟨Z1528,Z5328,Z1528,Z1528⟩,⟨(R u106 Z2185 106),Z6190,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6976,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3339,Z7198,(R u68 Z159 68)⟩,⟨(R u4 Z978 4),Z4372,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1657 u128 128),(R (R Z5552 u48 48) u112 112),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2401,Z6454,Z2401,Z2401⟩⟩,⟨⟨(R u68 Z365 68),Z3575,Z7439,(R u68 Z365 68)⟩,⟨(R u23 Z1155 23),(R (R Z4666 u48 48) u112 112),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u53 Z1881 53),Z5794,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 (R u116 Z2705 116) 120),Z6654,(R u120 (R u116 Z2705 116) 120),(R u120 (R u116 Z2705 116) 120)⟩⟩,⟨⟨(R u68 Z590 68),Z3763,Z7649,(R u68 Z590 68)⟩,⟨Z1401,Z5082,Z1401,Z1401⟩,⟨Z2023,Z6036,Z2023,Z2023⟩,⟨(R u120 Z2895 120),Z6859,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u77 Z745 77),Z4116,(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u78 Z1545 78),(R (R Z5383 u48 48) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2216,Z6294,Z2216,Z2216⟩,⟨(R u121 Z3028 121),Z7005,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 (R u117 Z3136 117) 121),Z7068,(R u1 Z16 1)⟩,⟨(R u78 Z796 78),Z4172,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u23 Z1570 23),(R Z5425 u91 91),(R u23 Z1570 23),(R u23 Z1570 23)⟩,⟨Z2242,Z6332,Z2242,Z2242⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3413,Z7243,(R u77 (R u65 Z206 65) 77)⟩,⟨(R u117 Z1059 117),(R (R Z4442 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u106 Z1746 106),(R (R Z5625 u48 48) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2447,Z6510,Z2447,Z2447⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z3635,Z7480,(R u77 (R u65 Z431 65) 77)⟩,⟨(R u121 Z1268 121),Z4726,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1942,(R (R Z5844 u48 48) u112 112),Z1942,Z1942⟩,⟨(R u117 Z2740 117),Z6749,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 (R u77 Z682 77) 78),Z3833,Z7724,(R u78 (R u77 Z682 77) 78)⟩,⟨Z1447,Z5125,Z1447,Z1447⟩,⟨(R Z2078 u112 112),Z6086,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2931 121),Z6908,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3209,Z7107,(R u65 Z34 65)⟩,⟨Z885,Z4294,Z885,Z885⟩,⟨(R u64 Z1613 64),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R Z2293 u112 112),Z6378,(R Z2293 u112 112),(R Z2293 u112 112)⟩⟩,⟨⟨(R u78 Z263 78),Z3471,Z7267,(R u78 Z263 78)⟩,⟨Z1108,Z4510,Z1108,Z1108⟩,⟨Z1802,(R (R Z5673 u48 48) u112 112),Z1802,Z1802⟩,⟨(R Z2581 u52 52),Z6552,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z515,Z3689,Z7535,Z515⟩,⟨Z1319,Z4976,Z1319,Z1319⟩,⟨Z1972,Z5958,Z1972,Z1972⟩,⟨(R u53 Z2761 53),Z6785,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z704 78),Z3878,Z7779,(R u78 Z704 78)⟩,⟨Z1504,Z5185,Z1504,Z1504⟩,⟨(R u106 Z2169 106),Z6144,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2947 57),Z6946,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u64 (R (R Z3288 u48 48) u56 56) 64),Z7142,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u23 Z924 23),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨Z1635,Z5513,Z1635,Z1635⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6418,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩⟩,⟨⟨Z334,Z3538,Z7414,Z334⟩,⟨(R u23 Z1132 23),Z4626,(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨(R u68 Z1851 68),(R (R Z5725 u48 48) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u116 Z2649 116),Z6606,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u4 Z561 4),Z3735,Z7598,(R u4 Z561 4)⟩,⟨Z1347,(R (R Z5036 u48 48) u112 112),Z1347,Z1347⟩,⟨Z2004,Z6002,Z2004,Z2004⟩,⟨(R u53 (R u23 Z2819 23) 53),Z6831,(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u77 Z732 77),Z4060,(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u78 Z1532 78),Z5334,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2189,Z6196,Z2189,Z2189⟩,⟨(R u57 Z3000 57),Z6986,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3353,Z7205,(R u68 Z163 68)⟩,⟨(R u68 Z999 68),Z4390,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u1 Z1668 1),Z5564,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2415,Z6462,Z2415,Z2415⟩⟩,⟨⟨(R u68 Z372 68),Z3583,Z7445,(R u68 Z372 68)⟩,⟨(R u23 Z1187 23),(R (R Z4670 u48 48) u112 112),(R u23 Z1187 23),(R u23 Z1187 23)⟩,⟨(R u117 Z1903 117),(R (R Z5799 u48 48) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u116 Z2710 116) 120),Z6676,(R u120 (R u116 Z2710 116) 120),(R u120 (R u116 Z2710 116) 120)⟩⟩,⟨⟨(R u78 (R u77 Z627 77) 78),Z3780,Z7663,(R u78 (R u77 Z627 77) 78)⟩,⟨Z1418,(R Z5089 u91 91),Z1418,Z1418⟩,⟨Z2027,Z6048,Z2027,Z2027⟩,⟨(R u120 (R u116 Z2904 116) 120),Z6878,(R u120 (R u116 Z2904 116) 120),(R u120 (R u116 Z2904 116) 120)⟩⟩,⟨⟨Z749,Z4128,Z749,Z749⟩,⟨Z1554,(R (R Z5398 u48 48) u112 112),Z1554,Z1554⟩,⟨Z2222,Z6302,Z2222,Z2222⟩,⟨(R Z3050 u91 91),Z7018,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3158,Z7076,(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z4186,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1582,(R Z5437 u91 91),Z1582,Z1582⟩,⟨(R (R Z2264 u42 42) u48 48),Z6340,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩⟩,⟨⟨(R u65 Z213 65),Z3420,Z7249,(R u65 Z213 65)⟩,⟨Z1076,Z4450,Z1076,Z1076⟩,⟨Z1761,(R (R Z5635 u48 48) u112 112),Z1761,Z1761⟩,⟨(R Z2451 u112 112),Z6533,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R Z464 u42 42),Z3642,Z7492,(R Z464 u42 42)⟩,⟨(R u121 Z1280 121),Z4905,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1951,(R (R Z5851 u48 48) u112 112),Z1951,Z1951⟩,⟨(R u117 Z2744 117),Z6753,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 (R u77 Z686 77) 78),Z3840,Z7736,(R u78 (R u77 Z686 77) 78)⟩,⟨(R Z1472 u13 13),(R (R Z5141 u48 48) u112 112),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u57 Z2102 57),Z6110,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2935 121),Z6913,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3237,Z7118,(R u4 (R u1 Z38 1) 4)⟩,⟨Z895,Z4310,Z895,Z895⟩,⟨Z1617,(R Z5486 u91 91),Z1617,Z1617⟩,⟨(R Z2318 u13 13),Z6386,(R Z2318 u13 13),(R Z2318 u13 13)⟩⟩,⟨⟨(R u78 Z274 78),Z3488,Z7278,(R u78 Z274 78)⟩,⟨Z1115,(R (R Z4528 u48 48) u112 112),Z1115,Z1115⟩,⟨Z1814,Z5685,Z1814,Z1814⟩,⟨(R u116 Z2601 116),Z6570,(R u116 Z2601 116),(R u116 Z2601 116)⟩⟩,⟨⟨(R Z540 u91 91),Z3696,Z7558,(R Z540 u91 91)⟩,⟨Z1327,(R (R Z4984 u48 48) u112 112),Z1327,Z1327⟩,⟨Z1976,Z5974,Z1976,Z1976⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6793,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z712,Z3882,Z7791,Z712⟩,⟨Z1511,(R Z5313 u91 91),Z1511,Z1511⟩,⟨(R u106 Z2175 106),Z6158,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2953 57),Z6950,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3319,Z7190,(R u4 Z147 4)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z4352 u91 91),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1643,Z5519,Z1643,Z1643⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6428,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩⟩,⟨⟨(R u4 Z341 4),Z3546,Z7428,(R u4 Z341 4)⟩,⟨(R u23 Z1139 23),(R (R Z4650 u48 48) u112 112),(R u23 Z1139 23),(R u23 Z1139 23)⟩,⟨(R u68 Z1859 68),(R (R Z5733 u48 48) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2694 116),Z6614,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u68 Z574 68),Z3741,Z7627,(R u68 Z574 68)⟩,⟨Z1363,(R (R Z5041 u48 48) u112 112),Z1363,Z1363⟩,⟨Z2010,Z6010,Z2010,Z2010⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6836,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z736,Z4072,Z736,Z736⟩,⟨(R u78 Z1536 78),Z5340,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2196,Z6208,Z2196,Z2196⟩,⟨(R u57 Z3010 57),Z6992,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3372,Z7216,(R u68 Z167 68)⟩,⟨(R u68 Z1008 68),Z4400,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u65 Z1698 65),(R (R Z5570 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2419,Z6476,Z2419,Z2419⟩⟩,⟨⟨(R u68 Z379 68),Z3589,Z7453,(R u68 Z379 68)⟩,⟨(R u120 Z1221 120),Z4676,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u117 Z1911 117),Z5816,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2724 53),Z6717,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),Z3786,Z7689,(R u78 (R u77 Z632 77) 78)⟩,⟨Z1432,(R Z5101 u91 91),Z1432,Z1432⟩,⟨Z2031,Z6058,Z2031,Z2031⟩,⟨(R u57 Z2917 57),Z6890,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z758,Z4138,Z758,Z758⟩,⟨(R u23 Z1558 23),Z5403,(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨Z2226,Z6309,Z2226,Z2226⟩,⟨(R Z3076 u52 52),Z7028,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3173 64),Z7085,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z4260,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1600 u87 87) u91 91),(R Z5443 u91 91),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6361,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩⟩,⟨⟨Z228,Z3427,Z7253,Z228⟩,⟨Z1090,Z4464,Z1090,Z1090⟩,⟨Z1782,Z5641,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6541,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z478 78),Z3651,Z7509,(R u78 Z478 78)⟩,⟨Z1299,(R Z4937 u91 91),Z1299,Z1299⟩,⟨Z1961,Z5856,Z1961,Z1961⟩,⟨(R u117 Z2749 117),Z6757,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z690 78),Z3861,Z7745,(R u78 Z690 78)⟩,⟨(R u77 Z1481 77),(R (R Z5165 u48 48) u112 112),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6122,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2939 121),Z6934,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3259 u128 128),Z7124,(R u68 (R u65 Z64 65) 68)⟩,⟨Z908,(R Z4320 u91 91),Z908,Z908⟩,⟨(R u64 Z1621 64),(R (R (R Z5492 u48 48) u91 91) u112 112),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u77 Z2325 77),Z6404,(R u77 Z2325 77),(R u77 Z2325 77)⟩⟩,⟨⟨(R u23 Z301 23),Z3495,Z7287,(R u23 Z301 23)⟩,⟨Z1119,Z4552,Z1119,Z1119⟩,⟨Z1818,(R (R Z5691 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2613,Z6578,Z2613,Z2613⟩⟩,⟨⟨(R Z545 u91 91),Z3722,Z7578,(R Z545 u91 91)⟩,⟨Z1335,Z5004,Z1335,Z1335⟩,⟨Z1984,Z5984,Z1984,Z1984⟩,⟨(R u117 Z2785 117),Z6809,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z722,Z3886,Z7812,Z722⟩,⟨(R Z1521 u14 14),(R (R (R Z5320 u48 48) u91 91) u112 112),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u106 Z2180 106),Z6182,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2976 121),Z6960,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3331,Z7194,(R u4 Z155 4)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4364 u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1653,Z5529,Z1653,Z1653⟩,⟨(R u106 Z2391 106),Z6440,(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨(R u4 Z351 4),Z3566,Z7435,(R u4 Z351 4)⟩,⟨(R u23 Z1148 23),(R (R Z4656 u48 48) u112 112),(R u23 Z1148 23),(R u23 Z1148 23)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5750,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u120 (R u116 Z2699 116) 120),Z6636,(R u120 (R u116 Z2699 116) 120),(R u120 (R u116 Z2699 116) 120)⟩⟩,⟨⟨(R u68 Z583 68),Z3747,Z7643,(R u68 Z583 68)⟩,⟨Z1394,Z5076,Z1394,Z1394⟩,⟨Z2016,Z6020,Z2016,Z2016⟩,⟨(R u117 Z2844 117),Z6852,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z741,(R (R Z4096 u48 48) u112 112),Z741,Z741⟩,⟨(R u78 Z1540 78),Z5350,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2207,Z6216,Z2207,Z2207⟩,⟨(R u57 Z3014 57),Z7001,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3378,Z7224,(R u68 Z171 68)⟩,⟨(R u116 (R u68 Z1015 68) 116),Z4414,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨Z2438,Z6484,Z2438,Z2438⟩⟩,⟨⟨(R u65 Z415 65),Z3595,Z7457,(R u65 Z415 65)⟩,⟨(R u120 Z1226 120),Z4690,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1919,(R (R Z5821 u48 48) u112 112),Z1919,Z1919⟩,⟨(R u53 Z2729 53),Z6722,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u77 Z637 77),Z3801,Z7694,(R u77 Z637 77)⟩,⟨Z1438,Z5109,Z1438,Z1438⟩,⟨(R (R Z2055 u48 48) u56 56),Z6064,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z2921 57),Z6897,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4144,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u23 Z1562 23),Z5415,(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨Z2234,Z6316,Z2234,Z2234⟩,⟨(R u116 Z3093 116),Z7040,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R u57 (R u53 Z3116 53) 57),Z7047,(R u1 Z13 1)⟩,⟨(R u78 Z785 78),(R (R Z4164 u48 48) u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u23 Z1567 23),(R Z5422 u91 91),(R u23 Z1567 23),(R u23 Z1567 23)⟩,⟨Z2239,Z6326,Z2239,Z2239⟩⟩,⟨⟨(R u1 Z176 1),Z3386,Z7238,(R u1 Z176 1)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z4424,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u106 Z1740 106),(R (R Z5601 u48 48) u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2444,Z6502,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z427 65),Z3620,Z7471,(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z4706,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1935,(R (R Z5840 u48 48) u112 112),Z1935,Z1935⟩,⟨(R u117 Z2737 117),Z6737,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 (R u77 Z679 77) 78),Z3809,Z7715,(R u78 (R u77 Z679 77) 78)⟩,⟨(R Z1444 u91 91),Z5118,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u120 Z2066 120),Z6078,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2928 57),Z6905,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3206 u128 128),Z7096,(R u65 Z31 65)⟩,⟨Z869,(R (R Z4288 u48 48) u112 112),Z869,Z869⟩,⟨(R (R Z1605 u87 87) u91 91),(R (R (R Z5457 u48 48) u91 91) u112 112),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨Z2278,Z6372,Z2278,Z2278⟩⟩,⟨⟨(R Z253 u14 14),Z3467,Z7262,(R Z253 u14 14)⟩,⟨Z1103,Z4490,Z1103,Z1103⟩,⟨Z1792,Z5652,Z1792,Z1792⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6548,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z500,Z3683,Z7526,Z500⟩,⟨Z1311,(R Z4952 u91 91),Z1311,Z1311⟩,⟨Z1968,Z5914,Z1968,Z1968⟩,⟨(R u53 Z2758 53),Z6782,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z696 78),Z3875,Z7760,(R u78 Z696 78)⟩,⟨Z1500,(R (R Z5176 u48 48) u112 112),Z1500,Z1500⟩,⟨(R u106 Z2163 106),Z6136,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2944 121),Z6941,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u64 Z3268 64),Z7138,(R u4 (R u1 Z91 1) 4)⟩,⟨Z916,(R Z4336 u91 91),Z916,Z916⟩,⟨(R u64 Z1626 64),(R Z5508 u91 91),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2342,Z6412,Z2342,Z2342⟩⟩,⟨⟨(R Z330 u87 87),Z3530,Z7402,(R Z330 u87 87)⟩,⟨Z1126,Z4620,Z1126,Z1126⟩,⟨(R u4 Z1833 4),(R (R Z5718 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2646 116),Z6592,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u4 Z555 4),Z3730,Z7592,(R u4 Z555 4)⟩,⟨Z1340,Z5028,Z1340,Z1340⟩,⟨Z2001,Z5996,Z2001,Z2001⟩,⟨Z2806,Z6826,Z2806,Z2806⟩⟩,⟨⟨(R Z729 u13 13),Z4050,(R Z729 u13 13),(R Z729 u13 13)⟩,⟨(R u78 Z1529 78),Z5329,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u106 Z2186 106),Z6192,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2981 121),Z6979,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3341,Z7199,(R u68 Z160 68)⟩,⟨(R u4 Z982 4),Z4378,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1658 u128 128),Z5556,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2412,Z6456,Z2412,Z2412⟩⟩,⟨⟨(R u68 Z366 68),Z3577,Z7440,(R u68 Z366 68)⟩,⟨Z1182,(R (R Z4667 u48 48) u112 112),Z1182,Z1182⟩,⟨(R u53 Z1885 53),Z5795,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u116 Z2706 116),Z6656,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u68 Z592 68),Z3775,Z7656,(R u68 Z592 68)⟩,⟨Z1407,Z5083,Z1407,Z1407⟩,⟨Z2024,Z6042,Z2024,Z2024⟩,⟨(R u120 (R u116 Z2897 116) 120),Z6860,(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨(R u77 Z746 77),Z4118,(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u78 Z1546 78),(R (R Z5390 u48 48) u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2217,Z6296,Z2217,Z2217⟩,⟨(R u121 Z3036 121),Z7006,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u117 Z3142 117) 121),Z7071,(R u1 Z18 1)⟩,⟨(R u78 Z798 78),Z4178,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u23 Z1571 23),(R Z5429 u91 91),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2250,Z6334,Z2250,Z2250⟩⟩,⟨⟨(R u65 Z207 65),Z3415,Z7244,(R u65 Z207 65)⟩,⟨(R u117 Z1067 117),(R (R Z4444 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z1749 106),Z5627,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2448 u112 112),Z6512,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨Z440,Z3637,Z7483,Z440⟩,⟨(R u121 Z1270 121),Z4728,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1944,(R (R Z5845 u48 48) u112 112),Z1944,Z1944⟩,⟨(R u117 Z2741 117),Z6750,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 (R u77 Z683 77) 78),Z3835,Z7727,(R u78 (R u77 Z683 77) 78)⟩,⟨Z1469,Z5126,Z1469,Z1469⟩,⟨Z2083,Z6088,Z2083,Z2083⟩,⟨(R u121 Z2932 121),Z6910,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨Z35,Z3211,Z7108,Z35⟩,⟨Z887,Z4296,Z887,Z887⟩,⟨Z1614,(R Z5476 u91 91),Z1614,Z1614⟩,⟨Z2295,Z6380,Z2295,Z2295⟩⟩,⟨⟨Z264,Z3472,Z7269,Z264⟩,⟨Z1110,Z4512,Z1110,Z1110⟩,⟨Z1803,(R (R Z5680 u48 48) u112 112),Z1803,Z1803⟩,⟨(R Z2582 u52 52),Z6553,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z517,Z3690,Z7536,Z517⟩,⟨Z1322,Z4977,Z1322,Z1322⟩,⟨Z1973,Z5962,Z1973,Z1973⟩,⟨(R u53 Z2762 53),Z6787,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z705,Z3879,Z7784,Z705⟩,⟨Z1505,Z5186,Z1505,Z1505⟩,⟨(R u106 Z2171 106),Z6146,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2948 57),Z6947,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u64 (R (R Z3289 u48 48) u56 56) 64),Z7155,(R u68 (R u65 Z117 65) 68)⟩,⟨Z926,(R Z4346 u91 91),Z926,Z926⟩,⟨Z1637,(R (R Z5514 u48 48) u112 112),Z1637,Z1637⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6422,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩⟩,⟨⟨(R u4 Z335 4),Z3539,Z7423,(R u4 Z335 4)⟩,⟨(R u23 Z1134 23),Z4630,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R u68 Z1853 68),Z5730,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2658,Z6608,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z563 4),Z3737,Z7600,(R u4 Z563 4)⟩,⟨Z1349,(R (R Z5037 u48 48) u112 112),Z1349,Z1349⟩,⟨Z2005,Z6004,Z2005,Z2005⟩,⟨(R u53 Z2820 53),Z6833,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u77 Z733 77),(R Z4062 u91 91),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1533,Z5337,Z1533,Z1533⟩,⟨Z2190,Z6200,Z2190,Z2190⟩,⟨(R u57 Z3001 57),Z6987,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3355,Z7206,(R u68 Z164 68)⟩,⟨(R u68 Z1002 68),(R (R Z4394 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u1 Z1674 1),(R (R Z5566 u48 48) u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2416,Z6466,Z2416,Z2416⟩⟩,⟨⟨(R u68 Z373 68),Z3585,Z7447,(R u68 Z373 68)⟩,⟨Z1193,(R (R Z4671 u48 48) u112 112),Z1193,Z1193⟩,⟨(R u117 Z1905 117),(R (R Z5800 u48 48) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u116 Z2716 116),Z6680,(R u116 Z2716 116),(R u116 Z2716 116)⟩⟩,⟨⟨(R u78 (R u77 Z628 77) 78),Z3782,Z7674,(R u78 (R u77 Z628 77) 78)⟩,⟨Z1419,(R (R (R Z5095 u48 48) u91 91) u112 112),Z1419,Z1419⟩,⟨Z2028,Z6050,Z2028,Z2028⟩,⟨(R (R u120 Z2909 120) u128 128),Z6884,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨Z750,(R Z4130 u91 91),Z750,Z750⟩,⟨(R u23 Z1555 23),(R (R Z5400 u48 48) u112 112),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨Z2223,Z6304,Z2223,Z2223⟩,⟨Z3052,Z7019,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3170 64),Z7077,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z4188,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1583,(R Z5438 u91 91),Z1583,Z1583⟩,⟨(R (R Z2265 u42 42) u48 48),Z6350,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩⟩,⟨⟨(R u65 Z214 65),Z3422,Z7250,(R u65 Z214 65)⟩,⟨Z1084,Z4452,Z1084,Z1084⟩,⟨Z1765,(R (R Z5636 u48 48) u112 112),Z1765,Z1765⟩,⟨(R Z2452 u112 112),Z6536,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3644,Z7501,(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1282 u91 91),Z4907,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z1952,(R (R Z5852 u48 48) u112 112),Z1952,Z1952⟩,⟨(R u117 Z2745 117),Z6754,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 (R u77 Z687 77) 78),Z3841,Z7737,(R u78 (R u77 Z687 77) 78)⟩,⟨(R Z1473 u13 13),Z5145,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6112,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2936 121),Z6914,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3256,Z7119,(R u4 (R u1 Z39 1) 4)⟩,⟨Z897,(R Z4314 u91 91),Z897,Z897⟩,⟨Z1618,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1618,Z1618⟩,⟨(R Z2319 u13 13),Z6390,(R Z2319 u13 13),(R Z2319 u13 13)⟩⟩,⟨⟨Z277,Z3489,Z7279,Z277⟩,⟨Z1116,Z4536,Z1116,Z1116⟩,⟨Z1815,(R (R Z5687 u48 48) u112 112),Z1815,Z1815⟩,⟨(R u116 Z2602 116),Z6572,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z541,Z3718,Z7568,Z541⟩,⟨Z1328,Z4990,Z1328,Z1328⟩,⟨Z1977,Z5976,Z1977,Z1977⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6796,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z713,Z3883,Z7797,Z713⟩,⟨Z1513,(R Z5315 u91 91),Z1513,Z1513⟩,⟨(R u106 Z2176 106),Z6174,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2955 57),Z6951,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3321,Z7191,(R u4 Z152 4)⟩,⟨(R Z966 u87 87),(R Z4358 u91 91),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1644,Z5520,Z1644,Z1644⟩,⟨Z2382,Z6430,Z2382,Z2382⟩⟩,⟨⟨(R u4 Z345 4),Z3548,Z7430,(R u4 Z345 4)⟩,⟨(R u23 Z1140 23),(R (R Z4652 u48 48) u112 112),(R u23 Z1140 23),(R u23 Z1140 23)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R (R Z5735 u48 48) u112 112),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2696 116),Z6618,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u68 Z577 68),Z3743,Z7633,(R u68 Z577 68)⟩,⟨Z1364,(R Z5073 u91 91),Z1364,Z1364⟩,⟨Z2011,Z6012,Z2011,Z2011⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6839,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z737,Z4080,Z737,Z737⟩,⟨Z1537,Z5344,Z1537,Z1537⟩,⟨Z2198,Z6210,Z2198,Z2198⟩,⟨(R u57 Z3011 57),Z6995,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3373,Z7217,(R u68 Z168 68)⟩,⟨(R u68 Z1010 68),Z4404,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u65 Z1700 65),(R (R Z5571 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2420,Z6478,Z2420,Z2420⟩⟩,⟨⟨Z384,Z3591,Z7454,Z384⟩,⟨Z1222,Z4682,Z1222,Z1222⟩,⟨(R u117 Z1913 117),(R (R Z5817 u48 48) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2725 53),Z6718,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z3787,Z7691,(R u78 (R u77 Z633 77) 78)⟩,⟨Z1433,Z5102,Z1433,Z1433⟩,⟨(R (R Z2051 u48 48) u56 56),Z6060,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u57 Z2918 57),Z6891,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z764,Z4140,Z764,Z764⟩,⟨Z1559,Z5406,Z1559,Z1559⟩,⟨Z2230,Z6310,Z2230,Z2230⟩,⟨(R u116 Z3086 116),Z7031,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3174 64),Z7086,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z4262,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1601 u87 87) u91 91),(R Z5446 u91 91),(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R u106 Z2270 106),Z6362,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨Z244,Z3428,Z7254,Z244⟩,⟨Z1093,Z4466,Z1093,Z1093⟩,⟨Z1787,Z5642,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6542,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3674,Z7512,(R u106 (R u78 Z479 78) 106)⟩,⟨Z1300,Z4938,Z1300,Z1300⟩,⟨Z1962,Z5862,Z1962,Z1962⟩,⟨(R u117 Z2750 117),Z6758,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z691 78),Z3866,Z7751,(R u78 Z691 78)⟩,⟨Z1484,Z5170,Z1484,Z1484⟩,⟨(R u121 Z2121 121),Z6126,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2940 121),Z6935,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3260 u128 128),Z7128,(R u68 (R u65 Z65 65) 68)⟩,⟨Z911,(R Z4322 u91 91),Z911,Z911⟩,⟨(R u64 Z1622 64),(R (R (R Z5493 u48 48) u91 91) u112 112),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u77 Z2328 77),Z6406,(R u77 Z2328 77),(R u77 Z2328 77)⟩⟩,⟨⟨Z303,Z3498,Z7398,Z303⟩,⟨Z1121,(R (R Z4596 u48 48) u112 112),Z1121,Z1121⟩,⟨(R u4 Z1822 4),(R (R Z5692 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2634 u52 52),Z6580,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z546,Z3725,Z7579,Z546⟩,⟨Z1336,(R (R Z5005 u48 48) u112 112),Z1336,Z1336⟩,⟨Z1986,Z5986,Z1986,Z1986⟩,⟨(R u117 Z2786 117),Z6819,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z723,Z3887,Z7819,Z723⟩,⟨(R Z1523 u14 14),(R Z5325 u91 91),(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨(R u106 Z2182 106),Z6184,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2977 121),Z6961,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3333,Z7195,(R u4 Z156 4)⟩,⟨Z970,(R Z4366 u91 91),Z970,Z970⟩,⟨(R Z1654 u128 128),Z5530,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6450,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩⟩,⟨⟨(R u4 Z352 4),Z3568,Z7436,(R u4 Z352 4)⟩,⟨(R u23 Z1151 23),(R (R Z4662 u48 48) u112 112),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1871,Z5752,Z1871,Z1871⟩,⟨(R u116 Z2701 116),Z6638,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u68 Z586 68),Z3749,Z7645,(R u68 Z586 68)⟩,⟨Z1395,Z5077,Z1395,Z1395⟩,⟨Z2018,Z6030,Z2018,Z2018⟩,⟨(R u117 Z2846 117),Z6853,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u77 Z742 77),Z4100,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1541,(R (R Z5356 u48 48) u112 112),Z1541,Z1541⟩,⟨Z2210,Z6218,Z2210,Z2210⟩,⟨(R u57 Z3015 57),Z7002,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3380,Z7228,(R u68 Z172 68)⟩,⟨(R u116 (R u68 Z1016 68) 116),Z4416,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1724,Z5584,Z1724,Z1724⟩,⟨Z2439,Z6493,Z2439,Z2439⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3596,Z7458,(R u77 (R u65 Z418 65) 77)⟩,⟨(R u120 Z1228 120),Z4692,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1924,(R (R Z5822 u48 48) u112 112),Z1924,Z1924⟩,⟨(R u53 Z2731 53),Z6723,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u77 Z639 77),Z3803,Z7701,(R u77 Z639 77)⟩,⟨Z1439,Z5112,Z1439,Z1439⟩,⟨(R (R Z2056 u48 48) u56 56),Z6065,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z2922 57),Z6898,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z781 u14 14) u48 48),Z4146,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1563,Z5417,Z1563,Z1563⟩,⟨Z2235,Z6318,Z2235,Z2235⟩,⟨(R u116 Z3098 116),Z7042,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41060 ok41060)
