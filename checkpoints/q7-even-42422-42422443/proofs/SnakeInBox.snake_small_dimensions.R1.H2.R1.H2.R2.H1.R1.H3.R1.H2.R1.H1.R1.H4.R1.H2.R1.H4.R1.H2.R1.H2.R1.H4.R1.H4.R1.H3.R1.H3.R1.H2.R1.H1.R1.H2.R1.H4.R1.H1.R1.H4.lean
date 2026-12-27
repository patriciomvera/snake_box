import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s14122 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8191210156016643063868) (lf 90117) (lf 90117)) (lf 97318524510351) (lf 13134568224772871192612) (lf 17046757502)) (node (lf 81604190059559036492267526) (lf 12685107373) (lf 13577312605488510795824) (lf 17046683700)) (node (lf 1794235) (lf 13758980235) (lf 3178773) (lf 1035951066443415636)) (node (lf 88859811120685952352403462) (lf 12765696389844703002698) (lf 3539291) (lf 882808885621522452))) (node (node (node (lf 172037) (lf 1153049061244076102) (lf 172037) (lf 172037)) (lf 11215841098488869093392) (lf 16175145191) (lf 1144034161180262490)) (node (lf 5436088337) (lf 140200551833775) (lf 7986667575) (lf 123157785346106)) (node (lf 52231030431767) (lf 13624729743) (lf 3195173) (lf 846773493613166640)) (node (lf 3825541157) (lf 69825498701915) (lf 3424627) (lf 792721500716531744))) (node (node (lf 598023) (lf 11363464596172608782372) (lf 1663147) (lf 981871588507598878)) (node (lf 84022336846697872777953286) (lf 112163609419908) (lf 14093884496544902398014) (lf 1015892)) (node (lf 105014031999119) (lf 12396716473473078722576) (lf 3391803) (lf 1153009474932572172)) (node (lf 3154485291) (lf 14967070935) (lf 3539327) (lf 6936768495413189017636))) (node (node (lf 1646745) (lf 12416639145) (lf 8523735143) (lf 1008900882853265452)) (node (lf 3825410069) (lf 7047028807) (lf 3383707) (lf 139653010145376)) (node (lf 11476967587) (lf 122610110881943) (lf 3260743) (lf 1153024868229808142)) (node (lf 103915728511147) (lf 6510223393) (lf 102263641767994) (lf 1153024870511509552)))) (node (node (node (node (lf 286731) (lf 1153030368875036732) (lf 286731) (lf 286731)) (lf 105015240155279) (lf 108203214782563297027211302) (lf 1080976069815566412)) (node (lf 11745239183) (lf 69823216705591) (lf 1153054011731837104) (lf 1008926169741606964)) (node (lf 1548449) (lf 14698504387) (lf 3293461) (lf 9371954913417183887446)) (node (lf 127005338427555) (lf 6510305357) (lf 3457381) (lf 140750105313300))) (node (node (lf 1351813) (lf 797232803100295312) (lf 1080992019110232232) (lf 1080987064931844192)) (node (lf 11879456911) (lf 1144019321196232862) (lf 1777849) (lf 981886979388637242)) (node (lf 12819112095) (lf 130856783528134) (lf 3227943) (lf 891816086956720188)) (node (lf 7046897705) (lf 69825498701855) (lf 3187075) (lf 7010609512704666730528))) (node (node (lf 335897) (lf 105015777091751) (lf 7584194605) (lf 102266124582956)) (node (lf 118209782145171) (lf 98531217821732469624815622) (lf 141304358756543) (lf 131955757547606)) (node (lf 1297054836638023696) (lf 5973385299) (lf 3522875) (lf 1153024868095590412)) (node (lf 11611234467) (lf 14967038111) (lf 11543830572) (lf 1153024869706203172))) (node (node (lf 9597722763) (lf 94905178124558541550665770) (lf 17114734831) (lf 119858445107246)) (node (lf 5973155865) (lf 7047094345) (lf 3260681) (lf 16107143280)) (node (lf 88253503491431971867082756) (lf 122060220711062) (lf 3244369) (lf 1153030365788028942)) (node (lf 130304812916909) (lf 123709958062240) (lf 13691314252) (lf 1153030368069730352)))) (node (node (node (node (lf 1335431) (lf 1153040264479834172) (lf 1335431) (lf 1335431)) (lf 131404458745999) (lf 130857454854342) (lf 6711574535)) (node (lf 1187857) (lf 34638307647519) (lf 974899) (lf 12214501430)) (node (lf 18144022421519) (lf 5167947789) (lf 3227927) (lf 9371954915616207143002)) (node (lf 8486285992611741450374) (lf 8389353549) (lf 3342697) (lf 720658409120333846))) (node (node (lf 188423) (lf 1080961228892078224) (lf 909355) (lf 10603888670)) (node (lf 1204243) (lf 13624713411) (lf 140753059381432) (lf 123158993305676)) (node (lf 122606352326807) (lf 130856783495310) (lf 3260721) (lf 1044938474623098940)) (node (lf 15637749927) (lf 69825364418591) (lf 3416479) (lf 1153024869437767712))) (node (node (lf 1187975) (lf 104465954168998) (lf 8389500973) (lf 131952938975276)) (node (lf 7896026202252887867526) (lf 14430036163) (lf 140203706269886) (lf 14630551642)) (node (lf 10625756950164884619280) (lf 5704818709) (lf 3195205) (lf 675618014800035854)) (node (lf 11745452171) (lf 6510338137) (lf 11678048302) (lf 1153022670817132582))) (node (node (lf 13624270987) (lf 11585104751532957909034) (lf 1958119) (lf 9371954891426951331886)) (node (lf 12416458905) (lf 15638012103) (lf 3244301) (lf 1008918473160163404)) (node (lf 94569074278532) (lf 12691792317210438467608) (lf 3178841) (lf 1153049057485979662)) (node (lf 8707709976289488486564) (lf 140752589619360) (lf 15033171975) (lf 1153043562209460272)))) (node (node (node (node (lf 1597587) (lf 140750239694910) (lf 1597587) (lf 1597587)) (lf 8781505959233624260750) (lf 1908841) (lf 1008926172358901850)) (node (lf 2214731789) (lf 105015911309487) (lf 8523800663) (lf 9371954895824997842998)) (node (lf 52229017165839) (lf 112713499443340) (lf 3244321) (lf 846759199962005526)) (node (lf 3288670247) (lf 8389304397) (lf 3408241) (lf 1153024868766679062))) (node (node (lf 1237127) (lf 33538930286629) (lf 1941707) (lf 8043744273325080887326)) (node (lf 10182981044251920580612) (lf 97926681115941660810297348) (lf 1007675) (lf 14630469716)) (node (lf 14966579351) (lf 62128917192777) (lf 3227961) (lf 1152999579327774732)) (node (lf 12416589993) (lf 140202833862871) (lf 3383707) (lf 140748226428960))) (node (node (lf 1253521) (lf 31339772813353) (lf 131957301805228) (lf 1008900880974118956)) (node (lf 2214797335) (lf 1646665) (lf 141304291786976) (lf 139652607492186)) (node (lf 15100813457) (lf 48934106488855) (lf 3342661) (lf 1153011674090078222)) (node (lf 26941055082509) (lf 53332690018337) (lf 6711312391) (lf 1153030367398641702))) (node (node (lf 9887797121270329483268) (lf 33539064504365) (lf 1958063) (lf 688180)) (node (lf 1794207) (lf 6107537483) (lf 3211535) (lf 1008918475039309900)) (node (lf 88858040197222780681601030) (lf 15101272265) (lf 3293529) (lf 1044925280483049492)) (node (lf 26941189316623) (lf 811043) (lf 1015813) (lf 140749837041720))))) (node (node (node (node (node (lf 548869) (lf 1153025970828460092) (lf 548869) (lf 548869)) (lf 105015240155303) (lf 1892455) (lf 112159246417996)) (node (lf 9961376916589078724614) (lf 12685099180) (lf 141303419363505) (lf 981902372551442484)) (node (lf 12550660235) (lf 1663171) (lf 3195157) (lf 123153624596564)) (node (lf 100617059377319) (lf 14967070923) (lf 3342685) (lf 972880879511109652))) (node (node (node (lf 303109) (lf 140751984590928) (lf 303109) (lf 303109)) (lf 11216124826914795094032) (lf 15638257833) (lf 123154228609120)) (node (lf 5436219409) (lf 140200551833759) (lf 2105561) (lf 131953878499386)) (node (lf 52231030431759) (lf 14966939791) (lf 3309861) (lf 846777891659677752)) (node (lf 7046766629) (lf 53332690034719) (lf 3473779) (lf 8191147090228696973344))) (node (node (lf 204817) (lf 1499191) (lf 130857723052202) (lf 9371927861033094037534)) (node (lf 84023517438318590189256710) (lf 1630279) (lf 14093884496544365527102) (lf 17046683732)) (node (lf 122606218043535) (lf 5839167571) (lf 3440955) (lf 1153011673955860492)) (node (lf 3959791659) (lf 17114587355) (lf 100064618266629) (lf 1153018272636338212))) (node (node (lf 1646761) (lf 12416639129) (lf 7449927727) (lf 8264961095818015064110)) (node (lf 5972893717) (lf 5436416069) (lf 3178761) (lf 1015908)) (node (lf 93469629776035) (lf 119311441649815) (lf 3293511) (lf 855761999895183374)) (node (lf 95119232770189) (lf 53332287299617) (lf 981886982408585274) (lf 1153025970023153712)))) (node (node (node (node (lf 548875) (lf 972880879511273532) (lf 548875) (lf 548875)) (lf 131403519221903) (lf 131407277777063) (lf 112159246745676)) (node (lf 11745222795) (lf 34638576082975) (lf 1153054011731804336) (lf 1144034160575987764)) (node (lf 1548429) (lf 1679437) (lf 3326229) (lf 8486511200076538052698)) (node (lf 127005875298467) (lf 8389402715) (lf 3457383) (lf 140750239547412))) (node (node (lf 1613957) (lf 1080961229026328744) (lf 909421) (lf 123154363023456)) (node (lf 10805715085) (lf 1597507) (lf 17248887001) (lf 9371954898024021098554)) (node (lf 14966595743) (lf 122059348295822) (lf 3309863) (lf 103360737443900)) (node (lf 11342766245) (lf 69825364451415) (lf 3219847) (lf 846764696245076000))) (node (node (lf 598041) (lf 105015777091735) (lf 8389501029) (lf 11543412780)) (node (lf 118209782210711) (lf 12027736550504451858438) (lf 140754603065566) (lf 14362312790)) (node (lf 10625756950164884619280) (lf 5973385285) (lf 3350935) (lf 140746884251660)) (node (lf 12550774955) (lf 17114587295) (lf 94567060373548) (lf 1153025969217847332))) (node (node (lf 1155211) (lf 11585104751533025091634) (lf 1974511) (lf 123156980039726)) (node (lf 10805780631) (lf 7047159881) (lf 3293449) (lf 139654083887216)) (node (lf 88255274414891845003001860) (lf 1777753) (lf 3260753) (lf 140747018469390)) (node (lf 103915460010125) (lf 1153045214564909216) (lf 1089620) (lf 999895880608383024)))) (node (node (node (node (lf 1597575) (lf 1153043563014766652) (lf 1597575) (lf 1597575)) (lf 8781505959783715651750) (lf 130857454854310) (lf 9060712532)) (node (lf 1140973581) (lf 69823216672815) (lf 679987) (lf 119858981978166)) (node (lf 34636831121431) (lf 112713566560397) (lf 3277079) (lf 846753702403866636)) (node (lf 8486322021408760414342) (lf 6510256205) (lf 3457387) (lf 1153009475603660822))) (node (node (lf 319495) (lf 3691421747) (lf 614443) (lf 119857371365406)) (node (lf 1543675923) (lf 1613893) (lf 1024123) (lf 131955086458956)) (node (lf 105014166282383) (lf 1071978770662473870) (lf 3309873) (lf 140750105632828)) (node (lf 11879653541) (lf 123710025195735) (lf 3441021) (lf 855771895499833376))) (node (node (lf 1253511) (lf 101167352037526) (lf 16175177933) (lf 11543740460)) (node (lf 7896026205551489900678) (lf 127008023044291) (lf 17249067249) (lf 126458467762266)) (node (lf 1297089471455625232) (lf 1761367) (lf 3227973) (lf 1153003977508569102)) (node (lf 12550758563) (lf 6510338129) (lf 981880385338818606) (lf 8560136018197622521894))) (node (node (lf 1155085) (lf 12819341499) (lf 16040911023) (lf 12214255668)) (node (lf 14563942553) (lf 14564270277) (lf 3260685) (lf 112158508220492)) (node (lf 94569275629700) (lf 12691792317210304249880) (lf 3211609) (lf 720658405899026452)) (node (lf 8707709976289488486540) (lf 827491) (lf 15033491552) (lf 1153049059767681072)))) (node (node (node (node (lf 1597603) (lf 1153040264614051902) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 62129454243941) (lf 119855827943514)) (node (lf 3288473613) (lf 140200551866543) (lf 8523800631) (lf 112162668904506)) (node (lf 52231030448159) (lf 129756131049612) (lf 3277089) (lf 846764697520144416)) (node (lf 3825541159) (lf 1567305452923551820) (lf 3457393) (lf 855766397941694486))) (node (node (lf 1368199) (lf 33538930286613) (lf 1941675) (lf 8265105202209998159902)) (node (lf 10182981059645284720644) (lf 918844288368394372) (lf 1711436586065690684) (lf 15033172052)) (node (lf 12819095695) (lf 62128917192721) (lf 3277113) (lf 738667307118788620)) (node (lf 15637815465) (lf 123710025162911) (lf 3408255) (lf 1153040262600785952))) (node (node (lf 1384593) (lf 11511025036863824265240) (lf 1957999) (lf 94566322176044)) (node (lf 3825410071) (lf 4899528773) (lf 3162371) (lf 126458870415456)) (node (lf 1008894837821472912) (lf 52232641372183) (lf 3162439) (lf 1153012773601722382)) (node (lf 33538393350157) (lf 53332689952801) (lf 918834388602028086) (lf 140748629082150))) (node (node (lf 13758505101) (lf 68723570860085) (lf 1974385) (lf 14630469684)) (node (lf 1532051) (lf 1679563) (lf 3244303) (lf 1008926169741606996)) (node (lf 88859811084653856798556166) (lf 15101272217) (lf 3342681) (lf 846773490995822612)) (node (lf 34637904994319) (lf 57731139018789) (lf 1089660) (lf 8560289150480558047288))))) (node (node (node (node (node (lf 548871) (lf 7969876248729490063420) (lf 548871) (lf 548871)) (lf 97318524477583) (lf 57731273252903) (lf 981896878013235276)) (node (lf 9961448974183116652550) (lf 1564735) (lf 1153054011731837160) (lf 1008923970718318644)) (node (lf 981886983952547978) (lf 1794251) (lf 3227925) (lf 8265123247394833252438)) (node (lf 127005338443943) (lf 14899962058) (lf 3318163) (lf 999902477677985812))) (node (node (node (lf 565253) (lf 140753058463824) (lf 565253) (lf 565253)) (lf 132503030849705) (lf 16175145161) (lf 123154362826848)) (node (lf 9731956877) (lf 140200551768223) (lf 1908953) (lf 12483264570)) (node (lf 10805829783) (lf 14966907023) (lf 3162407) (lf 855787289937690684)) (node (lf 3825606697) (lf 69825498701911) (lf 3252619) (lf 1153018272367902752))) (node (node (lf 335889) (lf 34638441930775) (lf 7584194661) (lf 9371954882630858309662)) (node (lf 84023517546404981246148614) (lf 12027664485213765386246) (lf 115457101795695841518534718) (lf 119861129461846)) (node (lf 8191210140627843072142) (lf 6107603027) (lf 3473723) (lf 792710505600253964)) (node (lf 3959808043) (lf 14967070879) (lf 10604306462) (lf 8560118002699601379364))) (node (node (lf 7379454317793767374980) (lf 101717040758936) (lf 8523735087) (lf 8264979110216524578862)) (node (lf 3825475609) (lf 5973286981) (lf 3211529) (lf 17046683748)) (node (lf 1351717) (lf 122609976533143) (lf 3342663) (lf 1153025967741452302)) (node (lf 103915728511141) (lf 123710025179297) (lf 1080966174210916410) (lf 882802289357127728)))) (node (node (node (node (lf 286739) (lf 140750105477180) (lf 286739) (lf 286739)) (lf 105015105904783) (lf 128108608413863) (lf 1144026464598868044)) (node (lf 11745353871) (lf 69823216705583) (lf 1153054011597586608) (lf 1144037459110920244)) (node (lf 12617777292) (lf 5436448837) (lf 3162391) (lf 8855446081551400173658)) (node (lf 127005875364007) (lf 6107603021) (lf 3178857) (lf 140750776483860))) (node (node (lf 1105927) (lf 1080961229026328720) (lf 892971) (lf 131950456045680)) (node (lf 11879456909) (lf 4765294659) (lf 17248755897) (lf 13690896460)) (node (lf 88521357582479) (lf 130855441318030) (lf 3326247) (lf 972880880249536572)) (node (lf 11879653543) (lf 52232909938719) (lf 3375485) (lf 7969840204539308245024))) (node (node (lf 598057) (lf 101717107859607) (lf 7315693645) (lf 119858310889516)) (node (lf 6715326495144419672198) (lf 12027736550504384708614) (lf 140754603065534) (lf 139652339056726)) (node (lf 1297089471455674392) (lf 5973385237) (lf 3547567) (lf 1153043559793541132)) (node (lf 11745452195) (lf 9371954918371161194654) (lf 1008900883591462956) (lf 140748494864420))) (node (node (lf 1171595) (lf 11585104751533025091626) (lf 16175194287) (lf 131953073193006)) (node (lf 12416393367) (lf 13490512069) (lf 3326217) (lf 17046683772)) (node (lf 774711505958748292) (lf 53332287348821) (lf 3342673) (lf 1153040261392826382)) (node (lf 130303739076749) (lf 140752589668512) (lf 1106004) (lf 140749300170800)))) (node (node (node (node (lf 1597579) (lf 1153049060572987452) (lf 1597579) (lf 1597579)) (lf 8781442908838841073806) (lf 127558852591782) (lf 1008923973335646294)) (node (lf 2214731791) (lf 69823216672799) (lf 13651140118577370775602) (lf 123157516910646)) (node (lf 52229017165847) (lf 130305886822541) (lf 3178785) (lf 846754801915494414)) (node (lf 1384489) (lf 8389402709) (lf 3285391) (lf 7305658333195195957270))) (node (node (lf 581639) (lf 3959857203) (lf 109412288176133264657432618) (lf 123155906297886)) (node (lf 1237139) (lf 55531042086981) (lf 1040507) (lf 13691224140)) (node (lf 10671546511) (lf 62128917192781) (lf 3375413) (lf 140750105829436)) (node (lf 12416524453) (lf 15101321435) (lf 3473789) (lf 1153025968949411872))) (node (node (lf 1384583) (lf 104465886920854) (lf 16175177901) (lf 139649520484396)) (node (lf 7896026205551422750854) (lf 15503909063) (lf 17249067233) (lf 131956025983066)) (node (lf 15100813471) (lf 52232775721031) (lf 3260741) (lf 720654011073822734)) (node (lf 1417261) (lf 6510338081) (lf 1008901983103090734) (lf 1153024869840420902))) (node (node (lf 9887652990688889487364) (lf 104466222637226) (lf 2089199) (lf 12482723892)) (node (lf 14564139161) (lf 15638012101) (lf 3293453) (lf 8265123241897275113548)) (node (lf 1368103) (lf 15101272279) (lf 3227993) (lf 828744798566531092)) (node (lf 8707709976289488437388) (lf 843875) (lf 15436144742) (lf 8560136028093227171896)))) (node (node (node (node (lf 7158066364012550996100) (lf 1153043563148984382) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 62125695688749) (lf 62129454243881) (lf 1035947770123173978)) (node (lf 5435957261) (lf 140200551866527) (lf 7986798679) (lf 12482936890)) (node (lf 34636696838159) (lf 1062962225558880396) (lf 3326241) (lf 846766896543399972)) (node (lf 7046766631) (lf 1826911) (lf 3482023) (lf 1153025968278323222))) (node (node (lf 1630343) (lf 31339638464533) (lf 1958091) (lf 9371909846634584522782)) (node (lf 1237015) (lf 109964384813188) (lf 14093884496544902529118) (lf 15435874388)) (node (lf 14966579343) (lf 12396644407632368042000) (lf 3309881) (lf 6493974566855176880140)) (node (lf 15637881001) (lf 17114603743) (lf 3441023) (lf 1153049058693939232))) (node (node (lf 1646737) (lf 1405154423445192728) (lf 8523751535) (lf 8265123224305089069100)) (node (lf 5972893719) (lf 5436416071) (lf 3416479) (lf 131956428636256)) (node (lf 2617548835) (lf 103367511432038939215151126) (lf 3211591) (lf 1153018271159943182)) (node (lf 33538124849165) (lf 6510288977) (lf 1008906381149601846) (lf 6936804530807277813808))) (node (node (lf 13758734477) (lf 68723570860077) (lf 62129454063665) (lf 15033172020)) (node (lf 1794195) (lf 13758980291) (lf 3260687) (lf 1035947767908483156)) (node (lf 88859811120682653817520134) (lf 1008925627905540248) (lf 3391835) (lf 140749299908628)) (node (lf 34637770711055) (lf 13134568226422340206660) (lf 1015815) (lf 855787288662622268))))) (node (node (node (node (node (lf 155659) (lf 1153029269363392572) (lf 155659) (lf 155659)) (lf 131403519221927) (lf 108203214782563847118798886) (lf 1008918475777507404)) (node (lf 9961448981879765196806) (lf 34638576148527) (lf 1085498367919587504) (lf 1144031961552699444)) (node (lf 1319053) (lf 1663115) (lf 3277077) (lf 9371927891819419615318)) (node (lf 100617059360931) (lf 6510305365) (lf 3424613) (lf 1044938474622779412))) (node (node (lf 1155205) (lf 132503030849681) (lf 16175145129) (lf 1035951068658057312)) (node (lf 10805715087) (lf 1144019321196298398) (lf 1908921) (lf 139650460008506)) (node (lf 10805829775) (lf 16040845455) (lf 3211559) (lf 882808887701962812)) (node (lf 7046832169) (lf 53332690001951) (lf 3449251) (lf 1153022670414479392))) (node (node (lf 598033) (lf 31339772698647) (lf 8389533805) (lf 11543150636)) (node (lf 84023517546408279848181766) (lf 12027736542807803314182) (lf 141304358887647) (lf 123159664394326)) (node (lf 1318945) (lf 6107619411) (lf 3506491) (lf 1153018271025725452)) (node (lf 11745468587) (lf 17114587351) (lf 86870479306782) (lf 8560136017098110894116))) (node (node (lf 1006739467) (lf 1531963) (lf 16175194343) (lf 11677630510)) (node (lf 5972959257) (lf 5973352521) (lf 3227913) (lf 15436054630)) (node (lf 55528894341157) (lf 122060287959190) (lf 3211601) (lf 1153029266276384782)) (node (lf 130304007577765) (lf 140752589668568) (lf 13691297868) (lf 1153029268558086192)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8191327249606954909756) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 105015105872015) (lf 131407143297191) (lf 119855827861588)) (node (lf 6420178585566483398790) (lf 69823216705567) (lf 974931) (lf 8264979114614571089974)) (node (lf 1302559) (lf 5436448781) (lf 3211543) (lf 1008926171620704346)) (node (lf 6715398561535624495238) (lf 8389353557) (lf 3309929) (lf 6789122477532624715798))) (node (node (lf 122887) (lf 1080961229026295952) (lf 909387) (lf 112160789856286)) (node (lf 11879587985) (lf 13356277955) (lf 15638143161) (lf 119860458373196)) (node (lf 105014166282391) (lf 130856783528078) (lf 3457327) (lf 999902478013808700)) (node (lf 12416524455) (lf 69825364451359) (lf 3391869) (lf 8191201133424225517600))) (node (node (lf 79791760605869320014184452) (lf 105015642742935) (lf 7315693613) (lf 123156845821996)) (node (lf 7895918115861830975622) (lf 14430052551) (lf 140754602934462) (lf 123159932829786)) (node (lf 1297089471455674384) (lf 48933972254741) (lf 3178821) (lf 140747017977870)) (node (lf 12550791339) (lf 1843297) (lf 1080958477629521964) (lf 1153018272770555942))) (node (node (lf 11476787339) (lf 11585104750433446281258) (lf 17114718439) (lf 11677958190)) (node (lf 14563877015) (lf 14564270279) (lf 3195149) (lf 981896874993287244)) (node (lf 92370051022980) (lf 103971162662587912732344344) (lf 3424599) (lf 1153043559927758862)) (node (lf 6936768500368374268044) (lf 1153045214564909216) (lf 14630838362) (lf 1153040263674527792)))) (node (node (node (node (lf 1335443) (lf 1153030369009254462) (lf 1335443) (lf 1335443)) (lf 8781505959783715651726) (lf 130857387475110) (lf 1080981567373705302)) (node (lf 5435957263) (lf 69823216607263) (lf 8523800679) (lf 12214829110)) (node (lf 34636831121423) (lf 129756131049668) (lf 3211553) (lf 103360737280020)) (node (lf 2751782949) (lf 8389402701) (lf 3375473) (lf 1153018271696814102))) (node (node (lf 1171591) (lf 3959873587) (lf 1958125) (lf 10604216350)) (node (lf 10182836929063844724740) (lf 97926090784102505085681668) (lf 1007707) (lf 14362001492)) (node (lf 12819095703) (lf 53331750395921) (lf 3211577) (lf 140750239850558)) (node (lf 15637749925) (lf 15101321431) (lf 3359103) (lf 999887084515360800))) (node (node (lf 1646727) (lf 1515577) (lf 15906480301) (lf 981879282807242796)) (node (lf 1677910037) (lf 8486466154191170060422) (lf 17248952545) (lf 14630748250)) (node (lf 15100813465) (lf 52232775720983) (lf 3293509) (lf 1153009475066789902)) (node (lf 33538393350181) (lf 53332690018385) (lf 5637570567) (lf 1153025969352065062))) (node (node (lf 9887797105876965343236) (lf 1548349) (lf 17114718383) (lf 13690830900)) (node (lf 1532063) (lf 15638143177) (lf 3162383) (lf 981896877275037772)) (node (lf 56628540203047) (lf 14564384969) (lf 3277145) (lf 828750296124751892)) (node (lf 1433647) (lf 811075) (lf 16107233392) (lf 1153024871048380472)))) (node (node (node (node (lf 106501) (lf 140750776565830) (lf 106501) (lf 106501)) (lf 62125695672361) (lf 13282128667113555558440) (lf 119855828140122)) (node (lf 3288604689) (lf 105015642808479) (lf 7986798647) (lf 119859250413626)) (node (lf 52228882882575) (lf 129756131000460) (lf 3178789) (lf 846767996055027750)) (node (lf 3288670245) (lf 53332690034775) (lf 3359091) (lf 1153030366324899862))) (node (node (lf 204807) (lf 33538661720085) (lf 1958059) (lf 8265123216608507674654)) (node (lf 47832447049751) (lf 112163408068740) (lf 14093884496544902529086) (lf 16107044948)) (node (lf 14966841503) (lf 12396716465226405969936) (lf 3359035) (lf 720652911562194956)) (node (lf 1400875) (lf 15101321375) (lf 3473791) (lf 6789194542823244169252))) (node (node (lf 1384601) (lf 1405154423310975000) (lf 7584210991) (lf 981879285088993324)) (node (lf 2214797333) (lf 5973286983) (lf 3514795) (lf 15033401440)) (node (lf 11208532131) (lf 122610110881991) (lf 3227975) (lf 1153022669206519822)) (node (lf 97318390292645) (lf 6510288929) (lf 1080963975187660854) (lf 1153022671488221232))) (node (node (lf 7527046280383705464964) (lf 68723570810925) (lf 13577312605488510992432) (lf 1015860)) (node (lf 1794187) (lf 14698520779) (lf 3326223) (lf 119855089664084)) (node (lf 88859811120685952419553286) (lf 1794139) (lf 3490139) (lf 1044936275599491092)) (node (lf 91277957943850287122169894) (lf 13134568226422340206628) (lf 1106044) (lf 7969849227131725791292))))))
set_option maxRecDepth 524288 in
private def p14122 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6c40c746f980da023a312c0b501da03322dcc1b904c916c60ce84e68a57073c13a426b846a09aa226c4e30a56088a15ac44d056916ae062850d092116a617d83288b4f11d41de84ca8b4b1d5c089875287fb02d406642b5856a0ff22d1c47509950cae21e832a8b3f0abc16b4071806a01c22c0c01f0e05152625c854880df00dc03744e189c21602131c4b504c5167625c882e8b3700c437c4595837218922c8c4b910f1163e22f88548b0f0a1c4294585896a217a1fec3f307f902de01080b682d7008c0b54169804605a215bc025056d0ae601282b880eb007c03a4077803e01da03cc01f00f1031601880c4818700c406140c78062031a060c031018102060178080810b00bc0424083805e020a043c02f010d05ee019817a82fb00cc0be4179806605e20c0c033030102ee01080ba82ff00cc0bf40b9804202e2163c035058d0b2601a82c8858b00d416242cd806a0b32165c0350595130625a84c089cb16e427245558b2a1552279c59509e514c62ca853089fb165427e456b8b2a15aa2b0c5950ac1154e2d285528a53169429445118b4a1442282c5a50a09157e2d2855e886b167421a45838b3a166a2bec5a70b0d152e2a585828ab3152c2ac457b8a9616422b6c54b0af515962a5856c8aa3152c2b245338b0a163a295c5850a6514962c2852a8a47161429144ed8b561542007c5a9001d13ae2d48524892b168c24a44e58b3e1252027c4ed009d138e275804e89271394027449189c6013a136c3af051e09ac24984b504da10cc2488431098a16ec2d8857d070109a625c826884e312e4138426b897209aa137c4b904dd131625a84c4870312dc1c043ff87e60ffa200c3f3080120b601c888c8913114c2444191835a06421b6c03906d90bc60d882f0831f00ec0c741938076064a16bc03d05ad033e01c80ce81a300e406840d580720352069c03901a5023e01b808e80ff009c03f40cd807203320b6c02902d905ce014817282df00a40b74171805205c215dc02b05750afe01582be857b00ac15e42c180560b02415c4b310591d0e014889e89b700ac41541db83b6075c3a14263852e0ec4131400f89b6003a038c2dd112501be047806f00e2110a453c6e90a5f19bc10e865288c70634297426388c6125c262426184c6098233ac3790ce9229607a8264914711ac450c2fb065d09861308064913f0154008816e89c300e401d8254893f12cc270417787ea118c24f8176913b0714203c28d113905de0bb8406913b119425fc4b3097d226e22584bb896612ea44cc7c90f1208f43fb4897873217aa417c1c5105d14be210889683c30784221448988d6122225fc4bb0a5e12fa29fc3ab09791386270853e8e07013c381807888d311a4266489788ce104a2c4c59d0b1113de01785a909ee020a44ac56b0b2a146a273c5a509ce013a28ec56d0296152c28e4893868221ee43d804e908f13dc2d48515108d22462b8850d8b52143233ac37b00c9189607886248c9319d4324827b0c8d19d613e827f0ce913a6274804e911f052c440c8810a211c3e2b985038b56140a381c4ef09c915d62ba85a50dff14640a946f187161bc237dc3910716181a37ac6fb07321bd2378c391071e1bc237cc0b301851bde367838f0d751bce37b86f30df20e3438146f3870e0e2437946f78e1e1bdc1c986fe911b03bc066488b8dda0a3433745a18b4e168424a48898a2a221e2d484f6910b052c441c5751103169428c44ef8b5613ba43fc0f30c4b02bc03246238c46189403244e989d202e42ca850690f721ec273487d8aea21ee2d2856890f3070c13e826c8a9309b42a483808b03095412880b501da033a2a6c47509a10a6e23b829a8a9315242a6858090ef02bc0ad456f8b4e15ba43ac54d0a91162e2ce858a8b6f0b5420844bf8b6e14fc25a84bf092209a2439c83b0b5921c623f821b042521be24b8461097921b617d831690d70bd40324207840e013a434c5190a73169429c453d8b0a14f21aec34706b9219e22984848b27117425e44358b2610d22d7c4690995137626e85ae89c313842d684ba90cb0234197486388ae01f40f944c3896a130a430c2d5104d217e24d84c086db02d406a429d86da0d72116c29d09a108a60dd8228845708b402d822a860f032c12a4303860e0c0c00e485d896a125c23084be88130fd4204484d88e20b5420b457f85f6213214dc29b09990a8615084cc89bf137c2bf43018b6215f217ec30105fa007241cc8390af9165e4148596909b115c426485b88ba216625a84be90af14bc2db4855838208740ff4853838a08dc13844bd896a12f2297c5b90b59102e2ce852e840f165427441918076102c103819090a300a40d5815f02dd213e28185ab0a2d211e04c814885e3103417888468a8309f42a0484d8396110a000c00b00020d4415b48478076211a0d7c03b035e0192425c1c708ae212617f8442908f064c00d82d6908b00f417880648f7b1ef423e87b88a4316ac290484381e2056a2adc5a90ab5210625a849b052a131241fc3b5106120f602c837c907716e429f483989ba16ea41bc3c110630c141c2482d88a209fc25d4541896a20c427085ad105a150426e85bb098610ac25d48358b7620ce2d88540906312d429f85b704d61244260482f846a09a2416c26d085a12ea415c2af05da0af2414c5b90b6d209e239818d082d) (q (ReplayFast.packedGroup 6 0xc4c18a844292570bec432492988be11fa295c2990a55249e02785650679103e174840e85a700f4169801c924b06cc46348f3861e23ca463c0a90461219623c88648cb716242c183ff03ae11fa1c2c4730426196c209430986120e1218ec2ff00fa115c18e48ab88d60ed4197487188e6231c0c6841910e120ee2d68431107515260e384550885123e1d784c3098210c4217848f0a91161625d88570b0921664158857115520be417885892471964439859c82ef106c0bb486b888e21aa48ac117122920f6073883c91ef036447b48f3813a23ca001c0350005238606f88e091470bac45148d588ba235248dc2df1235239e04b88e69243037c05c40f1837a03c245ec2f51179175e1da83ec82df06dc0b741b185ea0aea0c9c1b10325021604980848b37035c2cd45878972161a151c0a50bad063e0d5818e800b00bc00240418546010248fc479011a0862435c82f11a91c3e071870e907720ec134442b885610b4435491d826a11e437c491b86aa0b1248cc439065d245e23c832c914706a407484e68b5f02a437c443f887e075432f443f89de06dc02382d900f20c2c0b7801b057507c621b843f03e113de298851a89a713dc0a5420b89a616ba037c45305f6228c10580a900dd245604a88dc922717042614319917a0c62308c0b30c2123ce47988f0922303b412580cc921f0cac2cf890905f611c419742b1857624241588328881f103c20f490d861e01de033809300ed078e0f184428de70ab44824025804a0b8c103443b85de019212fc551009d07d611e825e83df07bc21d81f4881b03cc3794193881a064a485c2ad058923e647c80b692130abc17682ba920f0bcc1be454d878e1532479c5690ace157c27788f3120b0b74162490381e6029c0ad461181ae22fc30848bb812622ea480c125115d23fe095815a91fb019c049808290d30524434825c91f702e447cc5030a2e0522234c4d308d123de05988e0856f0c3415b48f5826a1bd2422c1b7108913de27b851491e7002c03b48c9806a2322478c2dd067923a609c88e891df0c4403b48ed85620aea214c115085123ae238841291d30d8437a48e78232020a46dc1ab11b513a601084e891cb008407182e709d1238e09d86f88deb03bc45746f3804e02ac03245d788f2175a378c3c70b451bbe37886f30dea0e541cb86ee8de31bc4379420b8402082c2214883827222ba41ec3df069a052c441836e8e1f02e4387836e905b02d4416405d80ba20f2001c561040e000c16248e18296213c05c48c38476038405b476781ae184605980c08bb302942ebc069011d124e273849309e2140c46144b18a26030a214c0d90185103e29984e287f7139c46e40ff80c2017c21440fd81fe03f400e404188ea0f2c2684005806200143a9403f847a1d3a00bc0ef06c60342002c0330eb60014126875f006a1da43a780170eda136c252876710a217643b840178e9e00cc3ad8005049a1d7c01f834f002e1d9a01fc0330eb6175c11e88510eb1005e01a84db0ed1001601a8769000a136c3b340058e9e00d43b4801706c61db41b2876f06a600cc3ad834f0bae00fc00288510eb20fec11e8771094e1d7a01fc3d70ed50016002803f00820dbc15c85550aed005e019875b006a1da4178877111c21db4258806100c6034400b840f032512c6470876d006a1da4019875b05e21dc430884b101a1184601a87690032005c16b840f8e9e00d43b480330eb6103c26d82750ece1d641a783fb0c21238601a876900661d6c178877109b612a43a787670ebe21442ecc759047a0fec2ec48df860a0cba46ec51902a112c607684b091b7057c0b64415835a06ec20a427582de21440db841283a7074c13a48d9814e1be246bc3470701235624d8858891b20bc25e448b891a10dc24548d381d6033a116c475079608b2272c2330942139229fc4990a7d1bfe27386fe87670ecc43c465f836e05ca32ec2f50581196e20c821b08fd063e0af818e8cb309ec25d45978b2e12f232bc6590cba195c1c5865a8cbb0e1c1ca865e8cb3196432e838f0cc105e60fe817889ff154427f48d181de0d8c067431f863e10e418c451d8142147419e48cb85b60ab405c88cb056d147e00f809d092103c607880a710a90cc60268049008a15d41b7432b86560cc2237c46f09a113d627a851e919f03040068178919b10dc21e831a9153115c45448cb8ab2142a464c2e109cd231e239818d082523160d080230062036c103450985f60c6a27ac4eb02f505a60258047009a05a4291850909ea230e05b800700e923061a9837c916322c405c48bf8a1e140c05c48bd855e0af245dc067117513e627784f8916702dc45980c2810b019c04248bb810613e4277807690d7216441a826890ab00ac435470b8c9219fc13cc65304f21a92380c2fb10a91bf6373870b0e020e2c37e470b872a0e3c38548b990160f6c3d648b788a212ea2cfc2ed0b3d062e238818b082d22d605b88b38a06143a458c4f30a0d09560c68254915f02d406741cb83960a0413a45b788e216da456c16707fd161614a8584886710cc13848ab852e22aa2cec27b0b3922ae23284c2854311dc15048a9838e110a44fc2fb10bf11c442f48938832104a14ec3430539223607780d290f70bfc42a433f90f60cfa43cc2ff0709217e16a832890ab115c429c07d063520be42b84ba8e07) (ReplayFast.packedGroup 6 0x12c612389368877141c05b4027804e10ea0c5c027031505160138144829b009c0a640fd804e03f2130c02704c111fe013867488b7009c43f4439804e165217ec02705f906be01381ae803b009c00e4065804e0192188c31109f110de35c83910d5907663a481d90f91079e0f388aa823b169408e81170f25030606d80c084d300d4134426385ce098a138c49904e104ce0538132816f035c05b442d85b6242a0a0c0a90281073e14c81ce86030f0c1804081812602021ffc12711b10f3601382f7037621fa18bc8e707b6222418a40b7816602da134c0a112a5002e08f80d701660d6c00584b084c70f5c2fd41f189ba20cc11a8659085a09a2009c037007a0cac3008439079a0c14196845b08d6171400986290c2e18b424c83970c1221ec08085cf10be1792009c601087200f401b832b079a1714182832d08e2116c48b805300a2015402b80130c2a175431382630b7e16ec2c4858309ba18ac22384bb04ee188c20d83ff08fe196c0b2821b03e21732009c03d006e0cac21c83cd060a10dc2e583170026015c15e45cb806e00f4300832b08720f34182832d08b617142fa85cb0c160e4c30945cb872a0e5c2f4849710f6172c42f85e08beb00f401b832b08720f34182832d08e217d221cc5f3106e10e41c583870c2510e630783950c3d10de21b843906591e1e08b811d0f211dfe1a880b301ae232a2f0c1010bc115862d4832b05462332221c3270646110a041c88506e1002e27e85610106002c162425b81c208f412d452b803e027427143158232052a15dc01f0126124203bc01f09ce1244278855b00ee0b1418582ab0575041609b8314819b042407580b5024a033448088d900da14ac41b81048bf7038c1ab811f06e222442cd4087812e021a2f3c2450ecd0a2e223828a8b570a1c49145a789aa169a0eec7e10e8e07743e1446788ce1fd411f877e89f30c3c3f2446784721e1a208c4670821138613e84be887b08cc21e447f88ba11fa013c4e1004e179a270c8970bf5110601885aa839f073c430818d123e138221ec3f30b4100ae033809309f20202013c02700560c7a169c28f046a09ec1694219807600dc220843d043108be102822e889b11f4174844c90bf114442f4787847a1e1a023c8370ddd011602380450a66107a0a0c1410412023a4aac09f02a5254e16e820692a30b84103494f837a21524a6c2e7067a21f41b744f781ae13da03ac4f300e924460978910920303ac48044f989f201d2021c50d008519061c683990c8107d628c853901c206840fa4079861e01e24a5c0a9026a1be2247c0a1029504c6054820911c5034e09880d28443039404f848f044104ce0998842929302bc097815a92330e7c36c48f981be0522467c669043a19323a5c7ed0f9a07643a548b5886e2462411c3e107be208a180c3050601226e2358845807a00dc242c2fb065910862358439090910462108410805300a4422488382021a8a2f5c5eb0bda0192269c06709a5131618788ba887700f421d443185f60abc1964407826e20b21b4c0ed11050cce13e81c3080d0c0623a833284e30eac1a38369060209c42dd843109890cbe17d832e856b0ad42df457d89320ec4262449f892e1312137c49f04dd1006200857d0b66226a459c28911a922ae22384ba90771e640888760885710ac169883b097521ce4398432900b1e0c1a88804912b09f432a486d85fe0c5a229c45310d9217e147827d105d215e14a8692898712743344303912a0d0215ac58905690b46168832885ab0c144554229906214242448701015a08a20f3c8570985062e0f382d510be062c0648302915b01840ad486b8166035c45a486781be23e22c9c45d0762126425e421385de0b5a0c3c187039a084a183c06d0209085e1d281838932164a0a2c0cb0792023414f8145042e0c1c0c1836701e60194177832a860f0a7c1834217811a11e405782168a53144429488ce8103019c0404835815a08c2418c46b10cd10d617c843484db0a3c136415d832e0572204c4970811113e22788ac81e300dc07844cb81be13a21dcc3b909951e9e1e188308b830e5435a4547876e0fa227bc0b3116510ce0e28268860320cc180843289eb1fe41f087a689bf11ac196448f89ee0522219c433070110be0af816e882f0efc1f6426d84da20d4247436990ea17042a384df068e0eac262842f07010856220821482bb057427a816a83cf0b541b441df83be079c22142d3885620ba037c46b00dd010e28a8042829f1174435414d85a6105a021c14d0086053a0c4c1cd03110d262de83490b4111b6182846c90cb20e429f421790ca110410b48b79102031a204c461081118ee1d5863a8cbb09f445b428b8516248a243c65d090d1c161d88704928f1d8408c87b08a932044403834f0f1111b6236854880df01bc244494590261d8408f87988a13114c28449378166035c49b494381e6056a4a0c2f3058111be1e5846e854b11dc15284d0927f114c17f831a927b14142b4492b853e21c224ec3bf12550e162598343093906260c48384865f11e4197493b807600f420b49399112052a49bc8b50181213e427814a893b0fd424e4935853e0952499c479060a110a24ec49d0b41224e205858303fe11fc0ba8892926301f4466492f85e60aea496c329063e0bb418c401980320412424c45310910c5605a89108627))) (q (ReplayFast.packedGroup 6 0x284173830302a509e607d810105fd08be13c822e85ff0bfc137c26f07be0f8440542ff85fe1c2a154c46d05510ca61e280fa864f069c103431b90461eec1ee87b885ff03ec33b82ff08aa214a140c67b04fe193213cc3d1117109be3d683dd0f5508be3d783df101d089e36f86a104f619f20e1c451038609ba112c8751225081601b8662803320dc25180190dde129441841d788d612120dcc225044e01920b1c38f071a1ad208ec28f0d4903ee34d86330dbe0e3c367408b871e1b5200cc8370031011e37486bf072a1b7200cc0190dd21afc00c838f072a1c3200cc04707820d7c1b082810a9a11ec26c801904f210541a9811d01520c9c191822f065208040458205021603ec18d86ee81f7042c321803708f62494463863b0ce206540dc8609080a17d4313804f040e110c0b182830aa2144c22c80fb0616007449382ab09ea24140eb878d018a1e7a194c47b03c208aa08ec04707820d84140854d08f6136400c8279082a0474342404782160ca40234281803209e423d832f06be0f1c1e0828104121a64377432f84f2128c00c847b0de20a0423c820911be0cbc377428184560a04154441581e621da202c81f0fb61014412422f909a105411744d387b6052a25bc3db0c690c5604a8314862f028418b41e788ba079a0b8c0df02e101e604e807888e30364238444d889212da15dc02f0575096e0d0825a818b035c06242d181d6252203bc09300ed09ce22f8892843f028c22641718132134a00cc4a9003100ae01587e28033042c41b86ef106e23341bb82790032240c17d83190659006618f830b06ee09e423d860105f60ca415e831906360b441b0801b09b217d400c827302e2129433886870c12195c3a583e10a3a0cf40f68565043e17c40274405880a1bf21e4c2f3056109e608580f90dde09e409e832884f303e4084810b09460f2408782790b9e168c1ea86ab8dee1b7a341c7e30f2e09143ef46498efe1f9a31ec47b09b10ca646683288b9f1d5c45d8740891f0f8424745a38ede22ec3a642118422083418945978b2e028404f87ea8b2f1e8c05187b68903165c24044cd812e028c3ae43c3813602743f641d783ae1f620b9c1730946168a14dc83b0f6107b63cb81130fc505ce1de817283af091c3cf4173894a0f0c24f8677099a1924251847b095201f40b9883502161a1c34185cf0536075c0f6863c8d071a1c3be85e50d0619f2266c649094619dc17d84cd021a09cc18d82828c930174324469b8d761b041c586b88d330bec48b45cf88f6173a22bc6990fe507ce22b81f28d331f3c20287e8899b2334266468f83361f4a30cc6070c160e2430f46078c0e18ac1c886188d1b0f841fd423984721b0435a838d0dad1a2e3be83510fcd1a2645d875c8d0f1ef43d246858c6218d4319c395070e1b5a23ec38f0c650ca618f82fb05e60af4157832888cf008437f407f826e1bd2035c06b00fd07b614181ed08fa119a2f0c03107f507b60f685e08d07178411f823b0f7d19de33b85c18d62170435646778cee1b7c1cc86ba8cef0e4c1cb86c08c9303cc47f41e981de172a0f0c1e903c1188e42882508beb17d4311431b88ae0c6a31dc1bb118d17863e087dd047a1dea233c4670c761de213cc279072e0e2436b42798bc21b7a0f6c64904f1078e0f681e28c8b039443446018c02191233ac11302221d8a311c6230ee6036c3bb4601813e1802322c6450c0119c60108023003e1cea00cc015003119963a887870f35190e01886428cc700f4195465b81b222dc0a445f581be17d2322c0a301361cfa2e7c8cf114e0e2c2e740858576221c0424643806a00cc3ca463f807606b4032463d87c219f231dc7c504761f1a31cc7a50eba04443cb4629908e23f208ec11d0eca1ed4088879c8c4f02740508740805707f4015462381c2037c06b878e8c2f0b8c15c43a3806e0e8a30ac56b061e0cf2304c609104a0b8440f460985d20b7441046018c02026405087448c031cf404e87a08bf71d543c387b28beb039406c877482af055c0ac80648bcb0f843f645e187221b3a2e4c5d1043a1722062c0b3018902ee06f884f0175175601a89508b9f193c10e866a8b9b0e2c33445cb816a03422cac20f031d161e1b280d4873f16541cf456981e6241a2b3c7d103321f7a0eec0ef004d002e16e800a83b706840d287c283b307740ed81d883af1fb43e687f903ae2032168c475078e0b422a9c6a50b0e1a5a270c1c309c10cce2288332892712641d284c080030c34171809d067a15a42b3855309de000447742b7855a0ada17ec1a90042038446441df8042124a0c8c15f032200ec17a88db03be0bf44764429816610a22d2c0f306f90e8e054806485270a4c1d186450e120eb438845958b2a0e841d286828b2b1a241d58684873f1a34345839f0d0d0e8e1d187050c7d0e8e1d7863a85270a4c1d483a707461c1a149c2930c860e7c31e4293874a0e8431c428785261aac34c82870ce10a4e2ca866505261a3a2cac28d0512198a24fc06300be0df21ddc3bb07d510de0d286fe8837106c2274239886e0e3c1cc86ae83af075c11c864682a302cc46140c1848a054444080c083e309ec0f8444d834e1132238c113048a031a040c09312720202230c461093d062e238893b031512de10e8928886b12dc21a4265836a099210ac215122d13e634d827b0ced) (q (ReplayFast.packedGroup 6 0xd4c02e402b824e1d740c387970efa098c3f640198032061c03140198032001e00387a48033010c015810f003a03e402d874702161df43f0823b00321e5c09b813906c6133c1cf87f080b7010c015805f06c61e5c03180db00b5018e3cb802b04ae043c09481090d061df42bf87e080b7010c02f836306a6043c3d2809900b604ec314875c80bf007424f4019803a1df424f8353003207b427b405b80561e5c12b810f0d06196a021c043003a03e437740438fd2010c0c387a500560394185805b0bca061c3d2810f0296146c2b588f10fd9016e0c381f50f49010e3f4805b0f4a1e5c0158257032a043c02187f1027a04fc3ae8683012a1912021c7a5000e00ac06d810f07aa0d6c02f875d02761f8c021847080bf017c031801d0b4601643be405b80561e5c06d87e904ae043c093875d025204ac34187f106b6031c28984fd11fa03fa015c7df00561e943f680a1037a08fc0da87c30046016c031805f035e1f3c0198195021e173c346423f8fe60ba43f6402b80b6018c02f81af0f9e06d40878127020e04a4084875d0e8e0764015420d830e1e5c059877c83db08ec3f041db81d60ff20c3c901106e03ec00ec01d0f2e061c3f781db11d20fb20edc1870fde0f9400e879703b60d8c066832a83b700744808796830f0dac1f8836b07ce00743cb83b71201051e00a814a803b00743be87ed030e1d740ed80d70166051a0c3c1db0fda0f3c083874707861df406b80b3030e1fa416e81e3861e0cf449e80b8830f041c19081870fce0bb418c890883b7061c3f3877d069a1fbc1f282f303b6049c08383ff08f20ac417d83190ac1076e0c387e70efa0d343f783e503b60d4c48741db8efa0d343f783e50fe21d7408f87ed0b36143c277890d01fd061e3be87ed079e041c0008746828f03fc08cc8b1121903fe0838746803b00741f840cf8052076200ec7a501b200543f683ed091e145428b850d09de140c00e875d121a1d1c085877d0fc202cc05b8767118608fc12187df0f8603d4132401d803a04f400a80d9091e146c2b580a1079e0ed419e877d0c8223da003c7ef07be039c00a877d069a033c3ae809511ee23843cb80070fda04e418b87f0819f04f409a87f100d71e5c1ab84e080b3145428688c10b3500560a380150c721e5c08a87f10fda00740fa85cf0bca01640a987470c2a146a02cc0150f2e04543f881470c7207b408780a5054617641918325041e08343be87e90f9e01640cb87c303c601ac18583130c91016600a8797028e18e43be80b3022a1fc402c87ed003a07d401885cf0996249c1a6868b061625043f7405980421df200ec2dd064a1fa200ac119002a1df43f787f107b2051c1f5834d0d75005608c87ef07be04643f7801506ca1fa43be802103ea0b7c01a85cf0dfe046400a83530efa1fbc1a68330802b1fb408780b5019e03b406a81190fde173c1f182e7003a005402c80050eba045c3f1824f078e0a6202cc7ef05ce0f8c05080ed0fbe1df401080590b9e023c19287e9006a03fc14c885103b503fe3f48035104e07dc3f782e704861f3c1e384e300e2149423d817f01fe115a00ec10f016a033c02c80d500720c1c3f181170eba01b448e86f9030e0072183c1190fde0b9c1f1810f016a033c07680d50b9e093c3e783c700660a6605084670ef90466474811883eb02843f641198be21f8c2fa80ef021e1fc408c875d016a0ff445788d1049e0a643a3809903e90a662ec883705320c1a0fac77d078e1fc43ef874700421fa401a85cf07aa054c37f851703ea0b8416d87c30fe610fc3f345f58be204143f145f1823623a43f845cf81be1df22d1c3d5062915fe11d89368acf24c42bf4565833606743fd421d83820874139441789ae105a230c4d707cd0ad630d861d0c1e0ad423044258c26187c1c6860a882f055420b407b80f61594212842709ae159c1f8407b8a121594213889b00f611fa2b3c89b02ad159626b88308a9b0d341b745418eb6091c3a944f581660d4405c446f82aa151a16bc46f0a9a0b5a270c0dd0166166c1a688be89072254353428985121a7a236c28d0cd10ab614b8668817f02fc34b4295855a0b220e9c29511a9040e0e9810288b30e643594451852a1a5a17fc3ab05fd0896232822481830364060418588e6061203bc02f00ed020e07380828183044c0604221834a0882225c45109c1110e30386190df60e5c302401986ea0062211c3b50471085623c8214878f0f1c2b341e189060782210c81107ba2032081c103003910560d4868e81d303a4070878288270b9c19e887d05ce0dc2202c0f506f90896146822508650cfe16e833e8803233c36a42ff868e0bfa0c2c1850846104a144c2890d2509c611a8270810b00bc04243d18842137a1e3c19b034a1f3a1e2c1a5034e1fd2181c3030d810e0608c81708697203c1a68784865f112c2004329900a0d2c1a68780863703640a442ff88ba21941c042d3874a246213cc0fb020203ec07c82ff04f21b1c35086e10dbe1b7431a849908ba0b4c33e43038c9609f434e42ff84f2136418d427981f6040413c42a98b76137432e427984f203ec11382ff01f21b8436386a10c6a0a3c1d883030552200217fc0fb04f20e7417f8303078a18d2181c6e10d420a3c36f864f0a821a8217fc0fb04f2089c37086a108f60ca431a82a9051e1ea43ff87fd01ce) (ReplayFast.packedGroup 6 0x12439680e30e2d0126024804b8e32035c38b4049824a02d4121804b00920fe41fb83f511a623441a987290592158c292817d0e3e093439180e10e2d01d61fd80e701b20d72001c0a10005002601881a1047a077c05b81690a0e002403a40c1851e112a05ec6ed01570e3c3614099873a062c1494083819624d2008c011020501f600881b880e700440ab40718022253a032c0110819015600883cc80a700440a24051802203f2023c01110a900fe0088260807b004423f403b8022116a01cc011087100de0088064805b117424040138faa091c3fb40118026004401b85f70bfe00b410283b50e0201f201bc013002217dc2f985ff005a0e2c2f7887b072e17a2016c051007a00ec01b80550462001c10a85c8802300fc2ff8011005a11a401e803709be0c1410c803901ee01cc02985c4807300dc01e84df04320c141c88046805b226c2f44011807e004c40c85ff08f61d0c3e5803b0fae065c011803d102e00dc00880390f3a00b43c5809701ae01c41cb833e80a70a5c2e8403f807a00dc01f839d065500fe01f85ff006e00f426f83051136014c306807387221882029c89b006e00f426f8305040a0ef4221403f913600f42088285002600dc1e884df08320c14212803f0c0a0e3c301403f87220ad2009c073007e014c00985f3071603e42f7407d8bde0e442f44053807a00dc1808205098e01cc4228442808f18842f1828d0ba500fe03e8073040a18b431580830992131c04c803f008e171a01fc05300a200dc01c810f02b600fa04cc03d006e0cd4242860a810701cc26c407d80e600f401b862b1136182c1c4861f060a137a039c2050bfe0ed42f7838f0bd901ae25285b6808301041e5820a808f00ac37440418b4e011c015c02b0dc6169c01583cb08ea134414282a500d608b402080f9088a0fcc33781c50d2e08dc36f84b90dae01cc36584a1068e168424a83890b161ad40bb86e7043a09cc329821b00fa150c13b843280fb01f443181ef039209d2039c6d70cde071434b80730a8a154a039c44507e6117c2c5843502ee1ad444f86e6805701ac020802b046a08dc339402b80d60f2c152847509a20a1407c8073088e08b42e6892300ae00aa039c44707960a942d380410d2a19ac2d5867c80d701ac11686a507160e5407c86a880d708b42d386a080b7016c41f822680b7016c38587010d6a0e4c360406388ca15f202dc70b00b621ec27c405f872a1a7202dc05704f60e6434e40578e161c0433c867f073213e201fc5fb0cea1992015c8730975009e438818d08e606240e8814d0192095200ec2f905fd0046008875f00a6014402a80570e9e12a42f5834d0ed900664538006802300ec01c87530a82007400880190e9d00460088055007e1d640b6802703d61d8411d874e804f0154008803f0eb205b400e803b007215043ad819b0ea6036c01e87690e72007c3a780c50476144c3b081e5000e026c2ea816f0ee1007600e80390ea600ec2a0875b0336036c013853b04b9009e01e87690ed60b7401d80390a82170c3a9835b0ede0d643b6875b0336036c0028269040e1d5c1f285dd06760cdc2ef81d70bb5007601c803b04ae094a00cc86b0189005601985b0800f00543d281870f2e006401387f1023e1d74053877d003a001c015834d12861fba015c0150f4a061c3cb8019004e1fc408f875d0efa02cc00e81210fc604cc3ef83ff041e1f3c12380db078e07dc083874701721404285850d09d6152c062817f06a60d6c1d383ad08061fa41cd859f0621009e01580270fd200543d281870f2e001c00e877d0fda0b7402d875d12061fbc1ac834d07ba1c3a02dc0150f4a061c3cb877d020e1d1c3f681090fc2035c0158119121a0d3427887ef0a0a230c25487de8057005410687a4804f00543d2820d002a1e9407f83250eba1df4013834d0fde0d7c02d4027802a1e940c3879701ae017a00cc0150f4a061c3cb80190fde0374106877d004e1fc401583590fd20d3408383250e8e1d7402fc1190fd900ae3be80150f4a00643f7818709c21e5a013c77d00321fbc00a87a5030e01aa00cc027002a1e94003801d0056006202dc0150f4a00742b4868a80571fb400a87a5004e001c00e8843061e00543d280a70d11009e3ef80270fc200543d281870f2e001c00e877d0476054449b84b10a0e090c34187cf09e61fb4015874700b302ac4a1402b80e601e448681d90b2a1d72013c01502121e9200cc7470156210a00ac007002a00742f28634800f001c00c80270bca1e9200cc7ed004e1e94015879701b2043c050877d0032223c2cd401980561e5c3be80b3004e1e9405080190eba04ec3f180c10fbe03d402d87f101b2043c00e835b0fd2051c177805880b7006409e875c80870d54041402b803204d43ae4019804e1e940878019027e1fc4015810b0efa1d1c1ea817080571f8401387a5003204dc3cb80d9027e1fc40038095003a168c28a85170a1a140c3f6877d0016054421487e90fbe0d4c17784048033009c3d280190f2e04e43f8877d00561f8407b801d07aa089a015c10b0e8e0f541c04019804e1e9408780d9012a052428a850d017a001c00c877d0ece090c4528682800f001c013c02702561fc2013c77d024e1d743f684cd00561fbc07981870f2e0064087801d01ae02cc00587e9007a0bbc013840d0e8e23f427d85110186)))) (q (q (ReplayFast.packedGroup 6 0x143428a8023063501260fb80e500921f54123819b0a52146418d809f012a1f840988760809307dc46d820303aa088400340478486091c2ca87d4808b1fdc0cd81a90faa10bc40a4043864a202201dc4af102900ce06b80b3006205941f28039000e041c0cf874903de076404d858109d20e641c98660805f1e240b287f71132231421d40238142203200dc2ef07ca0d7c2d2401785d20b9c40a8055102100460d9803a801f003c00b810c801f00bc03680170e360044396801b0e4e003c38c80a50046043c089808f0e4a08444a040238e56005c011871a805f003c38c80170e361c54088872b0047006c3938049091e14542ad802309b61ca2011c3f707ea0b74163401780221cb438b80210e56003c38c803100920fd41f981070e261ccc04e84ad0956008c3914011801e1c64008872b002e1c6c38b8049020e1c4c04e82e707ba0d340f140178e560b9c007871901420f8c38b80170e5e0d5c08a883c802f008400b834d001e23dc38c4017801e1c6408880170e2a154401783250e5100be1fb83f506b20b2200dc72b0e2e006c1fb83f306a2185a011c7310352103a00dc7170ab2142c0078719009213d200bc00f0e3200c4024811102261c5439281310e42027c02781a50332069c0cf87230e3e1cc438e815f0492083c381401181661c5a007c01b018e004400781390e5d003e00783d50e35003e38b801102721cbc09a8715001e1c9c00b872d05ca1c6c02480dd09da145c18a4017803603bc2e5835306c61ca4007872705b60fd414a855f00221c6c0248135026e1c5448a872480231c6c00d8011105a1cb2008c01100361c5c007872700920b941a780dd09da15cc1b7835306d9004600d8717001e1c9c1fa80230e5a0b941ec834f01ba1cbc2a785590ab6142c49080b106da161c1a982950e51003e00d80170e2e008400787210e56028c02480c70c4a20b41b6871b0e461cb41a983e3034a0b9c00885790aee148c2998269040e047c07e872900661c74398871f02be064a00bc00f0e421cac051801b0092043c00b80c7026a04dc09c871b0e2a1c9411781fb1272021a00bc10f0e56003c390801b07ee02d420381e9026a005c39283530e2a1ca40fd890509fe021a011c4a30e650046024854c801f0114007801106a61c6c395872d07c60b9c050872d0e36012438b801f8aea1532008c0b500221c54017801b0e2e0084022871b0e56003c39683e305ce028402387230092035408788dd0092228c27387310342066c38e81910e3d004600f87130036011438d872b001e1cb41f182e700d2050439280b501a20354030804302861ca41f482af05ae00440468286803f006c022872b001e007c38a813506d9007e38d801b0e2e1cb41f180b501aa043c0b8400f808a1c6c02387230e560bcc08180ef0142006c02483f907ee06a417480230e3a06cc01b83a3015a1c54389802f003e147c03380f5001e02c406840238352006c01180f503d10116023872300360fd41f9804b0e5a0bcc02a803b01fe1cc420a81b30e3e1c74022888d025e04b438b87250e2a08f40fe815c808b008c1fa83f301b203d40228562809702bc07580470e461cac02483f907ea0b9c025863f006e1c7c0ca81bb036600cc398871d01fa008c2c6857b0a66013c275852b012e05ec389871503ee01a4096808e80970b9c075801b07ee0fd417a82ed0e621ca407e858d0ab60b2448d835301a61cba021c72d0e560f8c050810f0286010c397404781da16e400dc04900961cb406d871f003603b41258725024a1c9c0388195033a06643988721008e02bc05480ad0e561c6c38a871307c6045c0fe808080e3012c396807105ce1caa038c24307f20fd406d871f02fa0fcc00d852d0af6149438b8021024a1c9c07680330092138c0488071083e1cc2092c71700961cb4172801b04961c9406d871f04860fe41fa80dd0aae14940be8181033207dc0fe872112961c5200dc0db0e3e012c396824307f20fd4391819b02fa149c276871700361c9c17280dc80371c8c06d871f0336090c1fc83f502fa149c2908717023e1c74025872d0a5a15ec07e873105ea05bc00d82bc823f0fe41f9823d02d503f61fa83f303520bac20f40dd87ee0fcc1a782b881b70934391824307f20fcc06d88510e3a1c5c11e816b0a4214dc12d404b8096037438f80db849a036c39140dd8096066c0ce8723095e1cc2025c7170042090c02483f907ea012c38f803302fa13ac07e871b01ba1c5404a84910e560b8c16e82e90e4e1ca445e873081bb037447a41098142134a06ec24307f20fd4025871f02fa14b42a883f701b903f612183f907ea012c38f817d0a5a15441fb890101bb0d4c1b182cd0e51012e06e871b12020934391871704860fdc1fa835306c61ca407e872705b60b242ae84ed06a2012a07ec2f301fa040e252873081ff06b401d40fd804203bc06c80f50ac6024429e803704b606ac38e40f586c61ca401a804901b20b8412f40dd849e1c9412687230e2e090c07a80fd06c21cbc08d88f90a2a14642ad853904b61c7406c80dc81fb03bc322810f115d03d6050872a81bb10bc39840db8336068438f88510e3903661fb83f506a60d8c39482e105910196179805502de197c0db801b02c201940f981b080970fdc1f986170e550126024871b01be1c5a024c0490096031e09281da8093) (q (ReplayFast.packedGroup 6 0x2600187990f1202cc06b80050172142c2b68001102201341b94005800200d4408400180061e643c480b301ae1cd4007800b079e00043d8802300120014470814b0a2a145c28685030b361d9c05b83430466096427287f70a6a12bc12081a310290016006880d0012002c00087b100460f3c00187990f12035c16e82e9101220540a585150a1a166c3b3835300090036004800b00021ec401183cf00061e643c480d700421782004c00b00021ec401183cf00061e643c480d7004200c414d8113100604c40038009086e12a43fb400980021ec40018799101a0454409829b05ba010a000c00b079e000c3cc878901ae008401880f307ca2034409800d128a0484053880307fe041c098820f0e92001c3ea809d061e00040cc8927100e0b741748809102a03c401487f70f920764004400d80160f94409880d01e6000c3cc878901ae0084018800d0a02141c28684f30b360d6c40482ef02b201cc0ca81070e92027403c820705d2005c0678814801b000c3cc878901ae13d440382f300160f9440681070e9213143b083ff08f20f242d482fb0631002e3c480030f322034009800d0022204c00a87b1024e1d8404b800b10120bbc0948803021e02cc06b80b90c22141c122801f0fed005608780b301420f6c47040138022204c40680030f32004c3d88115096d004e481801110262034001894507a618d2008c00d101a000c3cc87890166035c008801307fe041c3b081190e91004e008800d101a000c3cc87890166035c01087b10026043c14d81130b5e200c0038325017220242838269033206940cf87d50fee1f24124818e802720343d880a1001a000c3cc87890166035c47d40118022041c3a480030f321e2405980d7001a02e42838555101a0274079803102321d84053832510120b7415b84e9100e065417980368023003440680030f321e2405980d70f620284008829b11f5004600187990f121ec405081f70166035c01880b911f6141c28181130a62145c40181530412083c00387d50332132c19c8222801b20340018013001a0a6c00880a50219004600187990f62044c401829b0262001c08a88130f12035c01088e3064a083c40487d5033209a428d83e112a90036009810f0022003404889428023043c0018903128900363c48351100e0bcc2d28353101a000c3cc80b301ae008400d880905ba003406284410a26007c022400d901a006c40482dd0f120d4440382f30b4a0d4c00980030f32041c3a4800d0f9200cc017400d85ba0bcc00187990f12035c01080310022001c00a88030522091410f800c802b0bcc25480030f321e2406b87f7008a011c03b876080271e2400982f3009d004e40680030f321e2405980d7002616941a980c30a26007c00a84f6803f000c3cc878901ae00840188039095e001c40a80a305d20c9a00ac0030f321e2406b802100621fdc44c8011000e028c0d28207004a0ba440380651029004e40680030f321e2406b87b10142123c28a850d0b360d4c20287f700061e643c480b310ce0c6c44c80490a2a14343b38243048e063c3ea400d80761fda002c24300061e6425782f10025000e002800d002a007c00183ef0d75012e01187b08007000c0f484a90096007c00a8003001a1ec43c480230176226403f8622802b00343d8800510260f54001800d0f6200d440880ef0096015402e849f06fa077416c82f710122034050801503d1013e1a88806802b00343d8878901be052c00a85188097000c08786f4802b20543c4802105fa00543fb824d0fa900d61a68788800700d400185490006201c4068005102600343d8803510220f6407380a106a60c344a64003800a204c00687b1006a20441ec835300060c2c40680e70142104a001c00312122022001c80d06a600d440882df001a1ec4073800510260f641b885710ab60b2c16282ab085a201c2bb856b0142000c1a0833d083a0c2c0d88814806b00343d880051026012c1ea880d00aa0ddc0278363101203bc1a9800d0f62001440980a1006a065402c8635128e046c1d18803000e129408283c480b30d4c1b180611011013e0108788806b0b7401a8927009e0c2c2a8805880c3043c16e800d0f62001440981090a3a1454185855b00b31bcc4828807055624ba02ac005001a0fb2025c00d00961ec200fc00d0f6200141ea8812801b0034408878901c62034173800510260f5c480835306e215cc2778107019a1d244868760801b24041b18809001a0d4c40683cf020e23cc3a4400d818e240406580590e92240406580051026003431a83d3101900363c4890101920d8c4048005102603343b081231006244412782d10fee1f5400383c701c207e404282e1094a2052002c0050fee007c48088e906a620440748789020e1d24066876101260d34408880d08420c3c4a64005820a200c02a8761000a007c48080c711d2041c1b28243049a20443c4874910121f54071834d05be00340ce84a71029003604982bb09d213ac006817880ab033400fc7b1003e23a41ef8810803f007c1b4806710120c94474881100aa1ec4011800500c1019e474881105be1ec401a801f00460da4030c78900421ec440880e70dfe01163fb81a1008a1f2200fc36110220d9440487b100460f7c3c4881105be1ec40738353003d0156173880c8097037c3c440498fee226402488030bce) (ReplayFast.packedGroup 6 0x3600d8280800f0014080800900260014011801100061b64326867b000e20ac2da85ad0b1220a40e98693039e1b4c20d86d0800b003c002887b0002001403d883f0c79001603d80150022003c00186d908ba001431e87010c9a030419984c30011001603d8011002a000c002800d004a004436c885b10ba1264369806b0d89003603d80110db200540078003088e0a3c00b846d00120034015886f03061b4c04186c4805716ec26e86590cf50036029800d093a1b3a002c07b00221b6422e80150006111c002828f002e11b4004867b000208d432c81c70b6a16cc2d6858310521ae449586d310de0e141ce86c501960d9a002c005002201ec36c8015000612cc39b881b0d7200ac349849b116608dc1a4402b8006004400a807b0db2001422e844700ae19ec44e882f097e07c43348497037e166443886d2800b004400a807b0db20a1401586c508ba000c223800500ae22740f3882f0cd20e7424b829f0da60f9c04c400580f60a9c00280fa80570044001849910b600962dd81f10cf50056008869f000620fc02040118022005401b8002802b00b401580150012009404086ba802b000c0078567005e117422383af071e19e4325827f10b212342c28667092e0054348402d804600b40558002805f008c05e402d805a009435b402d800611740078701071e14fc2dd84dd0c9620ac33c402b8716000a008c267001e000c223801100560074380849d009e00961c78002803b0dfc07d40138e02003a008c00904ce003c00180570716004c11a801d0e020044136802f0ca90076004800304ce015c1c58013001e0bec0018009071608d4133800f04da01b401786e100de193a009c67d001e000c380864700221a0422e80c0802311d401c8024801f01cc11c40038022000c01980708007000c00880fa800700d4365807b0dda004436f82170b7a15bc1d284990d820a7407c8009001e21ec0014011808a007400480350d9601ec376807908ba19fc00986a5005a159c03882f903960a1400888d6805b01ec37680350d96117403b802d00f61bb401a86cb003a19fc329800900261a9422e85bf0b12102c01886e7039e19bc2978297038207fc0ba88eb0832113c37140318b7e162433f805f0ca500b633f801d001200d4365834700f61bb403c849908ba12d434b884100ca16f200ec07f077e007403d86ed006a1b2c22e853f0b7a15bc2df8583081605540878079079e12642fc85fd0e02127432983ed07d219bc297803d089212b4255844d0b1e00b43d185970aca0ba403a401d80f60074038849d0061007603d86ed006a0074365403580f61bb4034839d006a1b7c1ba883f0dae0ebc004815507d100d6034807b0dda0ea41d0803480d301a400480f90dae021c03e86de810f01a4004808186ea11ba034c081010e01a4001c07b0c7a000a034c6c106ea20fc36b838d00e20edc03440878d2e19fc04386d700f61bb422e88410b7a126c25a86c1068a0192043c07b021e021c41f863d02020a9c1e0881c810f020403d86ed010e1b5c41f80f90c7a00240018450810f01ec376845d010e12f4437849b0dce1a5c0458009023a0a5c0e7866e8117020c018c0f70061021e04386df06ea0edc360838d00e201a617d8547020e01a2043c5bd010201ec37684b5079e18f43608003068a1a5c24d80650cfd020604088370dad0216352867f00b609aa040c70100ff058c360407d8d820dfc319407b8b4e1e9c07d40798756011203bc53f008b20fc36b401f808a1b3c00f86d680e720fc33b40718d5a170441f86b5071e1aba037c477115101b6350828b0cd501a6466892c80cf059c197405784f6015a032c43d0dc5000e00182a10ca61bb422e867f000203dc0e7810100121b9c36b8497075e12f42df858900bf106c371404f8cce0c0c44e86c28083017c3504037871e1a72012c4d500820ef402781730049000e23d8002800f11ec003400b801600da031c93f006d01860f0803680bb114c01b4059845200da02ac487006d013e0378036809b142401b404b909200da024c463006d011e2448036808b135c01b404388d600da01fc455006d00f623d822a804b1354012403b852e018a01cc4d5077100de35f86e9072a00dc08086a300761bac01e849900720ec414786e9007e194415484c0807f010c33686e9073200fc359404380761bac01c8297110600f403185bb1066010c37487010b221942021c4590dd100f601e86c8807f24c4425403d8dd220dc045403b8b4e1b7201cc00901f200de04586e8806b002407c86d680671b041c986de8063222c352402f84fa070a014c479076e22842d4808905860b3c2048175007e0942012c3bd07cd008e2d3810101f500861c5801f872a1ae200dc10100b5006624186ec802f0a2436c4007845610040034015839e1af2009c28f04e1004641c857c801f02fc365400d85a61b141d086cc801318c40048631001a18d41ca8636801b18c431b847d07660ed42b0830909b621b445a831f020e176405283e9007a0614109400b882e002c1bc84d7001a003c03984270915003e03d84d70bae08e2006c00b06f60de403e807b047216bc16a400b88c201ec21140098c6e0e64317400582aa0eea001c22b00310006141870b0002012c00081070e920274406400180021084000881100061e643c480b30062001400488e51019))) (q (ReplayFast.packedGroup 4 0x184021870100a9004e43c8309057d0046003810100220a0c18e801a8023040402d800d0651003e2498006801b128c0004005800e0014001801300220064038870100ba040400b800f0566019c006401980260e5c0034001800e000400c800300860e5c038804b008e017402c8201039a10c402840198002008400340018d82000436b8387000d000633f801903aa0404000401b872601c200cc65301f2000c01f8013000e002408083a900b61a9411a82250cde071c499400580f6001200bc07b0031005603d8278802701ec376401180f61a02007c07b0ca9003603d86e4800f1aac03d86e101f20024003828f001d001e00381010019001e03d86e1000e000c24d84970d2a012436d400d80f619f43508235044e1b7c21586e0800f19f403d866b0dc2001c004800d0d8e00ec2dd8833052e1b7c355859d001f0404350400d906e1aaa003c0f90d55001636c838b0dd9000e00280f7002600140118011001e000c2238009000e18f400a80170db2193433d845d105616d42d6858b0b0620a42c986c5001a0a14156802700521b4a006c011002e000c004800500461b64009864d0cf620ac2d688290b261b1400a800d03ce21741ce818b0da5005e0808004802b001401180070c7a20fc001801100260014011800d00121b643498857029d) (q (ReplayFast.packedGroup 2 0x40028071001a001c251804d0e020c0c085810704dd001600383970d96040407c80050012047400785bb10660212006c001000a001c08080f900b600241d48013001a128c1a5400d8006004c00880f907060034021801509b6041c031832d05820ffc04488ac8027000c008810100020a0c01f80130706) (ReplayFast.packedGroup 0 0xc0058003000a007400f8000800b20dc07d81010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14122 : (runProg 6 (evenMask 217) (s14122,get4 s14122 0) p14122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h74 h77 h78 h96 h103 h104 h110 h122 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s14122 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z7738,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1158,(R Z2585 u58 58),(R (R Z4468 u32 32) u96 96)⟩,⟨Z302,(R u78 Z1534 78),(R Z2883 u64 64),(R (R (R Z5351 u32 32) u90 90) u96 96)⟩,⟨(R u78 (R u77 Z635 77) 78),(R u117 Z1907 117),Z3412,(R Z5769 u106 106)⟩,⟨Z943,(R Z2321 u13 13),Z3741,(R Z7129 u74 74)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z7832 u64 64),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R Z1203 u32 32),(R u124 Z2697 124),Z4648⟩,⟨(R u4 Z352 4),Z1597,(R u57 Z3015 57),(R (R Z5514 u32 32) u96 96)⟩,⟨Z724,(R u103 Z2016 103),Z3489,Z6453⟩,⟨(R u4 Z984 4),Z2404,Z3837,(R Z7428 u104 104)⟩⟩,⟨⟨(R u4 Z147 4),(R Z1310 u58 58),(R u117 Z2751 117),(R Z5034 u126 126)⟩,⟨Z514,(R (R Z1764 u106 106) u114 114),(R Z3234 u64 64),(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126)⟩,⟨Z748,(R Z2055 u39 39),Z3591,(R Z6792 u64 64)⟩,⟨(R u53 Z1027 53),(R u103 Z2438 103),Z3886,Z7502⟩⟩,⟨⟨(R u68 Z172 68),(R u124 Z1429 124),(R u53 Z2817 53),(R Z5176 u126 126)⟩,⟨(R u4 Z560 4),(R u4 Z1828 4),Z3341,(R (R Z5637 u32 32) u96 96)⟩,⟨(R u65 Z843 65),Z2222,Z3647,(R Z7000 u64 64)⟩,⟨Z1104,(R u46 Z2469 46),(R Z4384 u106 106),(R Z7651 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z7753 u64 64),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1163,Z2639,Z4500⟩,⟨(R u103 Z317 103),Z1566,(R Z2909 u104 104),(R Z5390 u90 90)⟩,⟨(R u78 (R u77 Z681 77) 78),(R u117 Z1914 117),Z3418,Z5801⟩,⟨Z956,(R u46 Z2350 46),Z3780,(R (R Z7136 u64 64) u74 74)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),(R Z1229 u96 96),(R Z2715 u114 114),Z4660⟩,⟨(R u68 Z366 68),(R Z1603 u96 96),(R u124 (R u122 Z3094 122) 124),(R Z5543 u106 106)⟩,⟨(R u77 Z734 77),(R (R u103 Z2024 103) u104 104),Z3501,Z6541⟩,⟨(R u4 Z990 4),Z2411,Z3866,Z7444⟩⟩,⟨⟨(R u4 Z155 4),Z1372,(R u53 Z2757 53),(R (R Z5102 u32 32) u96 96)⟩,⟨Z535,Z1789,Z3247,(R (R Z5621 u32 32) u96 96)⟩,⟨(R (R Z779 u14 14) u32 32),(R u46 Z2137 46),Z3596,(R Z6847 u64 64)⟩,⟨(R u117 Z1056 117),(R u103 Z2445 103),(R (R Z4140 u32 32) u96 96),(R Z7530 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z1469,(R u117 Z2834 117),(R (R Z5239 u32 32) u96 96)⟩,⟨(R u4 Z566 4),(R u4 Z1837 4),Z3355,(R (R (R Z5648 u32 32) u96 96) u126 126)⟩,⟨Z885,(R (R Z2241 u105 105) u123 123),Z3691,(R Z7021 u64 64)⟩,⟨Z1117,(R (R Z2502 u104 104) u110 110),(R (R Z4424 u32 32) u96 96),(R Z7672 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7762 u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1175,(R (R Z2660 u113 113) u123 123),(R (R Z4567 u106 106) u114 114)⟩,⟨Z334,Z1570,(R u57 Z2922 57),(R (R (R Z5433 u32 32) u96 96) u106 106)⟩,⟨Z710,(R u46 Z1942 46),Z3425,Z5822⟩,⟨Z966,(R u46 Z2356 46),Z3800,(R Z7196 u104 104)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),(R Z1234 u96 96),(R u53 Z2729 53),(R (R (R Z4981 u32 32) u96 96) u106 106)⟩,⟨Z387,(R u65 Z1692 65),(R u124 (R Z3103 u123 123) 124),(R (R Z5591 u32 32) u96 96)⟩,⟨Z738,(R (R u103 Z2028 103) u104 104),Z3548,Z6561⟩,⟨(R u68 Z1006 68),Z2420,Z3875,(R Z7452 u64 64)⟩⟩,⟨⟨(R u68 Z160 68),(R (R Z1389 u89 89) u123 123),(R u53 Z2762 53),(R (R Z5123 u32 32) u96 96)⟩,⟨Z543,(R u103 Z1802 103),(R (R Z3263 u123 123) u125 125),(R (R (R Z5626 u32 32) u96 96) u114 114)⟩,⟨(R Z783 u32 32),(R u46 Z2154 46),Z3633,(R Z6911 u104 104)⟩,⟨(R u117 Z1065 117),(R u46 Z2455 46),(R (R Z4204 u32 32) u96 96),(R Z7587 u64 64)⟩⟩,⟨⟨(R u65 Z214 65),(R Z1473 u13 13),(R u117 (R u103 Z2844 103) 117),Z5297⟩,⟨(R u68 Z589 68),(R u68 Z1854 68),Z3375,(R Z5665 u106 106)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z2267 u60 60),Z3725,(R Z7036 u64 64)⟩,⟨Z1124,(R (R Z2506 u104 104) u110 110),(R (R Z4443 u32 32) u96 96),(R Z7686 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7786 u64 64) u104 104),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1181,Z2666,Z4624⟩,⟨(R u4 Z345 4),Z1590,(R u57 Z3011 57),Z5493⟩,⟨Z714,(R (R Z1972 u104 104) u110 110),Z3471,Z6193⟩,⟨(R u4 Z976 4),(R u46 Z2365 46),Z3827,(R Z7256 u64 64)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),Z1299,(R u117 Z2740 117),Z5021⟩,⟨(R Z462 u14 14),Z1736,(R u57 (R u53 Z3123 53) 57),(R (R (R Z5609 u32 32) u96 96) u106 106)⟩,⟨(R u77 Z744 77),Z2047,Z3583,(R Z6730 u64 64)⟩,⟨(R u68 Z1013 68),Z2433,Z3881,(R (R Z7478 u64 64) u104 104)⟩⟩,⟨⟨(R u68 Z168 68),Z1396,(R (R Z2805 u114 114) u126 126),(R Z5150 u106 106)⟩,⟨(R u4 Z551 4),Z1818,(R (R Z3314 u96 96) u126 126),(R (R Z5631 u32 32) u96 96)⟩,⟨(R u78 Z799 78),Z2198,Z3641,(R Z6958 u64 64)⟩,⟨Z1088,Z2461,(R (R Z4291 u90 90) u114 114),(R Z7617 u64 64)⟩⟩,⟨⟨(R Z254 u14 14),Z1505,(R u117 (R u103 Z2848 103) 117),(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106)⟩,⟨(R u78 (R u77 Z629 77) 78),(R u53 Z1879 53),Z3384,(R Z5691 u126 126)⟩,⟨Z938,(R u124 Z2285 124),Z3730,(R Z7093 u74 74)⟩,⟨Z1135,(R u57 (R u53 Z2525 53) 57),(R (R (R Z4461 u32 32) u96 96) u126 126),(R (R Z7722 u64 64) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7740 u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1160,Z2613,(R Z4476 u106 106)⟩,⟨(R Z303 u39 39),(R (R (R Z1548 u90 90) u96 96) u126 126),Z2894,(R Z5382 u90 90)⟩,⟨(R u77 Z639 77),(R u117 (R u103 Z1909 103) 117),Z3413,(R (R Z5772 u106 106) u126 126)⟩,⟨Z948,(R u77 Z2336 77),Z3749,(R Z7132 u74 74)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z7836 u64 64) u104 104),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R Z1207 u32 32),(R u124 Z2701 124),(R Z4650 u114 114)⟩,⟨(R u4 Z353 4),Z1598,(R u124 (R u122 Z3090 122) 124),(R (R Z5517 u32 32) u96 96)⟩,⟨Z725,(R u103 Z2018 103),Z3495,Z6493⟩,⟨(R u4 Z986 4),Z2405,Z3839,Z7431⟩⟩,⟨⟨(R u4 Z152 4),Z1341,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z5035⟩,⟨Z515,Z1765,(R Z3235 u64 64),(R (R (R Z5616 u32 32) u96 96) u106 106)⟩,⟨Z749,(R u57 Z2086 57),Z3593,(R Z6805 u64 64)⟩,⟨(R u53 Z1032 53),(R u103 Z2441 103),Z3914,(R Z7511 u64 64)⟩⟩,⟨⟨(R u68 Z173 68),(R u124 Z1430 124),(R u53 Z2819 53),Z5215⟩,⟨(R u4 Z561 4),(R u4 Z1831 4),Z3351,(R (R (R (R Z5641 u32 32) u96 96) u114 114) u126 126)⟩,⟨(R (R Z859 u89 89) u113 113),Z2224,Z3649,(R Z7003 u104 104)⟩,⟨Z1108,Z2472,Z4392,(R Z7659 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z7754 u104 104),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1165,Z2646,(R Z4508 u126 126)⟩,⟨(R u103 Z323 103),Z1567,(R Z2910 u104 104),(R Z5396 u90 90)⟩,⟨(R u78 (R u77 Z686 77) 78),Z1924,Z3420,Z5818⟩,⟨Z958,(R u46 Z2351 46),Z3789,(R (R Z7144 u64 64) u74 74)⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),(R Z1230 u96 96),(R u53 Z2721 53),(R Z4668 u126 126)⟩,⟨(R u68 Z371 68),Z1659,(R u124 Z3095 124),Z5571⟩,⟨(R u77 Z735 77),(R (R u103 Z2025 103) u104 104),Z3505,(R Z6545 u104 104)⟩,⟨(R u68 Z999 68),Z2413,Z3868,(R Z7447 u104 104)⟩⟩,⟨⟨(R u4 Z156 4),Z1373,(R u53 Z2758 53),(R (R (R Z5117 u32 32) u96 96) u106 106)⟩,⟨Z538,(R Z1790 u39 39),(R (R Z3258 u123 123) u125 125),(R (R (R Z5623 u32 32) u96 96) u126 126)⟩,⟨(R Z780 u14 14),(R u46 Z2147 46),Z3613,(R (R Z6873 u64 64) u104 104)⟩,⟨(R u117 Z1058 117),(R u103 Z2447 103),(R Z4152 u106 106),(R Z7538 u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R Z1470 u13 13),(R u117 (R u103 Z2835 103) 117),(R (R Z5240 u32 32) u96 96)⟩,⟨(R u68 Z577 68),(R u4 Z1838 4),Z3357,(R (R Z5649 u32 32) u96 96)⟩,⟨Z888,Z2242,Z3692,(R (R Z7026 u64 64) u104 104)⟩,⟨Z1119,(R Z2503 u110 110),(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z7675 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7767 u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1177,(R (R Z2661 u113 113) u123 123),(R (R Z4584 u106 106) u126 126)⟩,⟨(R u4 Z335 4),Z1571,(R u57 Z2928 57),(R (R Z5435 u32 32) u96 96)⟩,⟨Z711,Z1957,Z3427,Z5989⟩,⟨Z967,(R u46 Z2359 46),Z3806,(R Z7201 u64 64)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),(R u57 Z1239 57),(R u53 Z2735 53),(R (R Z4983 u32 32) u96 96)⟩,⟨(R u1 Z389 1),Z1712,(R u57 (R u53 Z3110 53) 57),(R (R Z5594 u32 32) u96 96)⟩,⟨Z739,(R u103 Z2029 103),Z3550,(R Z6565 u64 64)⟩,⟨(R u68 Z1008 68),Z2428,Z3876,(R Z7455 u104 104)⟩⟩,⟨⟨(R u68 Z161 68),(R (R Z1391 u89 89) u123 123),(R u117 Z2782 117),(R (R (R Z5125 u32 32) u96 96) u126 126)⟩,⟨Z544,Z1805,(R u124 Z3295 124),(R (R Z5627 u32 32) u96 96)⟩,⟨(R (R Z784 u14 14) u32 32),Z2189,Z3635,(R Z6916 u64 64)⟩,⟨(R u117 Z1067 117),(R u46 Z2456 46),Z4224,Z7595⟩⟩,⟨⟨Z228,(R u77 Z1476 77),(R u117 Z2845 117),(R (R (R Z5314 u32 32) u90 90) u96 96)⟩,⟨(R u68 Z590 68),(R u68 Z1859 68),Z3376,(R (R Z5670 u106 106) u126 126)⟩,⟨(R (R Z916 u90 90) u114 114),(R Z2268 u60 60),Z3726,(R Z7038 u74 74)⟩,⟨Z1126,(R u57 (R u53 Z2512 53) 57),(R (R Z4444 u32 32) u96 96),(R Z7687 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7790 u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1182,Z2667,(R Z4628 u114 114)⟩,⟨(R u4 Z346 4),Z1594,(R u57 Z3012 57),(R (R Z5509 u32 32) u96 96)⟩,⟨Z715,(R (R Z1974 u104 104) u110 110),Z3472,Z6309⟩,⟨(R u4 Z978 4),(R u46 (R Z2370 u14 14) 46),Z3829,(R Z7259 u104 104)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z1300,(R u117 Z2741 117),Z5022⟩,⟨(R Z466 u14 14),(R Z1760 u106 106),(R (R Z3180 u58 58) u64 64),(R (R (R Z5610 u32 32) u96 96) u106 106)⟩,⟨(R u77 Z745 77),Z2050,Z3585,(R Z6734 u74 74)⟩,⟨(R u68 Z1015 68),Z2434,Z3882,(R Z7482 u64 64)⟩⟩,⟨⟨(R u68 Z169 68),(R Z1415 u32 32),Z2806,(R (R Z5155 u106 106) u126 126)⟩,⟨(R u4 Z554 4),(R u4 Z1822 4),Z3317,(R (R Z5633 u32 32) u96 96)⟩,⟨(R Z809 u96 96),Z2207,Z3642,(R Z6970 u64 64)⟩,⟨Z1090,Z2463,Z4324,(R (R Z7622 u64 64) u104 104)⟩⟩,⟨⟨(R u78 Z269 78),Z1507,Z2859,(R (R (R Z5344 u32 32) u90 90) u96 96)⟩,⟨(R u78 (R u77 Z631 77) 78),(R u117 (R u103 Z1900 103) 117),Z3385,(R Z5761 u106 106)⟩,⟨Z940,(R u124 Z2287 124),Z3732,(R Z7108 u74 74)⟩,⟨Z1137,Z2576,(R (R (R Z4462 u32 32) u96 96) u126 126),Z7730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z7743,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1161,Z2623,Z4484⟩,⟨(R Z304 u39 39),Z1553,(R Z2906 u104 104),(R Z5383 u90 90)⟩,⟨(R u77 Z651 77),(R u117 (R u103 Z1911 103) 117),Z3415,Z5789⟩,⟨Z950,(R (R (R Z2342 u105 105) u110 110) u125 125),Z3756,(R Z7134 u74 74)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z7842 u64 64) u104 104),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1215,(R u124 Z2709 124),(R Z4652 u114 114)⟩,⟨(R u68 Z361 68),Z1599,(R u124 (R u122 Z3092 122) 124),(R (R (R Z5519 u32 32) u96 96) u126 126)⟩,⟨(R u77 Z732 77),(R u103 Z2021 103),Z3498,Z6533⟩,⟨(R u4 Z987 4),Z2407,Z3854,(R Z7433 u64 64)⟩⟩,⟨⟨(R u4 Z153 4),Z1347,(R u53 Z2754 53),Z5041⟩,⟨Z517,(R Z1787 u39 39),Z3237,(R (R Z5617 u32 32) u96 96)⟩,⟨Z756,(R u57 Z2089 57),Z3594,(R Z6823 u104 104)⟩,⟨(R u53 Z1038 53),(R u103 Z2442 103),(R (R Z4072 u32 32) u96 96),Z7520⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z1441 u90 90) u96 96),(R u53 Z2821 53),Z5228⟩,⟨(R u4 Z563 4),(R u4 Z1833 4),Z3352,(R (R (R Z5642 u32 32) u96 96) u114 114)⟩,⟨Z864,Z2233,Z3651,(R Z7008 u64 64)⟩,⟨Z1113,Z2487,Z4408,(R Z7661 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7758 u64 64) u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1169,Z2649,Z4512⟩,⟨(R u103 Z327 103),Z1568,(R Z2911 u104 104),(R Z5402 u90 90)⟩,⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R u46 Z1935 46),Z3422,Z5819⟩,⟨Z961,(R u46 Z2353 46),Z3793,(R (R Z7157 u64 64) u74 74)⟩⟩,⟨⟨Z88,(R Z1232 u96 96),(R u53 Z2725 53),(R Z4716 u126 126)⟩,⟨(R u68 Z372 68),(R u1 Z1663 1),(R u124 Z3097 124),(R (R (R Z5588 u32 32) u96 96) u106 106)⟩,⟨Z736,(R (R u103 Z2026 103) u104 104),Z3506,Z6549⟩,⟨(R u68 Z1002 68),Z2414,Z3873,Z7448⟩⟩,⟨⟨(R u4 Z157 4),Z1375,(R u53 Z2759 53),(R (R Z5119 u32 32) u96 96)⟩,⟨Z540,(R Z1791 u39 39),(R (R Z3259 u123 123) u125 125),(R (R Z5624 u32 32) u96 96)⟩,⟨(R (R Z781 u14 14) u32 32),(R u46 Z2149 46),Z3620,(R Z6882 u64 64)⟩,⟨(R u117 Z1062 117),Z2450,Z4164,(R (R Z7556 u64 64) u104 104)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z1471 u13 13),(R u117 Z2836 117),(R (R Z5243 u32 32) u96 96)⟩,⟨(R u68 Z580 68),(R u68 Z1848 68),Z3359,(R (R (R Z5652 u32 32) u96 96) u126 126)⟩,⟨(R Z911 u90 90),Z2243,Z3696,(R Z7030 u64 64)⟩,⟨Z1121,(R (R Z2504 u104 104) u110 110),(R (R (R Z4432 u32 32) u96 96) u106 106),(R (R Z7677 u64 64) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7768 u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1178,(R (R Z2663 u113 113) u123 123),Z4596⟩,⟨(R u4 Z339 4),Z1572,(R (R u57 Z2929 57) u58 58),(R (R Z5436 u32 32) u96 96)⟩,⟨Z712,Z1969,Z3469,Z6061⟩,⟨Z970,(R u46 Z2360 46),Z3823,Z7220⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R u57 Z1242 57),(R u53 Z2736 53),(R (R Z4984 u32 32) u96 96)⟩,⟨(R u77 (R u65 Z424 65) 77),Z1729,(R u57 (R u53 Z3116 53) 57),(R (R (R Z5596 u32 32) u96 96) u126 126)⟩,⟨(R u77 Z742 77),Z2044,Z3563,(R Z6567 u64 64)⟩,⟨(R u68 Z1010 68),(R u103 Z2429 103),Z3877,(R Z7460 u64 64)⟩⟩,⟨⟨(R u68 Z162 68),(R (R Z1393 u89 89) u123 123),(R u117 Z2783 117),(R (R Z5126 u32 32) u96 96)⟩,⟨Z545,(R u103 Z1808 103),(R u124 Z3296 124),(R (R Z5628 u32 32) u96 96)⟩,⟨(R u78 Z788 78),Z2194,Z3637,(R Z6940 u104 104)⟩,⟨Z1076,(R u46 Z2458 46),Z4228,(R Z7596 u64 64)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z1495 u89 89) u125 125),(R u117 (R u103 Z2846 103) 117),(R (R (R Z5327 u32 32) u90 90) u96 96)⟩,⟨(R u68 Z592 68),(R u68 Z1860 68),Z3378,Z5680⟩,⟨Z917,(R u124 Z2274 124),Z3727,(R Z7042 u74 74)⟩,⟨Z1128,(R u57 (R u53 Z2518 53) 57),(R (R Z4452 u32 32) u96 96),Z7695⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7795 u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1186,Z2673,Z4632⟩,⟨(R u4 Z347 4),Z1595,(R u57 Z3013 57),(R (R (R Z5511 u32 32) u96 96) u106 106)⟩,⟨Z722,(R Z1975 u110 110),Z3475,Z6361⟩,⟨(R u4 Z980 4),Z2401,Z3830,(R Z7264 u64 64)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z1302,(R u117 Z2744 117),Z5028⟩,⟨Z493,(R (R Z1762 u106 106) u114 114),(R Z3232 u64 64),(R (R (R Z5612 u32 32) u96 96) u106 106)⟩,⟨(R u77 Z746 77),(R Z2052 u39 39),Z3586,Z6781⟩,⟨(R u68 Z1016 68),(R u103 Z2435 103),Z3883,(R Z7488 u64 64)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z1419 u32 32) u60 60),(R u53 Z2808 53),Z5165⟩,⟨(R u4 Z555 4),(R u4 Z1825 4),Z3331,(R (R Z5634 u32 32) u96 96)⟩,⟨(R u1 Z814 1),Z2212,Z3644,(R Z6981 u64 64)⟩,⟨Z1093,(R u46 Z2465 46),Z4344,Z7633⟩⟩,⟨⟨(R u78 Z274 78),Z1509,Z2878,(R (R (R Z5345 u32 32) u90 90) u96 96)⟩,⟨(R u78 (R u77 Z632 77) 78),(R u117 Z1903 117),Z3386,(R Z5763 u106 106)⟩,⟨Z941,(R Z2290 u106 106),Z3735,(R (R Z7117 u64 64) u74 74)⟩,⟨Z1146,(R Z2581 u58 58),(R (R (R Z4463 u32 32) u96 96) u126 126),(R Z7735 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z7747 u64 64),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1162,Z2635,Z4488⟩,⟨(R Z306 u39 39),Z1564,(R Z2908 u104 104),(R Z5389 u90 90)⟩,⟨(R u78 (R u77 Z680 77) 78),(R u117 (R u103 Z1913 103) 117),Z3417,Z5795⟩,⟨Z954,(R u46 Z2349 46),Z3778,(R Z7135 u74 74)⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),Z1218,(R u124 Z2710 124),Z4656⟩,⟨(R u68 Z365 68),(R Z1602 u96 96),(R u124 (R u122 Z3093 122) 124),(R (R Z5520 u32 32) u96 96)⟩,⟨(R u77 Z733 77),(R u103 Z2023 103),Z3500,Z6537⟩,⟨(R u4 Z989 4),Z2408,Z3861,(R Z7443 u64 64)⟩⟩,⟨⟨(R u4 Z154 4),Z1349,(R u53 Z2755 53),(R (R (R Z5075 u32 32) u90 90) u96 96)⟩,⟨Z518,(R Z1788 u39 39),Z3245,(R (R Z5618 u32 32) u96 96)⟩,⟨Z758,(R u57 Z2095 57),Z3595,(R Z6828 u64 64)⟩,⟨(R u117 Z1053 117),(R u103 Z2444 103),(R Z4116 u126 126),Z7529⟩⟩,⟨⟨(R u1 Z176 1),Z1447,(R u117 Z2833 117),(R (R (R Z5237 u32 32) u96 96) u106 106)⟩,⟨(R u4 Z564 4),(R u4 Z1836 4),Z3353,(R (R (R Z5645 u32 32) u96 96) u126 126)⟩,⟨Z882,(R (R Z2238 u105 105) u123 123),Z3690,(R Z7015 u64 64)⟩,⟨Z1115,(R (R Z2501 u104 104) u110 110),(R (R Z4422 u32 32) u96 96),(R Z7666 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7760,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1172,Z2658,(R Z4560 u106 106)⟩,⟨Z328,Z1569,(R u57 Z2921 57),Z5424⟩,⟨Z705,(R u46 Z1939 46),Z3424,(R Z5821 u126 126)⟩,⟨Z964,(R u46 Z2354 46),Z3799,Z7191⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),(R Z1233 u96 96),(R u53 Z2728 53),(R (R Z4979 u32 32) u96 96)⟩,⟨(R u68 Z377 68),(R u65 Z1689 65),(R u124 Z3098 124),(R (R Z5590 u32 32) u96 96)⟩,⟨Z737,(R (R u103 Z2027 103) u104 104),Z3540,Z6557⟩,⟨(R u68 Z1004 68),Z2417,Z3874,Z7450⟩⟩,⟨⟨(R u4 Z158 4),Z1384,(R u53 Z2760 53),(R (R Z5120 u32 32) u96 96)⟩,⟨Z541,(R u103 Z1796 103),(R (R Z3260 u123 123) u125 125),(R (R Z5625 u32 32) u96 96)⟩,⟨(R (R Z782 u14 14) u32 32),Z2151,Z3632,(R (R Z6900 u64 64) u74 74)⟩,⟨(R u117 Z1064 117),Z2454,Z4176,(R Z7577 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),(R Z1472 u13 13),(R u117 Z2843 117),(R (R (R Z5245 u32 32) u96 96) u126 126)⟩,⟨(R u68 Z581 68),(R u68 Z1853 68),Z3373,(R Z5664 u106 106)⟩,⟨(R (R Z914 u90 90) u114 114),Z2264,Z3719,(R Z7035 u64 64)⟩,⟨Z1123,(R Z2505 u104 104),(R (R Z4440 u32 32) u96 96),(R Z7681 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7781 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1179,(R (R Z2665 u113 113) u123 123),Z4608⟩,⟨(R u4 Z341 4),Z1573,(R u57 Z3010 57),(R (R (R Z5441 u32 32) u96 96) u126 126)⟩,⟨Z713,(R (R Z1971 u104 104) u110 110),Z3470,(R Z6129 u74 74)⟩,⟨(R u4 Z973 4),(R u46 Z2362 46),Z3826,(R Z7237 u64 64)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R u57 Z1248 57),(R u117 Z2737 117),(R (R (R Z4989 u32 32) u96 96) u126 126)⟩,⟨(R Z461 u14 14),Z1734,(R u57 (R u53 Z3122 53) 57),(R (R (R Z5608 u32 32) u96 96) u106 106)⟩,⟨(R u77 Z743 77),Z2045,Z3582,(R Z6597 u64 64)⟩,⟨(R u68 Z1012 68),(R u103 Z2432 103),Z3880,(R Z7476 u104 104)⟩⟩,⟨⟨(R u68 Z163 68),Z1394,(R u117 Z2789 117),(R Z5149 u106 106)⟩,⟨(R u4 Z548 4),Z1815,(R u124 Z3307 124),(R (R (R Z5630 u32 32) u96 96) u126 126)⟩,⟨(R u78 Z797 78),Z2196,Z3639,(R Z6945 u64 64)⟩,⟨Z1087,Z2459,(R (R Z4275 u90 90) u106 106),(R Z7604 u64 64)⟩⟩,⟨⟨(R Z250 u14 14),Z1500,(R u117 Z2847 117),(R (R (R Z5340 u32 32) u90 90) u96 96)⟩,⟨(R u78 (R u77 Z628 77) 78),(R u68 Z1864 68),Z3382,(R Z5685 u126 126)⟩,⟨Z935,(R u124 Z2276 124),Z3729,(R Z7071 u74 74)⟩,⟨Z1129,(R u57 (R u53 Z2524 53) 57),(R (R Z4456 u32 32) u96 96),(R Z7696 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z7822 u64 64) u104 104),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1195,(R Z2690 u60 60),(R Z4644 u126 126)⟩,⟨(R u4 Z351 4),Z1596,(R u57 Z3014 57),(R (R Z5513 u32 32) u96 96)⟩,⟨Z723,(R (R Z1976 u104 104) u110 110),Z3488,Z6409⟩,⟨(R u4 Z982 4),Z2402,Z3833,(R Z7277 u64 64)⟩⟩,⟨⟨(R u4 Z145 4),Z1305,(R u117 Z2745 117),Z5029⟩,⟨Z512,(R (R Z1763 u106 106) u114 114),(R Z3233 u64 64),(R (R (R Z5613 u32 32) u96 96) u106 106)⟩,⟨(R u77 Z747 77),(R Z2053 u39 39),Z3589,(R Z6787 u104 104)⟩,⟨Z1023,(R u103 Z2436 103),Z3884,Z7501⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z1420 u32 32) u60 60),(R u53 Z2810 53),(R Z5170 u126 126)⟩,⟨(R u4 Z557 4),(R u4 Z1827 4),Z3337,(R (R (R Z5636 u32 32) u96 96) u126 126)⟩,⟨(R u65 Z840 65),Z2220,Z3645,(R Z6991 u64 64)⟩,⟨Z1103,(R u46 Z2467 46),Z4356,(R Z7642 u64 64)⟩⟩,⟨⟨Z277,Z1518,(R Z2881 u64 64),(R (R (R (R Z5350 u32 32) u90 90) u96 96) u126 126)⟩,⟨(R u78 (R u77 Z634 77) 78),(R u117 Z1905 117),Z3390,(R (R Z5766 u106 106) u126 126)⟩,⟨Z942,Z2295,Z3739,(R Z7126 u74 74)⟩,⟨Z1151,(R Z2582 u58 58),(R (R (R Z4464 u32 32) u96 96) u126 126),Z7736⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14122 ok14122)
