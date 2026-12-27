import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s38051 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326221) (lf 91269531746326) (lf 90117)) (node (lf 8486285992611741450374) (lf 17046683655) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840311491) (lf 136351119769646) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 1022435872735952918) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624270987) (lf 3506491) (lf 127553684439066) (lf 13624270987)) (node (lf 130304007577741) (lf 918833285130780700) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 1144026463994478646) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584194661) (lf 1044959919931719728) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161207443) (lf 3457383) (lf 972868785151868966) (lf 14161207443)) (node (lf 12550840499) (lf 1117018059967332380) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353737) (lf 139652607492186) (lf 132506252353737) (lf 132506252353737)) (node (lf 974947) (lf 7674521151578461880332) (lf 974947) (lf 974947))) (node (node (lf 18144022454287) (lf 9060139038) (lf 127556637229126) (lf 18144022454287)) (node (lf 103916399583387) (lf 1117018059967332382) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057741) (lf 1135039055815114838) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905775456441) (lf 693632414114856974) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1335435) (lf 3359007) (lf 7231979443291280621590) (lf 1335435)) (node (lf 11879653543) (lf 123154362794070) (lf 11879653543) (lf 11879653543)) (node (lf 1035937878814244998) (lf 8412724199592309817390) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835916005) (lf 124804905271322) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 918828891648401546) (lf 3391821) (lf 846764697050382368) (lf 918828891648401546)) (node (lf 91277957943850287122169894) (lf 1008908577555300380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062962225558880396) (lf 119859250413626) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676909) (lf 1022431477239513148) (lf 15906676909) (lf 15906676909))) (node (node (lf 83573018345606) (lf 3391859) (lf 118759067680816) (lf 83573018345606)) (node (lf 12685058227) (lf 11677319198) (lf 12685058227) (lf 12685058227)) (node (lf 1777875) (lf 136355548954736) (lf 1777875) (lf 1777875)) (node (lf 2056419) (lf 87970325725196) (lf 2056419) (lf 2056419))) (node (node (lf 53328528793629) (lf 1008900883591462956) (lf 53328528793629) (lf 53328528793629)) (node (lf 33538661785629) (lf 11543167020) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555800657) (lf 9298276031209849946212) (lf 53332555800657) (lf 53332555800657)) (node (lf 1007675) (lf 792711605917188110) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1368199) (lf 3309863) (lf 10067083286) (lf 1368199)) (node (lf 11745468587) (lf 1144046255808168048) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 126455917625396) (lf 14564270279) (lf 14564270279)) (node (lf 8855486620552901755048) (lf 1044959918857977888) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 927837190414786694) (lf 3424599) (lf 114359947362336) (lf 927837190414786694)) (node (lf 131404458745999) (lf 1008918473160097820) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714439) (lf 9372026955618059157562) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 1022431477910601798) (lf 16175194343) (lf 16175194343))) (node (node (lf 1777817) (lf 3473789) (lf 882808887232200764) (lf 1777817)) (node (lf 93696104730989123407757334) (lf 13690830878) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348809) (lf 8412724216084984234060) (lf 53332287348809) (lf 53332287348809)) (node (lf 2040053) (lf 8560136003903971360780) (lf 2040053) (lf 2040053))) (node (node (lf 12013838499) (lf 9060401206) (lf 12013838499) (lf 12013838499)) (node (lf 34638576148527) (lf 918828887755554860) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892579) (lf 1022421578413490188) (lf 1892579) (lf 1892579)) (node (lf 1139548161054703804) (lf 936826793993306126) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1384601) (lf 3424565) (lf 101165404979226) (lf 1384601)) (node (lf 33538124849165) (lf 11543085084) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980291) (lf 13690830902) (lf 13758980291) (lf 13758980291)) (node (lf 1958125) (lf 1130506871703568422) (lf 1958125) (lf 1958125))) (node (node (lf 14026940559) (lf 3277149) (lf 114360215797796) (lf 14026940559)) (node (lf 132503030849681) (lf 131948912230428) (lf 132503030849681) (lf 132503030849681)) (node (lf 101553310987325458780586000) (lf 138552290541646) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192074417) (lf 811100) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 981886983751221386) (lf 229381) (lf 972881979291402302) (lf 981886983751221386)) (node (lf 136351858458776) (lf 1080976068271767582) (lf 136351858458776) (lf 136351858458776)) (node (lf 51133398212635) (lf 8855419053356566134862) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986798679) (lf 5682272792713718054926) (lf 7986798679) (lf 7986798679))) (node (node (lf 125905692598437) (lf 14630469639) (lf 125905692598437) (lf 125905692598437)) (node (lf 139650796044462) (lf 7600869301964008489006) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074083391570215076) (lf 1022420479036063758) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326211) (lf 84672461881366) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 90119) (lf 3293455) (lf 7674638250666331865110) (lf 90119)) (node (lf 1384489) (lf 1008918473160097799) (lf 1384489) (lf 1384489)) (node (lf 15369576645) (lf 918829987267182638) (lf 15369576645) (lf 15369576645)) (node (lf 57731273498697) (lf 16845553686) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1155085) (lf 3350935) (lf 91270202834976) (lf 1155085)) (node (lf 8707709976289488486564) (lf 1144013269854748700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114897932) (lf 138546787303478) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389501029) (lf 16845766704) (lf 8389501029) (lf 8389501029))) (node (node (lf 1253523) (lf 3359083) (lf 828759094633889840) (lf 1253523)) (node (lf 12550824083) (lf 1135033558256893980) (lf 12550824083) (lf 12550824083)) (node (lf 8855378520966094717072) (lf 136354475212896) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811059) (lf 6936669403027247153164) (lf 811059) (lf 811059))) (node (node (lf 34636831121423) (lf 1105950) (lf 1044949469739319376) (lf 34636831121423)) (node (lf 9224227824150620029098) (lf 1135033558256893982) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839366271999406604316) (lf 9298185953719744233562) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 136905641107641) (lf 6789122473134578204686) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1597603) (lf 3211553) (lf 8560145016600784257046) (lf 1597603)) (node (lf 12416524453) (lf 138547525812310) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 9371954891426951331886) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404873) (lf 1022407286104293408) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43432789811215) (lf 3359055) (lf 7969849211738563002400) (lf 43432789811215)) (node (lf 97318524510375) (lf 13825064988) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920481182758551622) (lf 131953878499386) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9298240007367613317292) (lf 1130531062436134972) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2214797335) (lf 3375481) (lf 7010609525898806263864) (lf 2214797335)) (node (lf 12416622757) (lf 1135002771930857502) (lf 12416622757) (lf 12416622757)) (node (lf 2007257) (lf 139654620758136) (lf 2007257) (lf 2007257)) (node (lf 1859763) (lf 91268860657676) (lf 1859763) (lf 1859763))) (node (node (lf 87046200935750735069642768) (lf 11678048302) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11658617006051033448476) (lf 112161729380396) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1585320401323098192) (lf 9298276032309361573990) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2056379) (lf 101164599672846) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598021) (lf 3457325) (lf 6936696432321592819738) (lf 598021)) (node (lf 11745452195) (lf 112155286552604) (lf 11745452195) (lf 11745452195)) (node (lf 15638012101) (lf 139650057355316) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 1022413883442593828) (lf 909421) (lf 909421))) (node (node (lf 2214731791) (lf 3178841) (lf 10738171936) (lf 2214731791)) (node (lf 8781505959783715651726) (lf 1117004865827602460) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 123158993305676) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 15235334214) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 3383707) (lf 936852082760745020) (lf 1269787)) (node (lf 31339772813337) (lf 15033171998) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769417) (lf 9371954907919625748556) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980549813) (lf 882782498953134092) (lf 16980549813) (lf 16980549813))) (node (node (lf 1351717) (lf 131950455947318) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 9150503889449974857772) (lf 69823216705583) (lf 69823216705583)) (node (lf 64328477483045) (lf 124803965747212) (lf 64328477483045) (lf 64328477483045)) (node (lf 1720444884832141422) (lf 1044913185855602702) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1138699) (lf 3424567) (lf 7969840201240773361690) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 1116987273641295900) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698537163) (lf 15033172022) (lf 14698537163) (lf 14698537163)) (node (lf 1941675) (lf 1022431475763118118) (lf 1941675) (lf 1941675))) (node (node (lf 11879587985) (lf 3473761) (lf 96768163708966) (lf 11879587985)) (node (lf 1080961229026328744) (lf 1008926169741606940) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132505178595533) (lf 15301640278) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057660081) (lf 16846225512) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 51129505521691) (lf 113258757996572) (lf 127556100358206) (lf 51129505521691)) (node (lf 1531963) (lf 1080977167783411742) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191309338) (lf 8855446074954330406990) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16712130791) (lf 6936651389728249266190) (lf 16712130791) (lf 16712130791))) (node (node (lf 1026919682362613922) (lf 15033491552) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 13624713411) (lf 1008901980485500974) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 124804099964942) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3383707) (lf 6936696430122569564182) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 3293463) (lf 7674674279463350894614) (lf 548875)) (node (lf 7046766631) (lf 1117004866834595916) (lf 7046766631) (lf 7046766631)) (node (lf 56630151012419) (lf 9298077843139431333934) (lf 56630151012419) (lf 56630151012419)) (node (lf 66528037642341) (lf 1022413882771505178) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000834017446539126980612) (lf 3227973) (lf 7674638256163890004000) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 123151745204252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 1035953265466703926) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389500973) (lf 1022435875017654328) (lf 8389500973) (lf 8389500973))) (node (node (lf 1237015) (lf 3539307) (lf 855780692398161968) (lf 1237015)) (node (lf 64325524332597) (lf 1135043453861691420) (lf 64325524332597) (lf 64325524332597)) (node (lf 1728595) (lf 131956697071716) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 8559982881516640485388) (lf 2056437) (lf 2056437))) (node (node (lf 34636696838159) (lf 119855827861534) (lf 14496268376) (lf 34636696838159)) (node (lf 9224227823600260169882) (lf 1144052852273938462) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114554575) (lf 9298185957018279116896) (lf 17114554575) (lf 17114554575)) (node (lf 1121531563521802424) (lf 7674566188674247294990) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 565253) (lf 3178789) (lf 891795195766030358) (lf 565253)) (node (lf 15637881001) (lf 1026943869403299936) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 102266661453876) (lf 5436416069) (lf 5436416069)) (node (lf 132506789388489) (lf 1022420480244023328) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81605370651179753903570950) (lf 3490127) (lf 7305793446681575456800) (lf 81605370651179753903570950)) (node (lf 97318524477583) (lf 15301640220) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 8265060181606887161914) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 16845865020) (lf 7584211023) (lf 7584211023))) (node (node (lf 5972959257) (lf 3473785) (lf 104465953177656) (lf 5972959257)) (node (lf 31339772796951) (lf 113254932594718) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106587159) (lf 8412643151291691417676) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389599349) (lf 7674638245168773726220) (lf 8389599349) (lf 8389599349))) (node (node (lf 123156108083344) (lf 12080021509) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100905971885) (lf 123156845821996) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101272273) (lf 1022399588180606988) (lf 15101272273) (lf 15101272273)) (node (lf 68727329235005) (lf 103363622961166) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 79791760605869320014184452) (lf 3457327) (lf 720660608948895770) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 123151745007644) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 9371972909123995729972) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 1022431475628900388) (lf 892971) (lf 892971))) (node (node (lf 3288473613) (lf 3293529) (lf 96768029491236) (lf 3288473613)) (node (lf 62125695688749) (lf 1008919572671741980) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523155985) (lf 136353133035596) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718383) (lf 1044959922079203408) (lf 17114718383) (lf 17114718383))) (node (node (lf 50031738740763) (lf 3506559) (lf 1044938474623041596) (lf 50031738740763)) (node (lf 11511025036863824265240) (lf 16643981342) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272265) (lf 8855473095452583051340) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 108861046964236) (lf 2023543) (lf 2023543))) (node (node (lf 55528894341157) (lf 12483354682) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216672799) (lf 1080958476085805100) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598382910851810972958756) (lf 16845471756) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 14093884496544902529086) (lf 6493947550754970746902) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 5033271307) (lf 3211577) (lf 855768597770256410) (lf 5033271307)) (node (lf 97318390292621) (lf 927837185984806940) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 16643981366) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958059) (lf 15235072038) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 3391845) (lf 7010609516003201613862) (lf 1204243)) (node (lf 1466419) (lf 1135026961187029020) (lf 1466419) (lf 1466419)) (node (lf 132506252353743) (lf 16912449622) (lf 132506252353743) (lf 132506252353743)) (node (lf 8892402629997261095088) (lf 7674485122781442850828) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 51129505521677) (lf 125353386082332) (lf 114362363281476) (lf 51129505521677)) (node (lf 94905178124558541550600218) (lf 138546787303454) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14698504347) (lf 1080983764853276758) (lf 14698504347) (lf 14698504347)) (node (lf 66528305946681) (lf 675618015605342222) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 56628540153895) (lf 15436144742) (lf 56628540153895) (lf 56628540153895)) (node (lf 8338874188302428700867) (lf 112161863598126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 1022401787874983958) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260681) (lf 720658409925640214) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 7010609507207108591638) (lf 1138823)) (node (lf 3825606697) (lf 1008919575289135182) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821732469624815622) (lf 8486430111093989425198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 1130507970409906202) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552835723) (lf 3211591) (lf 828750298540867616) (lf 112711552835723)) (node (lf 26941189316623) (lf 138546787041308) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027697860) (lf 1144052852273938486) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177933) (lf 16845832248) (lf 16175177933) (lf 16175177933))) (node (node (lf 84022336846697872777953286) (lf 3441009) (lf 107763951239216) (lf 84022336846697872777953286)) (node (lf 11363716799950966136868) (lf 918828887084204062) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1728659) (lf 131956831289446) (lf 1728659) (lf 1728659)) (node (lf 2056439) (lf 7010483400919983849484) (lf 2056439) (lf 2056439))) (node (node (lf 10551816850382935736334) (lf 139647037456414) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 68723570860085) (lf 783720898934194220) (lf 68723570860085) (lf 68723570860085)) (node (lf 139653010899150) (lf 9150621013826612281444) (lf 139653010899150) (lf 139653010899150)) (node (lf 2056315) (lf 90169483231246) (lf 2056315) (lf 2056315)))) (node (node (node (lf 319495) (lf 3162407) (lf 114359276273686) (lf 319495)) (node (lf 3959791659) (lf 1117018059967332359) (lf 3959791659) (lf 3959791659)) (node (lf 7047094345) (lf 12080300084) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803273) (lf 1022425977802244128) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113811198697611) (lf 3260753) (lf 891800693324169248) (lf 113811198697611)) (node (lf 131403519221903) (lf 16912449564) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448463) (lf 8265123232001670463546) (lf 14027448463) (lf 14027448463)) (node (lf 7449927727) (lf 16845881406) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416393367) (lf 3375485) (lf 118759604551736) (lf 12416393367)) (node (lf 34638307680295) (lf 138546787041310) (lf 34638307680295) (lf 34638307680295)) (node (lf 12618104419557713788998) (lf 1080976068271849548) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389566517) (lf 101164465455116) (lf 8389566517) (lf 8389566517))) (node (node (lf 123156108083344) (lf 102263641554998) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150198956) (lf 136350985551916) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709555343520) (lf 1022408384273760268) (lf 123709555343520) (lf 123709555343520)) (node (lf 14020088513050675216444) (lf 104463134605326) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1646727) (lf 3244337) (lf 7010555466210603302938) (lf 1646727)) (node (lf 26941055131661) (lf 138546786844700) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107553867) (lf 9372080995515052818484) (lf 6107553867) (lf 6107553867)) (node (lf 811083) (lf 15235055652) (lf 811083) (lf 811083))) (node (node (lf 5436219409) (lf 3440987) (lf 855774095328395300) (lf 5436219409)) (node (lf 97318524526761) (lf 1117005965339246620) (lf 97318524526761) (lf 97318524526761)) (node (lf 62128917192781) (lf 119860592590926) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 1044959922616074328) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 102264984453258) (lf 125353386082309) (lf 108864402407486) (lf 102264984453258)) (node (lf 136901614280873) (lf 981896874993221662) (lf 136901614280873) (lf 136901614280873)) (node (lf 16711884953) (lf 9372062994310682837068) (lf 16711884953) (lf 16711884953)) (node (lf 8121147447) (lf 118756651761676) (lf 8121147447) (lf 8121147447))) (node (node (lf 99517413499043) (lf 13825531982) (lf 99517413499043) (lf 99517413499043)) (node (lf 139650796044462) (lf 8855473077860397006892) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108474179749) (lf 1022407284896333838) (lf 128108474179749) (lf 128108474179749)) (node (lf 1148555360443678910) (lf 7305604289999667413014) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11476770955) (lf 3359035) (lf 114359544709146) (lf 11476770955)) (node (lf 97318390243469) (lf 1080959575597105180) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140365) (lf 981896874993221686) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056363) (lf 1022425978875985968) (lf 2056363) (lf 2056363))) (node (node (lf 1466515) (lf 3539301) (lf 104464745218086) (lf 1466515)) (node (lf 3557187603) (lf 1117015860944044060) (lf 3557187603) (lf 3557187603)) (node (lf 132505178579145) (lf 126458467762266) (lf 132505178579145) (lf 132505178579145)) (node (lf 974965) (lf 5903633720499123699724) (lf 974965) (lf 974965))) (node (node (lf 85837127663781805736280076) (lf 138547525812252) (lf 972886377337913414) (lf 85837127663781805736280076)) (node (lf 105016045559979) (lf 1080987063388209182) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332555816989) (lf 1117018059967332438) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872496543863466033208) (lf 6936669404126758780942) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88859811120682653817520134) (lf 16644104312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953832472922519257092) (lf 123156980039726) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805189808295) (lf 1022418280549646358) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195149) (lf 90170020102166) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 6789194535126662774806) (lf 155653)) (node (lf 1035920284480454790) (lf 17046757502) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15369543875) (lf 138550143057966) (lf 15369543875) (lf 15369543875)) (node (lf 1908841) (lf 124804636835862) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3522875) (lf 6493992592248802672672) (lf 11476885643)) (node (lf 103915460010125) (lf 1026919677798285340) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827885064449117683724) (lf 1135020364117164086) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389533805) (lf 11811971120) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013756563) (lf 3506535) (lf 118758396592166) (lf 12013756563)) (node (lf 12148170915) (lf 1135032458745249820) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353681) (lf 125359358771296) (lf 132506252353681) (lf 132506252353681)) (node (lf 974931) (lf 675616916093714444) (lf 974931) (lf 974931))) (node (node (lf 34636831121435) (lf 102263641554974) (lf 972891874896052304) (lf 34636831121435)) (node (lf 105015911276715) (lf 1135032458745249822) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332555702301) (lf 1144046255204073558) (lf 53332555702301) (lf 53332555702301)) (node (lf 136905775325369) (lf 84671925010446) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1597579) (lf 3490079) (lf 7674701301061115166742) (lf 1597579)) (node (lf 12416524455) (lf 125353386082390) (lf 12416524455) (lf 12416524455)) (node (lf 1035941177416278150) (lf 8486511175887282241582) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 128108608659657) (lf 1044959918455324698) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112161729912970) (lf 3457357) (lf 8560136014899087638560) (lf 112161729912970)) (node (lf 91277957943850287122169870) (lf 1026922976333217820) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062963875027648652) (lf 123157785346106) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980484301) (lf 1022435875286089788) (lf 16980484301) (lf 16980484301))) (node (node (lf 10201784454) (lf 3424627) (lf 1044931877553274928) (lf 10201784454)) (node (lf 12148170917) (lf 918829986595848222) (lf 12148170917) (lf 12148170917)) (node (lf 1728709) (lf 138554572243056) (lf 1728709) (lf 1728709)) (node (lf 2056403) (lf 7231862344203410636812) (lf 2056403) (lf 2056403))) (node (node (lf 53328528777241) (lf 95666571755566) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570810925) (lf 918828887084285996) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555800609) (lf 9372063007504822370404) (lf 53332555800609) (lf 53332555800609)) (node (lf 2072827) (lf 96766553096206) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1630343) (lf 3309867) (lf 127553416003606) (lf 1630343)) (node (lf 11611234467) (lf 1144050653854679160) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 131953475846196) (lf 15638012103) (lf 15638012103)) (node (lf 9150634525732254580904) (lf 15235022880) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 927837190347636870) (lf 3473751) (lf 8560262115688654241824) (lf 927837190347636870)) (node (lf 7010555477762724118670) (lf 1026932871938015260) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893165199) (lf 113263388508236) (lf 13893165199) (lf 13893165199)) (node (lf 17114734831) (lf 1022435875957178438) (lf 17114734831) (lf 17114734831))) (node (node (lf 12416458905) (lf 3506557) (lf 107764756545596) (lf 12416458905)) (node (lf 93696104730988573316399126) (lf 13825064990) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769431) (lf 8486511192379956658252) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114357) (lf 103363488743436) (lf 16712114357) (lf 16712114357))) (node (node (lf 11476983971) (lf 119855827861558) (lf 11476983971) (lf 11476983971)) (node (lf 34638576148511) (lf 8043699245025388494892) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859779) (lf 1022425976460066828) (lf 1859779) (lf 1859779)) (node (lf 139105000128700) (lf 114358739402766) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1646745) (lf 3473717) (lf 7010609509406131847194) (lf 1646745)) (node (lf 90671650296583557193433100) (lf 918828887084204060) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698520779) (lf 13825065014) (lf 14698520779) (lf 14698520779)) (node (lf 1941731) (lf 1022421580158320678) (lf 1941731) (lf 1941731))) (node (node (lf 10805715085) (lf 3318163) (lf 11006607396) (lf 10805715085)) (node (lf 132503030833321) (lf 136347495612444) (lf 132503030833321) (lf 132503030833321)) (node (lf 101553901350691461298454544) (lf 139651802185806) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507191877809) (lf 1859676) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 981886983751221386) (lf 229383) (lf 118760007204926) (lf 981886983751221386)) (node (lf 1116994424494424216) (lf 1117004865827602462) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 50033349713947) (lf 9298140911126400680014) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986798647) (lf 5903633721598635327502) (lf 7986798647) (lf 7986798647))) (node (node (lf 125906229502117) (lf 14630838362) (lf 125906229502117) (lf 125906229502117)) (node (lf 1597507) (lf 8486313017503677579310) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1022425976594284558) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 6125039690877872898070) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548871) (lf 3162391) (lf 96767089967126) (lf 548871)) (node (lf 2751782949) (lf 1008918475777507404) (lf 2751782949) (lf 2751782949)) (node (lf 15369609413) (lf 8043699246124900122670) (lf 15369609413) (lf 15369609413)) (node (lf 57731273498665) (lf 1022405086678351898) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 42334217805837) (lf 3547567) (lf 6789194540624220913696) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 102258474139676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082885) (lf 1135026961187029046) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 1022420481854636088) (lf 7315693645) (lf 7315693645))) (node (node (lf 1482899) (lf 3391851) (lf 101166881374256) (lf 1482899)) (node (lf 837768498751226002) (lf 1117024657037197340) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8855446076609906966672) (lf 138553498501216) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 679987) (lf 7010456379322219577356) (lf 679987) (lf 679987))) (node (node (lf 17044242358287) (lf 112159246352414) (lf 13959397456) (lf 17044242358287)) (node (lf 9224227824150620029082) (lf 1144040757645852702) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101288655) (lf 8855473103149164445786) (lf 15101288655) (lf 15101288655)) (node (lf 136904835801273) (lf 6936696425724523053070) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 873787397950750854) (lf 3244321) (lf 104463671476246) (lf 873787397950750854)) (node (lf 15637749925) (lf 139647037456470) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 9298194936729743179822) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404841) (lf 1022408385615937568) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43433863553039) (lf 3408207) (lf 855771896305139744) (lf 43433863553039)) (node (lf 105015240155307) (lf 704540) (lf 105015240155307) (lf 105015240155307)) (node (lf 12322920481182758551566) (lf 136351925076026) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 12617277500) (lf 1957999) (lf 1957999))) (node (node (lf 3825410071) (lf 3408249) (lf 103366441533496) (lf 3825410071)) (node (lf 134702591025317) (lf 12080021534) (lf 134702591025317) (lf 134702591025317)) (node (lf 2007237) (lf 139654889193596) (lf 2007237) (lf 2007237)) (node (lf 1728691) (lf 6936768482219049484300) (lf 1728691) (lf 1728691))) (node (node (lf 10625756950164884619280) (lf 95666572017710) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 103916399665325) (lf 113261241024556) (lf 103916399665325) (lf 103916399665325)) (node (lf 1585320401323098144) (lf 9372063008604333998182) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 2072701) (lf 7010609502809062080526) (lf 2072701) (lf 2072701)))) (node (node (node (lf 204817) (lf 3522861) (lf 7010483408616565243930) (lf 204817)) (node (lf 12550791339) (lf 113254932398108) (lf 12550791339) (lf 12550791339)) (node (lf 14564335817) (lf 8855364995867386429492) (lf 14564335817) (lf 14564335817)) (node (lf 893027) (lf 1022418281489170468) (lf 893027) (lf 893027))) (node (node (lf 3288473615) (lf 3211609) (lf 127554087092256) (lf 3288473615)) (node (lf 8781505959783715618958) (lf 1144026463994478620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523156041) (lf 125358016593996) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 16845946950) (lf 16040911055) (lf 16040911055))) (node (node (lf 32437673631771) (lf 3408255) (lf 114361826410556) (lf 32437673631771)) (node (lf 66524279136309) (lf 15301640222) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691792317210438467608) (lf 8486529206778466173004) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2007269) (lf 107761535320076) (lf 2007269) (lf 2007269))) (node (node (lf 29140078338083) (lf 138547525812278) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823216705567) (lf 9298077842039919706156) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731139018789) (lf 1044959917515800588) (lf 57731139018789) (lf 57731139018789)) (node (lf 14093884496544902529086) (lf 9530212366) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1006739467) (lf 3473719) (lf 846761398515499034) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 1135001672419213340) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893197963) (lf 15301640246) (lf 13893197963) (lf 13893197963)) (node (lf 1958115) (lf 1022435873809694758) (lf 1958115) (lf 1958115))) (node (node (lf 14027071633) (lf 3490145) (lf 7674674288259443916838) (lf 14027071633)) (node (lf 1080961229026328720) (lf 1035947767908483100) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 114912858316945) (lf 15435874390) (lf 114912858316945) (lf 114912858316945)) (node (lf 132506789224625) (lf 5903597691702104670220) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 51129237069837) (lf 9060401180) (lf 891820484533469252) (lf 51129237069837)) (node (lf 34638710399003) (lf 1135020364117164062) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584816600607743361050) (lf 8855473096552094679118) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783975) (lf 7010438366023221690382) (lf 17114783975) (lf 17114783975))) (node (node (lf 1026919682631049378) (lf 15301640197) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13624729795) (lf 1026916379263418414) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 1044959917650018318) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178761) (lf 7010483406417541988374) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3326231) (lf 7969822184643240591382) (lf 286739)) (node (lf 3288670245) (lf 1135019265344110668) (lf 3288670245) (lf 3288670245)) (node (lf 56630687948871) (lf 927837186521940014) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227497) (lf 1022418280818081818) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81000834017453136196747268) (lf 3260741) (lf 792721501521838112) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 125351036895260) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1117019159478976566) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 101161714286648) (lf 7315497005) (lf 7315497005))) (node (node (lf 47830836387863) (lf 3285391) (lf 104465416306736) (lf 47830836387863)) (node (lf 93091568025198314593337380) (lf 1144050653250650140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107619411) (lf 136354743648356) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 84671790792716) (lf 2007267) (lf 2007267))) (node (node (lf 10551816850933027127318) (lf 125353386082334) (lf 15570108508) (lf 10551816850933027127318)) (node (lf 1548349) (lf 95669054717996) (lf 1548349) (lf 1548349)) (node (lf 139653010899150) (lf 9371972933313251541088) (lf 139653010899150) (lf 139653010899150)) (node (lf 9187586568371679461560) (lf 720654011879129102) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1105927) (lf 3195173) (lf 8560181045397803286550) (lf 1105927)) (node (lf 1400875) (lf 1035951068658057312) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 8855274923874838855732) (lf 5973286981) (lf 5973286981)) (node (lf 132506789388457) (lf 1022421579755667488) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 81605370723237347941498886) (lf 3178833) (lf 7674728328156437577760) (lf 81605370723237347941498886)) (node (lf 131403519221927) (lf 15435874332) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448519) (lf 9298077849736501100602) (lf 14027448519) (lf 14027448519)) (node (lf 7584210991) (lf 1022431477373730878) (lf 7584210991) (lf 7584210991))) (node (node (lf 5973155865) (lf 3539321) (lf 107764488110136) (lf 5973155865)) (node (lf 34638441930791) (lf 5771804702) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 9150512914241415659596) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131109) (lf 792710506405560332) (lf 8121131109) (lf 8121131109))) (node (node (lf 15033704600) (lf 12080021511) (lf 15033704600) (lf 15033704600)) (node (lf 103916332548268) (lf 125355869110316) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101272225) (lf 1022401787203895308) (lf 15101272225) (lf 15101272225)) (node (lf 68726792364093) (lf 7674701296663068655630) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1187975) (lf 3522863) (lf 8560009910810986151962) (lf 1187975)) (node (lf 6862972516324592599178) (lf 125351036698652) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302231115) (lf 8855473082258443518004) (lf 5302231115) (lf 5302231115)) (node (lf 909411) (lf 1022435873675477028) (lf 909411) (lf 909411))) (node (node (lf 5435957261) (lf 3342681) (lf 828752497564123172) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 1026933971449659420) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192783) (lf 138552156323916) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 15235416144) (lf 16040714415) (lf 16040714415))) (node (node (lf 85232590831888008332066826) (lf 3539327) (lf 12617220156) (lf 85232590831888008332066826)) (node (lf 94300641405253634983526424) (lf 16912449566) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16711950553) (lf 9150621000632472748108) (lf 16711950553) (lf 16711950553)) (node (lf 8523817079) (lf 936825694481678348) (lf 8523817079) (lf 8523817079))) (node (node (lf 88253503491431971867082756) (lf 13690830853) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216607263) (lf 8855419034664868462636) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598678076771388835266596) (lf 1022399588314824718) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 17114783983) (lf 6789095455934860443670) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1812062219) (lf 3227961) (lf 8560145018799807512602) (lf 1812062219)) (node (lf 95119232770189) (lf 1008901980485435420) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 16912449590) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 16845684774) (lf 1859787) (lf 1859787))) (node (node (lf 1812127763) (lf 3424613) (lf 103365233573926) (lf 1812127763)) (node (lf 3691421747) (lf 1026943867054456860) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573265) (lf 17046683734) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367919390896) (lf 639588119074684940) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 51131384602653) (lf 126452897726492) (lf 13154091076) (lf 51131384602653)) (node (lf 94905178115550791936065562) (lf 1008926169741606942) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126020317460381850) (lf 1135026961187029078) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 66527500640313) (lf 82472901722126) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 56628540203047) (lf 16107044869) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 113261375242286) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 1022405086409916438) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293449) (lf 8560009908611962896406) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 7674692293861860409366) (lf 1204359)) (node (lf 7046832169) (lf 1026933973798649934) (lf 7046832169) (lf 7046832169)) (node (lf 127007486173379) (lf 9298086850338686091310) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642281) (lf 1022425977399590938) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552868493) (lf 3260743) (lf 101165807632416) (lf 112711552868493)) (node (lf 34637904994319) (lf 139646432886812) (lf 34637904994319) (lf 34637904994319)) (node (lf 936861435992506508) (lf 112162668904506) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175177901) (lf 1022421581634715708) (lf 16175177901) (lf 16175177901))) (node (node (lf 84023517438318590189256710) (lf 3457393) (lf 108863462883376) (lf 84023517438318590189256710)) (node (lf 103916265447603) (lf 927836086473162782) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698569923) (lf 136354877866086) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 7674566187574735667212) (lf 2023651) (lf 2023651))) (node (node (lf 1318945) (lf 11543085061) (lf 1318945) (lf 1318945)) (node (lf 33539064438813) (lf 98967589650476) (lf 33539064438813) (lf 33539064438813)) (node (lf 17047486670) (lf 9298194966416557129828) (lf 17047486670) (lf 17047486670)) (node (lf 1024123) (lf 747675609643401230) (lf 1024123) (lf 1024123)))) (node (node (node (lf 581639) (lf 3211559) (lf 8560262110191096102934) (lf 581639)) (node (lf 3020251147) (lf 1135032459483644004) (lf 3020251147) (lf 3020251147)) (node (lf 7047159881) (lf 119858847760436) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803241) (lf 1022431475360464928) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 783705509597364358) (lf 3293521) (lf 108862389141536) (lf 783705509597364358)) (node (lf 105015105904783) (lf 17046683676) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967695) (lf 8855446063959214129210) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735119) (lf 1022431477776384068) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563877015) (lf 3391869) (lf 12348784696) (lf 14563877015)) (node (lf 34638307581975) (lf 12482723870) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713788950) (lf 8265123241897275113548) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7852564533) (lf 7010609501709550452748) (lf 7852564533) (lf 7852564533))) (node (node (lf 2617548835) (lf 1105974) (lf 2617548835) (lf 2617548835)) (node (lf 1135011022429913260) (lf 138550008840236) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 1022413881831981068) (lf 827491) (lf 827491)) (node (lf 14020088513050138345532) (lf 882783598464761870) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1253521) (lf 3260721) (lf 7674638252865355120666) (lf 1253521)) (node (lf 33538393350181) (lf 139646432690204) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521091) (lf 12482723894) (lf 6107521091) (lf 6107521091)) (node (lf 811051) (lf 1022413883576811558) (lf 811051) (lf 811051))) (node (node (lf 9731956877) (lf 3473755) (lf 104464611000356) (lf 9731956877)) (node (lf 97318524526737) (lf 1135020364117164060) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750395921) (lf 123159127523406) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488510992432) (lf 15235481688) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 119857170497674) (lf 126452897726469) (lf 7969930293024530235454) (lf 119857170497674)) (node (lf 136901614280857) (lf 1008918473160097822) (lf 136901614280857) (lf 136901614280857)) (node (lf 136904298930329) (lf 9372081008709192351820) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523800679) (lf 1044912086343974924) (lf 8523800679) (lf 8523800679))) (node (node (lf 125905692565667) (lf 704517) (lf 125905692565667) (lf 125905692565667)) (node (lf 17047216314) (lf 9298239971626505338924) (lf 17047216314) (lf 17047216314)) (node (lf 9003074085041039229124) (lf 1022408384407977998) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162371) (lf 7674539171474529533974) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13624254603) (lf 3391803) (lf 118757591285786) (lf 13624254603)) (node (lf 130304007577765) (lf 98959670804508) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458639373) (lf 1008918473160097846) (lf 51132458639373) (lf 51132458639373)) (node (lf 1663147) (lf 1022431476434206768) (lf 1663147) (lf 1663147))) (node (node (lf 1728659) (lf 3359079) (lf 882796792604295206) (lf 1728659)) (node (lf 3959873587) (lf 1135030259721961500) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353741) (lf 131956025983066) (lf 132506252353741) (lf 132506252353741)) (node (lf 958563) (lf 6936651388628737638412) (lf 958563) (lf 958563))) (node (node (lf 10478164998020038606860) (lf 94567060045854) (lf 8560262136579375169606) (lf 10478164998020038606860)) (node (lf 105016045559963) (lf 1135030259721961502) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605901) (lf 1080990361923141718) (lf 68725718605901) (lf 68725718605901)) (node (lf 113643491687329514818043960) (lf 7010456380421731205134) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 127005338443943) (lf 16912449541) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940559313576148996) (lf 125356003328046) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394310) (lf 1022420479572934678) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244301) (lf 7010510428015306260502) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3211535) (lf 6936768487716607623190) (lf 286725)) (node (lf 1035923583082487942) (lf 927853682484691020) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758963909) (lf 139649654702126) (lf 13758963909) (lf 13758963909)) (node (lf 62129454243941) (lf 1044959918186889238) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624369291) (lf 3277117) (lf 6789140497428692369440) (lf 13624369291)) (node (lf 130304812884109) (lf 1035926877187244060) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 126450683002934) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194637) (lf 15235153968) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161240211) (lf 3539303) (lf 1044926379995136038) (lf 14161240211)) (node (lf 12148170899) (lf 1080990361923141660) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966728) (lf 126458870415456) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974899) (lf 82472767504396) (lf 974899) (lf 974899))) (node (node (lf 18144022421519) (lf 245765) (lf 8560262142076933308496) (lf 18144022421519)) (node (lf 105015911276699) (lf 1080990361923141662) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725987057693) (lf 8412724223781565628506) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905641238745) (lf 6125039686479826386958) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1335443) (lf 3522847) (lf 7969849206241004863510) (lf 1335443)) (node (lf 15637749927) (lf 126452897726550) (lf 15637749927) (lf 15637749927)) (node (lf 1035941177349128326) (lf 8855446057362144362542) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608659625) (lf 15234973722) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 112161729937549) (lf 3490125) (lf 103364830920736) (lf 112161729937549)) (node (lf 91277957943850287122137102) (lf 1080966172666970140) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 125356808634426) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 124807186972732) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134634630) (lf 3506547) (lf 11811913776) (lf 10134634630)) (node (lf 103916265447589) (lf 1008901980485435422) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443449541) (lf 139654083887216) (lf 16443449541) (lf 16443449541)) (node (lf 2056371) (lf 738667310877016076) (lf 2056371) (lf 2056371))) (node (node (lf 53328528777233) (lf 11677319173) (lf 53328528777233) (lf 53328528777233)) (node (lf 68723570810909) (lf 102266124582956) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555735073) (lf 9298240003512342544486) (lf 53332555735073) (lf 53332555735073)) (node (lf 2089211) (lf 6936804512115580141582) (lf 2089211) (lf 2089211)))) (node (node (node (lf 139271) (lf 3375405) (lf 6125039693076896153626) (lf 139271)) (node (lf 12550774955) (lf 3624124444) (lf 12550774955) (lf 12550774955)) (node (lf 14027399365) (lf 136351522422836) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052579047833768) (lf 16845635616) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1187857) (lf 3490135) (lf 118757993938976) (lf 1187857)) (node (lf 8781505959783715651750) (lf 1035940071326973980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714383) (lf 13690912844) (lf 16040714383) (lf 16040714383)) (node (lf 16175194319) (lf 124807858061382) (lf 16175194319) (lf 16175194319))) (node (node (lf 14563942553) (lf 3539325) (lf 891816086486958140) (lf 14563942553)) (node (lf 1515577) (lf 704542) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 8855446073854818779212) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980549861) (lf 855760901188861964) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013854883) (lf 123154362794038) (lf 12013854883) (lf 12013854883)) (node (lf 69823216705591) (lf 8265060173910305767468) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859747) (lf 1022431474018287628) (lf 1859747) (lf 1859747)) (node (lf 139105000063164) (lf 972855591012335630) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1646761) (lf 3522869) (lf 7305757414586021543962) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 1035922479140667420) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 704566) (lf 13758980235) (lf 13758980235)) (node (lf 2056429) (lf 1130507971215212582) (lf 2056429) (lf 2056429))) (node (node (lf 11879456909) (lf 3375457) (lf 127554355527716) (lf 11879456909)) (node (lf 132503030833297) (lf 138546787303452) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901350691461164236816) (lf 14630469718) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057856721) (lf 2056284) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 18143888236557) (lf 1105948) (lf 1044939574134669374) (lf 18143888236557)) (node (lf 136351858360472) (lf 1135019264605519902) (lf 136351858360472) (lf 136351858360472)) (node (lf 12765696388745191374922) (lf 8412724217184495861838) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 7986667575) (lf 6493929531958414721038) (lf 7986667575) (lf 7986667575))) (node (node (lf 810742502202319010) (lf 15033171973) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 4765294659) (lf 11677384750) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 1022431474152505358) (lf 57731273252903) (lf 57731273252903)) (node (lf 3514795) (lf 6493974572352735019030) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3227927) (lf 6936804516513626652694) (lf 155659)) (node (lf 3288670247) (lf 1026932874287022156) (lf 3288670247) (lf 3288670247)) (node (lf 1026932878649893058) (lf 8265060175009817395246) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66528037642343) (lf 1022407285701640218) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 80999653353768227677749252) (lf 3178821) (lf 6936768493214165762080) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 442396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 1035951066443415606) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 1130506872911527992) (lf 7315693613) (lf 7315693613))) (node (node (lf 1482905) (lf 3457387) (lf 846773493143404592) (lf 1482905)) (node (lf 1482805) (lf 1135039055815114780) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906933904) (lf 139653010145376) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 111830139851395718072385586) (lf 7969687071156861091852) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 34636696870935) (lf 113258757996574) (lf 127557308317776) (lf 34636696870935)) (node (lf 9224227824150619963546) (lf 1135039055815114782) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114603739) (lf 8486529217773582450784) (lf 17114603739) (lf 17114603739)) (node (lf 1121531563521933528) (lf 7010483402019495477262) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 106501) (lf 3277089) (lf 7674728322658879438870) (lf 106501)) (node (lf 12416589993) (lf 1026940570868416602) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 9298239972726016966702) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915945) (lf 1022413883174158368) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 43433863667727) (lf 3440975) (lf 8560145022098342395936) (lf 43433863667727)) (node (lf 97318524510351) (lf 14630469660) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920480632667160590) (lf 138550948364346) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584211047) (lf 15235252284) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972893719) (lf 3424633) (lf 7674701319752812838968) (lf 5972893719)) (node (lf 12685058213) (lf 442398) (lf 12685058213) (lf 12685058213)) (node (lf 134154915823812) (lf 927853679196356684) (lf 134154915823812) (lf 134154915823812)) (node (lf 9224480056518695862450) (lf 7010555458514021908492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10625756950164750401552) (lf 1008901983103090734) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 139100906021045) (lf 11543429164) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401323032608) (lf 9372081032898448162936) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 68727329366109) (lf 7674692289463813898254) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 335889) (lf 3359023) (lf 7305631313796454940698) (lf 335889)) (node (lf 11745452171) (lf 5771608092) (lf 11745452171) (lf 11745452171)) (node (lf 15638077641) (lf 1080962874132316212) (lf 15638077641) (lf 15638077641)) (node (lf 1007725) (lf 1022420480512458788) (lf 1007725) (lf 1007725))) (node (node (lf 5435957263) (lf 3227993) (lf 747687704271306788) (lf 5435957263)) (node (lf 8781505959233624260750) (lf 113255469662236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 126457528238156) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911023) (lf 1022435876628267088) (lf 16040911023) (lf 16040911023))) (node (node (lf 50029859676187) (lf 3441023) (lf 972880879779774524) (lf 50029859676187)) (node (lf 66524279136297) (lf 15435874334) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900403601495359512) (lf 8855464088253328293964) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16443547829) (lf 7969885229540465754124) (lf 16443547829) (lf 16443547829))) (node (node (lf 55528357404707) (lf 139647037456438) (lf 55528357404707) (lf 55528357404707)) (node (lf 34638307647519) (lf 927836087010312236) (lf 34638307647519) (lf 34638307647519)) (node (lf 107598678076773038304280644) (lf 9396051980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 1720444884832141374) (lf 127552879132686) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1812045835) (lf 3522871) (lf 103364428267546) (lf 1812045835)) (node (lf 97318390292645) (lf 1144008871808172060) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 15435874358) (lf 14698504387) (lf 14698504387)) (node (lf 2056431) (lf 124805710577702) (lf 2056431) (lf 2056431))) (node (node (lf 14027202705) (lf 3514795) (lf 828753597075750950) (lf 14027202705)) (node (lf 1080961229026295952) (lf 1080983764853276700) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085573321) (lf 16107044950) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085498367919587536) (lf 6493893502061884063756) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 51131384569883) (lf 123154362794012) (lf 108864805060676) (lf 51131384569883)) (node (lf 94905178124558541550665770) (lf 1144027563506122782) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388194831515674) (lf 9298239990318203011150) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 139654621749478) (lf 7305586271203111387150) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1026919682631073957) (lf 15301927012) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14161600707) (lf 1135002771930923054) (lf 14161600707) (lf 14161600707)) (node (lf 135805726957799) (lf 15234875406) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211529) (lf 7305631311597431685142) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548883) (lf 3162395) (lf 828744800982728726) (lf 548883)) (node (lf 3825541157) (lf 1144026464598868044) (lf 3825541157) (lf 3825541157)) (node (lf 98530627489893313900199942) (lf 8265069182209072152622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 1022420479841370138) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017453136398098436) (lf 3293509) (lf 96767761055776) (lf 81000834017453136398098436)) (node (lf 26941189349415) (lf 131948911968284) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323533) (lf 1135043453861691446) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 124806918537272) (lf 16175177957) (lf 16175177957))) (node (node (lf 47830836371475) (lf 3375473) (lf 7674728336952530599984) (lf 47830836371475)) (node (lf 11363716799950966136882) (lf 1144052852273938460) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794259) (lf 138553766936676) (lf 1794259) (lf 1794259)) (node (lf 2007251) (lf 6493974566855176880140) (lf 2007251) (lf 2007251))) (node (node (lf 10551816850933027127310) (lf 126452897726494) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 33539064504365) (lf 7527055302971760164908) (lf 33539064504365) (lf 33539064504365)) (node (lf 15034171598) (lf 8855473106447699329120) (lf 15034171598) (lf 15034171598)) (node (lf 1121531562716496056) (lf 8560009904213916385294) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 122887) (lf 3309861) (lf 108861718052886) (lf 122887)) (node (lf 3154485291) (lf 1144037459715145824) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 112162266251316) (lf 7047028805) (lf 7047028805)) (node (lf 136904835899593) (lf 1130507970812559392) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 96216999387275) (lf 3211601) (lf 107762877497376) (lf 96216999387275)) (node (lf 105015240155279) (lf 16107044892) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858267791) (lf 8855364999165921312826) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735143) (lf 1044959920871243838) (lf 8523735143) (lf 8523735143))) (node (node (lf 1253527) (lf 3187075) (lf 891813887463702584) (lf 1253527)) (node (lf 34638441930775) (lf 123151745204254) (lf 34638441930775) (lf 34638441930775)) (node (lf 65426915254295) (lf 9298086866831360507980) (lf 65426915254295) (lf 65426915254295)) (node (lf 8121131061) (lf 96766418878476) (lf 8121131061) (lf 8121131061))) (node (node (lf 15033704592) (lf 12080701492) (lf 15033704592) (lf 15033704592)) (node (lf 1135011022429913260) (lf 126455380754476) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101206689) (lf 1022405085738827788) (lf 15101206689) (lf 15101206689)) (node (lf 14020088513050675347548) (lf 7969849201842958352398) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1253511) (lf 3178801) (lf 87971265249306) (lf 1253511)) (node (lf 1417261) (lf 126450682544156) (lf 1417261) (lf 1417261)) (node (lf 5167996995) (lf 9371981916323250487348) (lf 5167996995) (lf 5167996995)) (node (lf 909387) (lf 124805576359972) (lf 909387) (lf 909387))) (node (node (lf 3288604689) (lf 3359067) (lf 846766896073637924) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 1035941170838618140) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53331750412305) (lf 139651667968076) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 16846028880) (lf 1974385) (lf 1974385))) (node (node (lf 120409073868947) (lf 9060139013) (lf 127555966140476) (lf 120409073868947)) (node (lf 11511308765289750265880) (lf 17046683678) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101272217) (lf 9298194953222417596492) (lf 15101272217) (lf 15101272217)) (node (lf 8121147495) (lf 114358605185036) (lf 8121147495) (lf 8121147495))) (node (node (lf 88255274378863047984037892) (lf 13691314252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866543) (lf 9298140892434703007788) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307766132933) (lf 1022401787338113038) (lf 130307766132933) (lf 130307766132933)) (node (lf 17114783935) (lf 6936669408524805292054) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 9597722763) (lf 3277113) (lf 104463939911706) (lf 9597722763)) (node (lf 103915460059277) (lf 1026916379263352860) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132727140421) (lf 17046683702) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859755) (lf 1022418282294476848) (lf 1859755) (lf 1859755))) (node (node (lf 1237139) (lf 3457381) (lf 7674701309857208188966) (lf 1237139)) (node (lf 3959857203) (lf 1035951066443415580) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595473) (lf 123159932829786) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367650955440) (lf 78074720927756) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 51131384569869) (lf 136347495137285) (lf 936857580318883910) (lf 51131384569869)) (node (lf 94905178124557991190806554) (lf 1080983764853276702) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555817037) (lf 1080987063388209238) (lf 53332555817037) (lf 53332555817037)) (node (lf 13872496543863466164312) (lf 5903651735997144842254) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88858040197222780681601030) (lf 16107233392) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55530505150531) (lf 11677646894) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805324288167) (lf 1022407285433204758) (lf 135805324288167) (lf 135805324288167)) (node (lf 3326217) (lf 87970996813846) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 846759199492243478) (lf 1597575)) (node (lf 7046897705) (lf 1144027564110495822) (lf 7046897705) (lf 7046897705)) (node (lf 927851487757353094) (lf 1135002771931185198) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 108807751456828358694338600) (lf 1022431474957811738) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 94567664820362) (lf 3342663) (lf 7010609512704666730528) (lf 94567664820362)) (node (lf 34637770743823) (lf 12482723868) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707800064226900869260) (lf 113262180548666) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 1022424880169648188) (lf 16980484325) (lf 16980484325))) (node (node (lf 84023517546404981246148614) (lf 3482023) (lf 936845485690978352) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 94563771711518) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569875) (lf 138553901154406) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 720652912367501324) (lf 2023635) (lf 2023635))) (node (node (lf 18144022470681) (lf 11543830572) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570860077) (lf 8855247897879028072492) (lf 68723570860077) (lf 68723570860077)) (node (lf 17047437518) (lf 9371981942711529554020) (lf 17047437518) (lf 17047437518)) (node (lf 1040507) (lf 91268994875406) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1171591) (lf 3227943) (lf 118757322850326) (lf 1171591)) (node (lf 3959808043) (lf 1135033558995271782) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 123157382692916) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579048063176) (lf 1022435873407041568) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 927820697673220230) (lf 3342673) (lf 936836689597956128) (lf 927820697673220230)) (node (lf 105015105872015) (lf 927853678659469340) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893198023) (lf 9371954898024021098554) (lf 13893198023) (lf 13893198023)) (node (lf 8523735087) (lf 1044959921273897028) (lf 8523735087) (lf 8523735087))) (node (node (lf 1319065) (lf 3416479) (lf 855787289467928636) (lf 1319065)) (node (lf 93696104730989123407855654) (lf 1008908577555300382) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419007622332438) (lf 8412697194487219961932) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980582645) (lf 7674692288364302270476) (lf 16980582645) (lf 16980582645))) (node (node (lf 11208532131) (lf 112159246352438) (lf 11208532131) (lf 11208532131)) (node (lf 138551150149804) (lf 139649520484396) (lf 138551150149804) (lf 138551150149804)) (node (lf 843875) (lf 1022418279878557708) (lf 843875) (lf 843875)) (node (lf 114852565098911132447113276) (lf 107761669537806) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1384593) (lf 3309873) (lf 96767358402586) (lf 1384593)) (node (lf 26941055082509) (lf 94561624227868) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521035) (lf 1008908577555300406) (lf 6107521035) (lf 6107521035)) (node (lf 614443) (lf 1022418281623388198) (lf 614443) (lf 614443))) (node (node (lf 10805715087) (lf 3490139) (lf 891802892347424804) (lf 10805715087)) (node (lf 132503030849709) (lf 125351037157404) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418129) (lf 131955220676686) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510795824) (lf 16846094424) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 119859250946194) (lf 131950455947269) (lf 936853182272372798) (lf 119859250946194)) (node (lf 101716906541208) (lf 1026932871938015262) (lf 101716906541208) (lf 101716906541208)) (node (lf 1117015867454455960) (lf 1080977167783477326) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8523800663) (lf 9395994636) (lf 8523800663) (lf 8523800663))) (node (node (lf 125906229436579) (lf 1106006) (lf 125906229436579) (lf 125906229436579)) (node (lf 139650796044462) (lf 9372080991117006307372) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074085041039229092) (lf 1022413881966198798) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195139) (lf 693636812161368086) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10403045515) (lf 3440955) (lf 1044919782925369370) (lf 10403045515)) (node (lf 103915728511117) (lf 837768490630152220) (lf 103915728511117) (lf 103915728511117)) (node (lf 59929625468941) (lf 1035940071326974006) (lf 59929625468941) (lf 59929625468941)) (node (lf 9224444023323630321834) (lf 1022435874480783408) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403111059) (lf 3408231) (lf 108862791794726) (lf 10403111059)) (node (lf 3959840803) (lf 1035953265466703900) (lf 3959840803) (lf 3959840803)) (node (lf 123709085556881) (lf 136354072559706) (lf 123709085556881) (lf 123709085556881)) (node (lf 958547) (lf 7010438364923710062604) (lf 958547) (lf 958547))) (node (node (lf 10478164998020239958028) (lf 95666571690014) (lf 118760544075846) (lf 10478164998020239958028)) (node (lf 103916399648939) (lf 1144037459110920222) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398229021) (lf 1117019159478976598) (lf 51133398229021) (lf 51133398229021)) (node (lf 13872496543862660726840) (lf 7305604285601620901902) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 127005338427555) (lf 16912539772) (lf 127005338427555) (lf 127005338427555)) (node (lf 11953940561512800755716) (lf 126455514972206) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870068535266394278) (lf 1022425977131155478) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260685) (lf 7674593214670058078230) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 548869) (lf 3244303) (lf 7010555464011580047382) (lf 548869)) (node (lf 1035923583015338118) (lf 112159246434380) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840344261) (lf 7600977388355065577518) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 15234940950) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7453250302387237781643) (lf 3309885) (lf 90170691190816) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 1080962874132037660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 136347495612470) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194605) (lf 11812167728) (lf 7584194605) (lf 7584194605))) (node (node (lf 12147957907) (lf 3309929) (lf 11140825126) (lf 12147957907)) (node (lf 12550824099) (lf 1117019159478976540) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 131956428636256) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811091) (lf 6789095450437302304780) (lf 811091) (lf 811091))) (node (node (lf 34636831121431) (lf 245767) (lf 118761215164496) (lf 34636831121431)) (node (lf 105015911211163) (lf 1117019159478976542) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725718491165) (lf 9298167939321234718810) (lf 68725718491165) (lf 68725718491165)) (node (lf 136905641238713) (lf 6493974567954688507918) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1597587) (lf 3178785) (lf 855766398747000854) (lf 1597587)) (node (lf 11879653541) (lf 131950455947350) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 9298167915131978907694) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 16845586458) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1171471) (lf 3539277) (lf 7674701306558673305632) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 13690830876) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 126456320278586) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906480301) (lf 1044959920737026108) (lf 15906480301) (lf 15906480301))) (node (node (lf 1253401) (lf 3252619) (lf 127555160834096) (lf 1253401)) (node (lf 12685090997) (lf 1080959575597105182) (lf 12685090997) (lf 12685090997)) (node (lf 1777861) (lf 138555109113976) (lf 1777861) (lf 1777861)) (node (lf 1859795) (lf 90169349013516) (lf 1859795) (lf 1859795))) (node (node (lf 10625473221738958618640) (lf 11677319175) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570745373) (lf 8855274919476792344620) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332287299617) (lf 9372026979807314968678) (lf 53332287299617) (lf 53332287299617)) (node (lf 2056411) (lf 828740402936217614) (lf 2056411) (lf 2056411)))) (node (node (node (lf 204805) (lf 3440941) (lf 6789122479731647971354) (lf 204805)) (node (lf 11611234443) (lf 245788) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 138550545711156) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052578913616040) (lf 1022408385884373028) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1140973581) (lf 3539287) (lf 1044923081460252704) (lf 1140973581)) (node (lf 8781442908838841073806) (lf 1080976068271767580) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781587041621250719886) (lf 119860458373196) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194287) (lf 1044959921408114758) (lf 16175194287) (lf 16175194287))) (node (node (lf 14564139161) (lf 3359103) (lf 108864268189756) (lf 14564139161)) (node (lf 31339772813353) (lf 14630469662) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882073) (lf 9298167931624653324364) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072821) (lf 104463000387596) (lf 2072821) (lf 2072821))) (node (node (lf 8338730055520019054755) (lf 126452897726518) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 34638576082975) (lf 8486421102795223040044) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876069) (lf 1022435872064864268) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 118756785979406) (lf 2089087) (lf 2089087)))) (node (node (node (lf 900812294652559494) (lf 3408183) (lf 7674692296060883664922) (lf 900812294652559494)) (node (lf 90673421238059478307651596) (lf 1080958476085461020) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198019) (lf 14630469686) (lf 13893198019) (lf 13893198019)) (node (lf 1941707) (lf 1022425978204897318) (lf 1941707) (lf 1941707))) (node (node (lf 14026940557) (lf 3408225) (lf 792724800056721446) (lf 14026940557)) (node (lf 797232803100295312) (lf 139646433148956) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085573325) (lf 15033172054) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057856689) (lf 15571116136) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 33537319477275) (lf 112159246352412) (lf 12751437886) (lf 33537319477275)) (node (lf 1116994424494424216) (lf 1144026463994478622) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12765696388745191374874) (lf 8486511193479468286030) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17114800375) (lf 6789077437138304417806) (lf 17114800375) (lf 17114800375))) (node (node (lf 1026915284316102818) (lf 15033171975) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13356277955) (lf 981880382318624814) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 1022435872199081998) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 6789122477532624715798) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3277079) (lf 7010591492808599076886) (lf 286731)) (node (lf 3825541159) (lf 1035940073541779532) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 8486421103894734667822) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 1022408385213284378) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81000833945388945089052676) (lf 3195205) (lf 7010555469509138186272) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 112155286749212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1144037459110920246) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501005) (lf 1022431476971077688) (lf 8389501005) (lf 8389501005))) (node (node (lf 12080840850) (lf 3506539) (lf 103365904662576) (lf 12080840850)) (node (lf 33538930286629) (lf 1144046255204073500) (lf 33538930286629) (lf 33538930286629)) (node (lf 8855446076609772716176) (lf 126459138850916) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023669) (lf 693631314603229196) (lf 2023669) (lf 2023669))) (node (node (lf 34636696870927) (lf 9060401182) (lf 1044953867785830488) (lf 34636696870927)) (node (lf 9224218816401005428890) (lf 1144046255204073502) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114603727) (lf 8855464099248444571744) (lf 17114603727) (lf 17114603727)) (node (lf 1121531563521933496) (lf 7305631307199385174030) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 303109) (lf 3326241) (lf 107762206408726) (lf 303109)) (node (lf 15637815465) (lf 1035947770123173978) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 12080037940) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803301) (lf 1022418281220735008) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81604190059559036492267526) (lf 3457359) (lf 104464342564896) (lf 81604190059559036492267526)) (node (lf 105015240155303) (lf 15033171996) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448523) (lf 139650460008506) (lf 14027448523) (lf 14027448523)) (node (lf 8523751535) (lf 12617474108) (lf 8523751535) (lf 8523751535))) (node (node (lf 3825475609) (lf 3449251) (lf 855785090444673080) (lf 3825475609)) (node (lf 9002857885867424759972) (lf 112155286749214) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 8043708269816829296716) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007157) (lf 7231916387398939181068) (lf 2007157) (lf 2007157))) (node (node (lf 10805772432) (lf 1144009971924451374) (lf 10805772432) (lf 10805772432)) (node (lf 139100906021037) (lf 119858310889516) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585320401054597152) (lf 1022395190134030348) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 68727329366077) (lf 846754801445732366) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 598033) (lf 3440943) (lf 7674566195271317061658) (lf 598033)) (node (lf 12550758563) (lf 119852807471132) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 8855419039062914973748) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 1022425978070679588) (lf 893003) (lf 893003))) (node (node (lf 2214731789) (lf 3277145) (lf 792723700545093668) (lf 2214731789)) (node (lf 1450033) (lf 981897974504865820) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 131955086458956) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718415) (lf 124808529150032) (lf 17114718415) (lf 17114718415))) (node (node (lf 50031738724379) (lf 3473791) (lf 118759872987196) (lf 50031738724379)) (node (lf 66524279136281) (lf 16107044894) (lf 66524279136281) (lf 66524279136281)) (node (lf 12691900407449987383320) (lf 9150611993433217990732) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2007221) (lf 891789698207891468) (lf 2007221) (lf 2007221))) (node (node (lf 55528357437477) (lf 12482723845) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823216672815) (lf 8855364991469339918380) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280612) (lf 15234859020) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1720444884832075838) (lf 5903651740395191353366) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 2885787659) (lf 3178809) (lf 7674701303260138422298) (lf 2885787659)) (node (lf 103915728511147) (lf 11677319196) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504331) (lf 16107044918) (lf 14698504331) (lf 14698504331)) (node (lf 1958091) (lf 1044959919260631078) (lf 1958091) (lf 1958091))) (node (node (lf 7674638256168252850316) (lf 3375461) (lf 101166210285606) (lf 7674638256168252850316)) (node (lf 1080961228892078224) (lf 1117012562409111580) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595529) (lf 16643981398) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367919587504) (lf 6936615359831718608908) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 33537319477261) (lf 125351036682247) (lf 936856480807256132) (lf 33537319477261)) (node (lf 94905178124558541550665754) (lf 131948912230430) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698569883) (lf 9372026966613175435342) (lf 14698569883) (lf 14698569883)) (node (lf 2039929) (lf 7674521152677973508110) (lf 2039929) (lf 2039929))) (node (node (lf 1368103) (lf 15435874309) (lf 1368103) (lf 1368103)) (node (lf 14161633475) (lf 102266258800686) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 16845488142) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227913) (lf 7674566193072293806102) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 101165136543766) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 113258758062158) (lf 7046766629) (lf 7046766629)) (node (lf 98531217785703672605851654) (lf 8412643134799017001006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 1022421579353014298) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112709673787531) (lf 3342661) (lf 6936804522011184791584) (lf 112709673787531)) (node (lf 34637904994343) (lf 136347495350300) (lf 34637904994343) (lf 34637904994343)) (node (lf 130305886822541) (lf 1144050653250650166) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980517101) (lf 15235219512) (lf 16980517101) (lf 16980517101))) (node (node (lf 47832447049751) (lf 3408241) (lf 882802290162434096) (lf 47832447049751)) (node (lf 11363716799950764785700) (lf 11543085086) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1728707) (lf 139653278580836) (lf 1728707) (lf 1728707)) (node (lf 2007219) (lf 6789122472035066576908) (lf 2007219) (lf 2007219))) (node (node (lf 10551816850933027094542) (lf 131950455947294) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 33539064504349) (lf 7600842279266732589100) (lf 33539064504349) (lf 33539064504349)) (node (lf 17047486682) (lf 9372026976508780085344) (lf 17047486682) (lf 17047486682)) (node (lf 1121530463204868280) (lf 87970459942926) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 188423) (lf 3326245) (lf 936831192039817238) (lf 188423)) (node (lf 3020251171) (lf 1035953267681312868) (lf 3020251171) (lf 3020251171)) (node (lf 5973352521) (lf 113261777895476) (lf 5973352521) (lf 5973352521)) (node (lf 136904835899561) (lf 1022424878290599968) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113811198713999) (lf 3244369) (lf 7674737335355692335136) (lf 113811198713999)) (node (lf 131404458762415) (lf 16643981340) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040730831) (lf 1080966172667199546) (lf 16040730831) (lf 16040730831)) (node (lf 7449927759) (lf 15235268670) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805780631) (lf 3219847) (lf 114361557975096) (lf 10805780631)) (node (lf 31339772698647) (lf 126450682740766) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 1035940071327055948) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566565) (lf 828739303424589836) (lf 8389566565) (lf 8389566565))) (node (node (lf 123156108083344) (lf 1144013269854748677) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150198964) (lf 131952938975276) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709622460577) (lf 1022407284762116108) (lf 123709622460577) (lf 123709622460577)) (node (lf 14020088513050675347516) (lf 855762000700489742) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1384583) (lf 3211569) (lf 90170288537626) (lf 1384583)) (node (lf 33538393350187) (lf 136347495153692) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107537483) (lf 9298239976024551850036) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 1044959919126413348) (lf 909355) (lf 909355))) (node (node (lf 5436088337) (lf 3391835) (lf 103365099356196) (lf 5436088337)) (node (lf 11216124826914660876304) (lf 1080977167783411740) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843418185) (lf 13825130574) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 124809066020952) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120409073868939) (lf 113258757996549) (lf 882809986743828542) (lf 120409073868939)) (node (lf 11511308765289616048152) (lf 927853678659469342) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711885001) (lf 9298276018015710412876) (lf 16711885001) (lf 16711885001)) (node (lf 8121147479) (lf 972854491500707852) (lf 8121147479) (lf 8121147479))) (node (node (lf 88255274414891845003001860) (lf 13825064965) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819316910) (lf 9371954890327439704108) (lf 12819316910) (lf 12819316910)) (node (lf 130307766132901) (lf 1022405085873045518) (lf 130307766132901) (lf 130307766132901)) (node (lf 17114718399) (lf 7010456384819777716246) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 10403029131) (lf 3309881) (lf 108861986488346) (lf 10403029131)) (node (lf 103915728511141) (lf 1035923578652311580) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 927853678659469366) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056395) (lf 1022420481317765168) (lf 2056395) (lf 2056395))) (node (node (lf 1269907) (lf 3506533) (lf 855775194840023078) (lf 1269907)) (node (lf 3557187619) (lf 1080987063388209180) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556937) (lf 125358956118106) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085497268139327664) (lf 5682272791614206427148) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10478164998020239958042) (lf 136347495137287) (lf 114362497499206) (lf 10478164998020239958042)) (node (lf 105016045559987) (lf 1135026961187029022) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725987057755) (lf 1035953265466703958) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872496543863466164280) (lf 6789095451536813932558) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88859811084653856798556166) (lf 16643981317) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55530505183301) (lf 119858445107246) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 1022408384944848918) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178765) (lf 7010501420816051503126) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 103364159832086) (lf 1204363)) (node (lf 11342766245) (lf 119855827861590) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 8855419035764380090414) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404901) (lf 1022435873004388378) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 112159850864778) (lf 3375437) (lf 7674692299359418548256) (lf 112159850864778)) (node (lf 34637770711055) (lf 918836583665713180) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062963875027697804) (lf 12482953274) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906676941) (lf 1130512370738184252) (lf 15906676941) (lf 15906676941))) (node (node (lf 83573018345606) (lf 3359091) (lf 114361021104176) (lf 83573018345606)) (node (lf 12416622771) (lf 1035922479140667422) (lf 12416622771) (lf 12416622771)) (node (lf 14564352197) (lf 139653412798566) (lf 14564352197) (lf 14564352197)) (node (lf 2023603) (lf 8560009903114404757516) (lf 2023603) (lf 2023603))) (node (node (lf 18144022470673) (lf 918828891043889196) (lf 18144022470673) (lf 18144022470673)) (node (lf 68723570860061) (lf 9371756731943835041836) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 9372026978707803340900) (lf 1843297) (lf 1843297)) (node (lf 1007707) (lf 7010555459613533536270) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1237127) (lf 3260711) (lf 1044917583902113814) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 1144040758250029158) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027399367) (lf 125356405981236) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579048063144) (lf 124805307924512) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7600842263877932630150) (lf 3408215) (lf 8560226086891635212320) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 981896874993221660) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893197967) (lf 9298185936127558189114) (lf 13893197967) (lf 13893197967)) (node (lf 7449731119) (lf 15235317828) (lf 7449731119) (lf 7449731119))) (node (node (lf 1515673) (lf 3441021) (lf 104466221613116) (lf 1515673)) (node (lf 93696104730989123407855638) (lf 1080966172666970142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 9298140910026889052236) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 846753701934104588) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476967587) (lf 113258757996598) (lf 11476967587) (lf 11476967587)) (node (lf 1564735) (lf 7600977387255553949740) (lf 1564735) (lf 1564735)) (node (lf 1876195) (lf 1022420478901846028) (lf 1876195) (lf 1876195)) (node (lf 139105000128748) (lf 108861181181966) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1646737) (lf 3375413) (lf 828747000005984282) (lf 1646737)) (node (lf 33538393350157) (lf 837764092583575580) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893214411) (lf 1135009369000722486) (lf 13893214411) (lf 13893214411)) (node (lf 109412288176133264657432618) (lf 1022420480646676518) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456911) (lf 3539291) (lf 108862657576996) (lf 11879456911)) (node (lf 132503030849705) (lf 126450683002908) (lf 132503030849705) (lf 132503030849705)) (node (lf 62128917192721) (lf 136353267253326) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074449) (lf 127558583386204) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119859250946186) (lf 9060139036) (lf 114361960628286) (lf 119859250946186)) (node (lf 136351858458792) (lf 1035940071326973982) (lf 136351858458792) (lf 136351858458792)) (node (lf 1794139) (lf 1135020364117229646) (lf 1794139) (lf 1794139)) (node (lf 8523800631) (lf 127552744914956) (lf 8523800631) (lf 8523800631))) (node (node (lf 99517413531813) (lf 14630469637) (lf 99517413531813) (lf 99517413531813)) (node (lf 17047216302) (lf 98967723868206) (lf 17047216302) (lf 17047216302)) (node (lf 9003056068993060733092) (lf 1022418280012775438) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227907) (lf 8559982887014198624278) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11476787339) (lf 3473723) (lf 10335518746) (lf 11476787339)) (node (lf 130304812916909) (lf 12080021532) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947140) (lf 1135019264605519926) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 124806381666352) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 3424615) (lf 114360350015526) (lf 12013723795)) (node (lf 3959840787) (lf 1080989262411497500) (lf 3959840787) (lf 3959840787)) (node (lf 132505178579089) (lf 138553095848026) (lf 132505178579089) (lf 132505178579089)) (node (lf 958515) (lf 7231799293808627335180) (lf 958515) (lf 958515))) (node (node (lf 18144022454295) (lf 98965106622494) (lf 13288308806) (lf 18144022454295)) (node (lf 103916399648923) (lf 1035953265466703902) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605853) (lf 1117024657037197398) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775456473) (lf 7674539167076483022862) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 783718705347707014) (lf 17046683653) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13758931139) (lf 131953073193006) (lf 13758931139) (lf 13758931139)) (node (lf 8781695141208057757862) (lf 1022431474689376278) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293453) (lf 747680007689912342) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p38051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aec3ec48c1925e2302485c6b1099e197c48584a8a5f723b445852f9828e08b497bc0ed00cd4bd64458882a5e7060483c52f190d6240648e8900a497197c925887ea48f1e841e29246a5df1e8417d83c306d9251e4a388790f971e743e5870506d94bb68ed8938a5d7144c2b252e98f4205442b452e781da143c972c06505dd4b8e2098ec8a5c349d433e52df927a239a93dc7a907aa1b4433e857108de11b493d83909153252445452518b7a494296ec75b0d6a1f2296dc0df017949ee183927aa5b319cc3938572a5af045c1a152d58826179a93bc8eb24ed4b4e38b830725a314b4967c3ff00554b3627484c6a597117c24c52c98892019a8cdc7a9036a0e3c8cd830706124a0240ac93510294b1e41692c58fe201420dac7a90cf6093c12881b490e7249c43952c384561912485c90b127a22aa960c8d110ef238c43b52bf8a2614ea3f4c7e910894af634c86eca49349243e452bb8e3e0e2295cc6af0f912436486865ea56f1a6c94bc469252d4ad636382c48fc71f8c49d52498afe1e7c4a3894b0fd21f8c49c88d72492193c3dd52b38d3613ec24f52678f3e115c3479266a5631fa449c87b6a55f092c33e52ad8816126294ad29511814aae4a488d4a4ef1e7c2b485670caa49da3e7c79d0f9d4aa63d4825102ae0e3a953c05f00c606c2952c6bb0f9d4a8e362921ca5431d7c3e648eb8f36251c4a587e90fc624e446b92a08fcb1f94475523980a248e41ab52a18ad2159c32786fd0f694a7e07e8124a53b1abc3af87c8a51b1a4494687c885d7145c28c802a85d30bac02e82e8a537045c1e681f31ff54a6635e879d0ebe0f3c3e552978d8a19f294ac92f1299119e235846700554a4e3ce87b510a64a463ce875b0d6a1f2a2f5c5bd0bd54a3e22f9268a51b214c3dd528b87aa1f62944c225043e1772943c5c10b8a0802484c7e91212197a8e2c7e511b9142e347857b0f3a142c3da89390fd223544a391c48a17116435d879d0df21bf43e4850b0ac94a1649e88d6a50311bc9405283810a0554940c46d005549fe23284610055142e28588d6a4fb009c0ad43ef810a0fbc082802aa4f70c240155279a4ae253293bc7030f9149d62e185c5005549ce3ae87c89147247445152718d0e133c229808b090949be36d926d927624f448b526ba33e2452934c6a72439499e4a587e311ae251c3f489390af61ed437e8564a4cb1abc931c79d0f95498634f867c8e8b16fc3a2869d0bb9497e0e28206a4bb092c164525b8b7e1a8490e4853a47e251a3f3c7e710a549662f4884f909e495e49788fea4ab08f41505253846a0b44150436186c2197a928c4130bd5493e480891d1185493632f88db2497247448652498f3e15fc2b286fd0f71491e17d836c8f931e743e452458e8e1efa921c565090a23544a4889ea483235491fc9491271214648e88508243030c060801f00b6048291ec1ff0d9a080a91dc04103fe1b348f7435586aa014491cc8750fe3244c3f845f187ce107a159c0410be20acc1005237843e06f40f4523581d206e2919c04104420abc0ff523184fa0272917c937105148b606781a6a45703ec07c872ca4530c041c452278d8e029404e869900f6093433e52258b6a1bca911c13f00cd48862fb8443241142de0de81e6a167010c1f5845f083942c6858842b085242ca858d0b7086242c290fc4bd07d610728cbd197243e108c21084b307ce126290fc43d087e12628cbc4bd232d48763d482450cf9486e365845f0cf948161209204a413010490452198082088c033521781ee043a90ac15902b60e1c909c5710cf9484607b920f827e043a906c2410d4e482e231867ca413080c0148420a40f050c0d752058d9a0b1a901c0430886019a900d0cb0dae43028ffc1050a2a056a8fec5c10f4a1dac39651fb850602728fcc09d013e1a9c14451f786f605628fac0e3035d20ce49b8832a3df087c8f751f386b618bc61f51f1828606da8f7c041037a080a8f6c2af0082088410251eb89ee019a8f4c79b10f222043f487e5127223742b385690dfa193c3de51e781ca027a8f2c7a30d3a1d143e051e38f3a1d7c1e887d0a3c31134033464b8c961944386836d23bf248c497887ca3871e741e591d7238547768d8865d090d476e4a48878a3b31e7417d875f06ea475e8db87caa37b46f42d451d592922392285c7e312951416282805f0a15474e2668453090946c634991b0a3a3078c14551cf8f3a0f2435e823d0f9e46dc1b851ad8b761cec34691aca39b16fc2ed51cb83920b3c13251c98a2a471e3d384630ae547163ce86bb08b21f243818564a3871e741e5814b073608e41b851c1888e1e328dfc15106e946f68cf88e4a377045c0c951b983c646ce2df840b0bc146ae39c869107461eda43dc79d23661fa449c91ab10f61f8c4a587cd0f9e1be432487b6a3570dbc37f91aaa36f252c8dac93d10f546ce3ce8879128e0dbc38287cca363022c13451af85ea0db28d6c1d10ba546ae1b886510f6d46a63ce88d511ae1fa43f1893912961ed432487c8a34f054411e85670e160dd28d2c803126a22ca1b0c93d12150d7e1b0806106bd468e398868f0f6d468617d8372a33f25244a3519d8fca25428cdc5730e560e3a8ccc08b02f106d62b9851b0a3a00aa0d9c1b300b606d28cbc3eb084946562298413095118fe02d806105dd18f631e80650c7d) (ReplayFast.packedGroup 6 0x38407382c723de0a2a9aac7130e361e329a9c08101794d4601e8041058d4d1e39f85bf0bba1e3c1149346a69f1cfc317878c84cb1a340e88264a69b1ae43ad87d0a65f114c26684aaa3831d0499747979f720a6487c45db8e7e47042ed47958f2a1c3c3cb534b828a06e29a4c13b02721e429a3c78d0f1e051c1ae53458e824d0e28a872ca68341447f8818b1f254cfe00c801b02b54cf65a98d0b03422ae299dc6c509d21bca99cc7410aae1e3296fc6c50c7213bc3764ed58f363b524a3c5bd0d721d8c4a3493ba5be24ea4a3c1f30bd121e63cd89468fd31fa443c53318b7623bc42f85cf0626180c1a2878ea6571cdc34487b78f361eda47fc5c111fd4c7e3b389a290d31d9408b892f10d20cfa98ac7672515212648e8848a56316cc0db47b98f361ee28d7c23d235d23fe313876911fd49668ef81ef059e0a8291fc6c509e21bca8efc6271dbb1b0437749478f6e48fc4a348af923a22ba76ad2b110f123d63d0823d07820db2431c31311ea2474431484791e624bc4234ecb8ce21bca491c92f0a22248a74cd1df0e190a9635c876303e64964152484d92922132739c20b1cdd399699880509cc30ab415a83909ba3014499880949b0b1b1427886ec94370b741de49a38d861f6247fc6c10bf9233647f892f115920be48e88f490072cec1e88c5a8fdf1ad42f34799924e1fbc0284719917a06a4444882e8e23138c33bd31f00a119b60c48b2107922cea1daca1b0e221c646c287990c7619b44d186f3076a19dc51686d51c8a23343c58803262934f6479892f127d200e74c812f1daa035c07280df05c237446f7806b006a39840588803126a209c69e81aa9cc31e943d481891cc9233676a87110e3228b472280d70ede3b7421b81310b4e138c45b8927119a153a50dc4a514350abe1578200945b28b44e187909c132324405c9351015286e3d387a50b39271e48088da9387050c50d46778cda189c30185bb0cee00f402184c713861e2c4e38e611c11248649e89210e19398676a8ecb094e37ba704c043142e3b742998eca938f00fc70449c38cee00f43368043098e00fc3d387a50e321c443c889c31c12271c19b8e98938f010473949c38a7e27344e189c7137e1ad44e08513082639824d5c4a70a66285a4d1c7990c76361437589a3265626ac38c871124461e4299bd337174a0e645cd5337873a0e8c618533580a21fbc493885905a93a7e0d48e9f101926ae76e8e890cf219b401f803d0082010c7048def1ce60b1c76582990a6626aa995cd850f32268c313876f00a6031407380eb09ea4caa999c4330a9d4cae7228dd126563b92998ca310fd94cae76e81310e461c442d181710a5a17c4765842d0a9e23344939325905606b24d1c9a30a0613d43d3932c93471e2c375863b0ab2019c336803d0cf20104163803f1d323a247048def1ce60cdc14c89a2a62b1564033522f8276047a3fcd22f0ff1493e2ad92498a06019a90cc92f10d147ce497892392461c328ebc92711993ba64138eb9926a200a754c8cd1d3f249c4154e6587b23ae24e8c9d1195939863b08539249e179a6c9c8b5146324dc3fc4a2d828a286e074806693a30f1463947999b0a1c8438c866d0e221bbc376878f145a08b4076879900ce486402185fd13a228f23ccc0ed0e221c643c78a2d0f3127467748e730bca3b2a3ccc66d0e421c6490c85fd045a019c3d287990f52280c4e889f10d6a1d6c50d82dd262a26741df8239073a26ec8eb924694371e9450187a913a226a41e483d9137607cc73243b59b0a1c8438c866d0f521c441da8a1b146218bc37786ed0f1e177411680ed00ce486402185fd13fa27444f88d93073a0e644ce81e31369364e7548e610bca3a7a6c2c7190cda1c4431c86ed08961e3265fc0eb00cd28c61da8eb114621ea46524a319a2a0e7c5584a1b876a1c643d48711145a3ac4997862f1a2a18bc50d4a2d8e321c443c681470f1d286e8f9839919490ed638c8711264a1e4451883b5028a39121daca310e221c64992878f0c7218ec3c883b5197e391451686770cda1bcc76a80e900ce480c01e8ecb098e37bc2538a1a94631c4438c93250f1e1e441da8cbf26564cc45188d3d0e321c443c8878f0c4e0e4c3d385531b1a361435a875b24922bca69eced50b4a3b92518c6390c7628b677287a70aa628b42bb8d93146128b65168d8509fe160469e53318e221c64992932f8ab21e42996c7a50b254cae1da87a51a2d28b65168066946328c403353299202218a6c9c7a70f4a13d427f85031aca364c6a0850b1b094c9e2a787f180a21fc446753258f520c9c1db531fa63e1fba991c4370262169c2a784e52643233498fc927116d4c761728066a6371ea41dc53158cf219b490c8067007a0b321dac7210cda1ea4388862f262a1bbc2ee827707694c660708066a62f051c0334cbf8f4e36243d48cbf1606053c71388dd8f4e1ea40ae415f8eba144c2b388dd11da22044a883710cae1f420aec15f003e057298ac7210e321d0c317878f064a1772989c239073a0dc2988c2dd261f1b1c164530d86e24c0c2b6530b8b0a06842d6530987da0f9c296530786120c1c93f528b8f4a1b4494553058f3e0bec0a891bf0ace4c0e441888b11bd4c063d2876b0d921f6297fc7a1078a4a828eac5ad11ab475446a52d78eca4b5a922c7a724894bf63d19244a577)) (q (ReplayFast.packedGroup 6 0x4fae0e081e4a7d30f9c20e53e7a72e4df422781410ab94f962c09383099a4d5e9ab8942a7c71edc976836ea7c302b47d453df8d921dac220844f0bf54f76364876b0c0217ec1128646a7b705fc81540b5849a02d416453d9881a14b29ebd0c12176129c7cb53d5844a07fa9e9c9430f694f4609f835ca79f48ac18f810ea79b4a142b253cb874a1ef29e4c3f9111201429e3c9490eea4f1645c8928a7871454202852ca783431485d85331fe9176e31a85da880f1a7c20391cca77f24844a553bd868a0cba386d1c50e194eee03e80baa7731f8c49553b7846219029dac8d711b14ece116835ca763116428988fd12064a1497d88c50ada12b40c5853ca75f0b24165824904054eb646088d8a75721743f653a984960e229d3d3990ad14e961e588830e094e8e03e80c2a6fb1a7c9be53a1a456043a9cfd0cb218a1dcc84d539d83c60cba9cdd02b0a66458a9ccd2410f794e5e28a840b0a5923560d0814d11a94e5640587e0a7271d2c8e6539189ce4e3e22f92ad8d3e4ab29c6c07d25b54e2e03e80bca71308e48df53878aa61e529c2c57508ae24429a2c575268946660d0919891ab159c46a85aaa70716049c0c68f0f694dfe34f874b26fb102c8e6492d899a24b29bdc69d25f94de639893778d1e15ec9a692410f694dd607080c0a6e71a8c3df536b81d606c29abc7e50b514d36289857b268b115c2b253319f2e061c7b9435584320d52991c22f0c814c4e22c8564a61b03f408f53058fda217416b52eb8a861dd296ac23d06e94b4e1178644a57722b44608538a543037c060528d846a23ca93dc3e7084104561b088fc8227044c08a92538fb61f82927c73b2661490e18492d29ba300b46e851d9849649ea8dfc7a12619242e229890aa35f1e7c92151a78f364a328d0c3c7234d465e01e936aa32b0b6c9ab4e618a02493a326c3c32609057e3d0815e8c97193432545db8b7e176a152c5bd0549270e06b932292931d8496a493d8f4a4aea49bc043232d24d63d091be925f0f148ec492d8d6e4652493c79d269922c62de88b0924b1e9c9a2491f8f52398248ec7a1235d1fbe2de87ee855f0104157491b845a270a489c7a1262524463cf92ea921f1acc9294121807e0482486c79d2541241e03b91f691f701dc8ff43718f420dc22e6c5bb0b99179e2de85e683ab00bc0ea41d7805e075a0e9c02f03a50fe601883f887f700c41fd4091805a0242049c02d01250236016808c811f00b40474095805a025208ec0370239046e01b811a823300dc08c40af806a02ba059c035016502c601a80b083ef00e40fb41f9807207e20fac03903e90ff601883fc91e31e848d044178076105a20cc03b0831105601d84148f9b1e743e645e98b7a17a240cc93d1031228649e88a091db24f447847f592921fd245cc94911f520864a488209127244c449483f922620fa3fec9130ff9216e489885a9137244c45c48919226226a3efc9270fbd222e4938890907b249c41e480d924e2032436c88b10d9219644588649097222c42548259116209240fc88b103d231647688c4914b23b4452482391da208a40ec8ed103923ce48e890c91c7247448d48d7925e24b2430c92f10c1225e49788f29113222444b48d39112234a45ec88911792276444889c847f238c11f488f91c6241a443c8e3110d2176471885c9083238c420483591c620d23eec9370fb9210e49b888e8fb724d43ed4839926a20e2386c9250e191fd648f870c8cbf244432f47f3921e197a11fc843047d01463fa80508fdb1fcc02847eb8fda01423f0c7eb00a1005e3f080168fbf1f7c00b47dd8fba005a441c8831116254c9314705879605441b7870b0f3a0dc432e87050cae498c4a5893d11ae15b2952c79d25490db63d0836c86eb1e841ba436f8f420dba1b9c7a106e51ed63cd87b48f7b1e6c3de47bb8f361eea8d1c79b234515a63cf85688adb1e7c2b645658f3e15922b3c79f0acd15ae3cf856a8b9f16ec2e745d18b7617422e9c5bb0ba54d4e01e9352a45f00fc917531f8f4a4c7a4d1c7a513454b6e01e92daa6771a6499d43b58f460ed2988c2412621497e020925e85670884159523b843e48ea91ec041247948c60729230a51316fc94445f1808617c294fc03f253d4dc635d9272a4531ea4914521f8086487a85bc21f216d4886112922083ff01040ff420180820802101c0410405081e02082068843010c21044258086109220fc043083d1076021841c8847010c21147d98f4a1f62102c04104090e463d483908ae71e9c2b947c38f461f0a0e3c5c5038d0fc62e183f0817f00f405f40c3807a030a300c5c10c01049601f8124824700fc09140c1807a030205dc03d017502f601e80bc823f00fc08f45dd8b7e17722efc5bf0bbd17fe2e085fe8bfb17042fe45fb8b8217ea1c4c7a907110e2e3d4838a871b1ea41c6438f8f520e3a8d5c79b235517862df85e08f8b1e8c3e247c18f461f023dfc7a30f7d4d6601e9358a5b31e9c96c528780824a1a9b7c25f04b63c9a9a6c3d326991f6e3ed8016a6db2d3c08b8ceca6d702ec03f9369810219f29b3c58d02b94d967e6818121014d8e2a1903ca6c3348c60182d117754d7e21085c307da1cb29aed0a52296169c8a7535b8cea19cc0439274a33b12bc283858d08e122c635a85e88fa31e7435d84ab0fa24674458535981c212c49a953578482) (q (ReplayFast.packedGroup 6 0x1cacac29413071d56d627392caa3731a9c8dc51bb87a246ea9dec94f129a20bc46b85cf0eee07249de55b3829221eaad8c71f065d56be205869f065a1782ad6c82303254fd63a593f4ab57078c3508288ab5323b448b5513aa262532ad3c6110b9e568c3bb55a58c221732ad1c8ed125556860a2936aab3f1a7c24c84a1239a039c31b863500cd56762c2839f0f75566e30285ccab331c743c95597a33e1f22acac73907321edaac9d26b0f9151ce3509472ab2318ec033558f8a1a189c211558d8f0a1dfc396552b82d6062ca95558b823e040608080ff0e59562603a80db013a027ca9380bb2b0f117c3699494a8f303740d744a38c8251e4323449b8946199c24d471981ae1c642705585860e093c1c755838bca07daac0c6a10bb955fe06b88b709c21294a9343638272088c1b1557d907207d414980baaaf717cc21055798cd219ec24f5577889a143cabac6e50dbe19f2ab9c6950c8555c63a685e090272274409556f87ca0fe2ab6c3f92ad72224400556980c21572ab3c44d08960194031836506ba1d0c3c6556581da143aab1c05b0ab95586073850caabf550c28754c980c25322aaec119002607d2a99c0732a665432aadc2ed045a08bc3ca55598886108aaabc14528825542aaac6610cde127aa4ac6a72929554e2cf81b8aaa305142ae4d7d8c0a35f2aa7c06500ba1432aa6c78b0c8948be07e922eaa3b1a0ca8e554b885e1e62aa4c06505d9551e333867b05115516352949eaa87123424a867caa830854017803702564b12a9fc55d0e821da439645258a3e1494396553d82061cb20e0c1c103d154ee191810eaa73087c0ff55378bb2191aa9ac16b215554cea948090aa6301dc04f552f8106056aa96c839106154ae03580b1011e54a65188804aa4f01d406d80bc8f971e84a9288f310fe253c3e555258e021c24a91d2632a4346dc1b6551f844e07a2a8ed26f0f6951a62bb9468aa3715ec2bf8ac0aa3303a48f85517a58a0144407889d023a005420a5515988e2eec1ca8cacaa27235c3bb55118eae150c29c550f9a7a17321b3c13f064e0d9aa86c0730161542e21b8ed0aa133b0c73585e51db1541e3d38596aa0b018c0328364aa030174a8055038eb64a4493c87eeaa03016c1b254ff80c60d9293dc43d24f553f646b894ca9f706ec0e954f984f2079aa7bc39b14fd53d6a7a8395072e2982a7acba507422a72949c737252553ce1d28a60a9e31d7ca4054ef999e133466e5421871e50841c554ed881e14f2a75c3a729d31a443dd54e78f520c043a1838f0cea1cb2a72c8530f750bde253853c83970bdc0e58316a9c7038c05254e1826e048aa6fc0dd01815376365867ca9b701dc0ad54d9839246c2a6bc07d02b5535606d80a4a9a71af49314f8d83163e32a68c749075a0c043e08669071d34e62668d38a99f085c96254cd8e621ee2a65c38b071a1c7c33887d8a993016c17654c784960e42a62c457090d530696294c0902f4aac40b54c38ea61f3262bc3d518ad5306467854ca97f16ec94654bd8e7a1e32a5dc6a5075e1f02a5cc68f0f7552de179833ea96b1f3c3e686490df21ed2a59c117067d52c63a99480a95f1d7c63754ad889e191aa55c1d10e76173aa54c3d11219529e17991f2a94b19741ba54a387a61f32a50c3d3294124761cc891ca9431af43e7549f8e921f02a4ec73d0f21526e1e3823d11be4bd449a549984820a32a4bc24105915256120867ca92705441b954918ece523e2a9878ca91b116435f84aca9170dfc396548983422ad2a43c45725d152160f992d6a907119c33e4873815a114c153865f8fce197a42cc85910e60d5a9cec74d273952063da88530f9951fe3a691cca8df1ce4348946ea8fb01d4015547b815a0a92a3cc7690c01057e0a7815ea7971ce49e554778d76478aa3ac68f273151ce0f185dca8e31d8c0f9894725e34bc419e546f87461ef2a36c301071533061e18cc0a8d70534a34c8eb0f994a3635f928ca3731d2c8dc5467874a1ce43dc52ef84720e74977546591ae1de2151c0ad0d7e0a8aa31c125253e03fc1c554618fea24e2a2fc0d7258f4b1c0d3545d8f32201aa2dc2fb25ad516605686bf265d515e9818568a8ab1cc49c154538cf60a32a28c1170eca4afaa27c459015a1afc255544d85f60dbaa25c13b0245512622f8594a88f088c102544580ba01840d854438e1e1c5c3ec86710711315e368824b12792f6e62b83a507422f6a62bcc57074e2e72970c15702aa0e1c970544180be06daa1fc14306c950f61ff852ca877016c287543982960dbaa1bc37b02b950d609b811ea84b1aec95284cd284a4cbaa19c1e328631a842f0542f84720e541b9542d8da619f2a15c37b07b5469e1d391a6a85314548e481572485509e1228388a84b06242d6542386021cb2a10c24b07bd507e3a98731281550764a587e30f69506e34487370f69506603f80c2a82f09149145415849e504e12882eaa82301e404e540f83b20a22a06c57d0ad14df6310937ca81746a42b2864f0caa1ed442987c8a813150c2d55295a52a14eaa03c8e711ca50163f1919f28071ed432487c8a803467c2b286550f914ffe0d990aea713115c0a89388a7fb180c3c653fb8aea05348cc53f98c06103c2fd53f7815a3ee29fac4630d3e102c9cb85b109314fce29f8774a7e3145429653ef90a61eda9f6c6cd0bf5) (ReplayFast.packedGroup 6 0x16c02e831b06b90fa61f4840cadef112cb7ac4b308395bce087874124555bc63b48420addf00ec1f293c8addb08c432156eb864e483ab74c32724215b9e03c807b0cf94b062a792c106ad5b962ec840cac3b087cb0e56e3894e02c2b70c18b053202bab6fc18b2a195b765518a8307322c0a20bc3e50bca105ab2bc69b2cad5b6e3a387c2adb3036c04e44bb81c6019a258c4b1097619f244cc843113155161d89544adaf1a546c242ad855a0ae433e56d58a66046a135c25d0121098e131865104d554de22495369d5306a4754854aada71fb41a8c87706a1533e017812d006e10eca6756d1825203cc0bf8e9f02315b3e25f9352ad9b085419a8350817f108c212805f004602fa448c59b08d215ca0ebc20b0376075a20ac23104521772003c891258a001c20a56cb8a1a141cb64c69909415b1e21e84c327d1478607691e0ad8b01cc05756b5ad6a05bc0b38db2a3cf0a248f3828ead8714cc70256c180fa49d2b5fc60515655916b228af2ad7b5a94b194803900632bc63a96bb87862d52401c803078a0f2c59656b981923792b55c6d71c753af63068d0e9aa718146a94ebb9d763af42188ed09ce75aac7398e568027004c0e956b78d4a1f12b5ace1502ca36fab59c6752c6a0a32a8fd2c50ee621d41ab4d7f8b7e1714a8f4d7d81b2032c6f24d798b7e17046bf8d7d1af15ac6074964ead5f038c0dc54ff8b8216fc11894ff0c855ab609f8364ad57085c1088e469d7710e421a8ebaad53033c06b8dc495f359ec57c56a7958a181c56142ed856a0bb2b52c01900a6027ab51c3292c795a861168364ad3f00e401a8ddaad3b01d405f569bad363a041068e6ead37086c1088e5aacab1104b2a56998dd64edab4bce6f1d025a5614c8deaad271b5c73f569182525894700568f903a2202b46c6051a41382608d8e090a95346e3028d1aad1718343088afcad13233c2a75667a42e0154b1a564dacce5932b42c1652d09589609a9624ad0f3ae40575685819e01b40bf808d2d071fe40d45681904e202c08c567f86962a32b3ec6a525f958f62df85c52c7959ee2df85c115ea181c57956799d2a1dcc76b5677869631a2b3ac4992ce7007c04f4e378b9638dab33c5c12cce183455956718252046ab37c03b006e37f2b36c0d5260959ae39387130a5959a604f801f021d599e2df85c1160a181c57f56658b4a3b42a44d489169d598e2e085c504055986b3085a70b4a3b5ab30cecf0b463b32b2fc5bf0b8a08ac0f4565d84560a2ab2dc4b92a4d59662898566acaf0b9437956558b82170c2104edb9db63b4c2d38e42aca711142065651866e37cab27c13d037159362df85c116172c045858605160d2a1e028888907f92a162df85c1150e2a143028a8286df252c8da836eac9716fc2e0805900ae1902b24cedf1c8205a4b1b8e2300aa485ab23d6471c7e37240b296111c41591eb238db502d258446d9564782e205acb088e0aac8b2bd43028af6ac6f3b7c0b49636a7574eac169564383e62a42b20c0e70a0d58fe31c86ecac7b08a40f4563b85ba1bba22ac68b07ea115424356398e261efab1bce231dbe05c46e5963581ee58ce03b9274ac6316fc2e0962f80c60184320562d88b215a2b15c44d0dd6588e076850ca8e71abc3a99262a4131d34a394363806e0d8c7b94def8fe2152a51cc6610cd20b221b1d62300723e746f68def00763efc90485f906c6040409a810e86c700ec7df80391f3a48242fb8fcd2c461d043a58363246e3ea47cc8a390a523f1ab14c6a12399482601c8f9d00763efcb148203004a482408f4a398e961d0451c852b1f7958a603096232c4b03d40875623821a588c3a780391f3a00ec7df8def1bda5892b13c519023d588e03280630e9e588a51cc7730b9628e2449c893119d589608f8027020217e4210562380723e74b118203004a047ab11c0391f3a00ec7df8def1bda17e4ac5520980c6018490456218446080ab0fc0f5024958760de81e4ac371d1c9b9561981ca0272a88c5132a21585e183824f07114f5630093d50bf558562f0822b2399584e26c84d3180d50a68e48301285258460a09216ab4b1cccad2560f81ca03b424e560d8d3213fc071849eac171ba4371867cac13144c2b65465a8ca2532b03c75f24c5565eacb8928ac0b08a40f656038e7a52eab00c6c10c4e1bb2affc697293f0eb4a4f46f78eba144c37b5475a69a15eca3a55fda7de1f22af9c5132be51bde2bb940a8deb1bdc33086f4abf71a6427d86ecabf316f44a455f78e5615bc0da8390abeb49042b555f38aee57c63da9241262557be3ab85770a864ee63da93b90ee957b68e2868327a557ae39e9372a78f1ac42de860d278d57a609c8122abcf22e449c55e59282238c36c55e38fc61edaaf0c56f23354c963cc9324abbf1a8414655dd8c221dd2aedc30f0b9d486e2e0921aabb30fcc2e655d7929a235c3ba51b38e9646caaeac22705cd574e06882d3011a215e5188856ab47568c3ba53c58eea4f142f355d1a4c6195c1b655cf91ae2462ae6c61f0d821bb2ae5c5cd08fe229447b55c98a5a1c7428c920f0f21571e38e85170f1a5716224840cab8714b438e83270f2157063108792ab7f104c9b8894f2b7b22bc25455bb8d2a18bc2ee83290f2914ee37f86f90dfa1cbc90c88c1067e14ec1a2853f0f2156e611c836cab6f180c16786daa827)))) (q (q (ReplayFast.packedGroup 6 0x605602f8063035d604e30181c90bb960461118200b01f039cba9580da16e0b1416682272fe5602e45c8914b01318fcc03c0e9035d601611782eeb00701ec04e4d9d8c1a3672c00c08500ee127abffc0ed05dd5ff6366876caff71cac1bf8572aff30c1cbde8390afef49fc24f45eb8d6e104c9d885eaafeb1a8413b85dd0bc2112496957f381be0bbabf8c5e12c2a0792bf7c9010bd54f369398513279a252aa2bd7c7077e515c1b857ed80ee028abf5c90912295fa634d86f2afcf07cc19e82a12fcb214443555b18e1e56c2a07c243281d5f8e41788e30b9e096c36d57e18c060d143bb57df849648a2a26c2fb02a2144c74c944cafbb118c34c92e0afb71a2439b85ceafb31a9c25057d788c649a2bead6ad065d5f4e01580432f690fb601483ed2f695f460ec81c6a3d713f48f557cf8d02184441788e32b4a11d436c57cd8afe053493b465f88b2197c15157cbaa2651cabe4c2310c8d5f1e3b387d8a5e307cc97897c58c0e251a92cd25911fd5f0e120869b0cf946fe0a887cf0f9a195c32a8703237d5f06221841caf7f1edc42994a8a5471a6c23492a2aeaf1af4056975724c55ef6010802502b54e9e22b857b274d5eee010824323cd4fbe9f79262a493140492457b9ab2a4bb448e57a38c0a251aadcc2f5072a56e2bcbc34b0eb21dda439c6bf10e5044e01b8112a58304cc960555f81ce557aac8c6392b21567e39f959eaa7f1704a9f4007806e001a970c7a925c1490e3959242a83b1a0ca0e56ef845e5e5aac7c5b12b1d224e2198892ad6710a4b7755c78cc65acaae1c51f2b8d4f1e3b093c68e871d0cae148d58af223528ccc58323314d7e021935e92171a1448551af88ae46ba8d0c7a12341220e3af8882aa2f10c4a8b574d88765e8a08dc0f302355b3609496ccae031d4cba656e1819e5c02adfc0732dc154ce0639532aa57031ca9555bb8e8656eaad7c6bb2b7d54963a695ae8ca7194ca9253e78e964f9abdbc2fb2f6d5ed636497b4ac0f1abcb03579d88765e7265fc03f197d5b8e06696e284d703441354417886a105ab6ac12d2da95d562369754ad2304c4b48568582525a12ac1c2112b055536118954ca9ef0e54a7b551b8aee546aa79c3a329e5252635b8948aad708acab5576989724dd2b72c3ad2ed154de1159536ad0f1124b7254fb841653eaad2c6812b4957e635b95f8aaf7113cabd55cd8d2a5732a7cc22729f14df639f937ca72f1d2c9cb48b18eb622c23f7c75b0fdd0abe11082ae90ab032c16a968710a95b6603a96d886c700d41b1569d81b65a72a19c74d28654fa635187c48ccb10f49f443b58cca0ed291dc1bd247517c621e85f091070f144419246af6f08e41e2836caf6b1dac9ea541da83a581abc4c3052f11548e16e9498880f18c420346518c921944a915317845a4c5abd9c6cd0bfd5ec61178646aef71684bbd57af81ce0292bd6c74b0bbd5eae35187c0ae4710fc2598422aad71124b91551781a611dc1fe956b012914ae291852b0e59001ea8b80070006203c08e57a9806e04b43cc547f83ca51fc0f341d58422172c0dd81d4a6d31cfc2ee42bf849a0afc9b457a781c212e49c557a58da6131abd1c21d2f4304cc3cc579f8d361bc2bcec1330ee6153a005c03111161e6400583f8af370394ba9579981be4eea8d2d1a509c15e5e37595652366191a470c7fd11c1563e259958f0ab9069e41481a6af2b4f7431e579383025b12bc8c6610ce20a2242dc85b1059478611791e0af1f0214041867caf1b1d2ca9e573181ce5cc2bc5c09700555e26181802aaf0f00a40f35539837a54e2bc2c4b901c2141abc1c6c508be5e0634c867caeff0554015577d8d1e115c2bd847e997f04dc65f577b886211d4449c89307f1508e3d49422aef30c0c1828466aeef0ab406f9196aeeb114c23f5773a7960bcca3057718e2a1c743c8576f887e107abb6c13d035d5dae296874f242d558e34b92fc8597017cab142c3859619c41615769a4521d2433487c0aecf254c3e75765929646d4a265763a37620944a991e2ae935d2424c5761860e00aabafc941105e174ababd75703295d76340959aaeb703749c55627ac4e4c342b95759a95246ecbabc82312a15d5601180270a3605642b9575380ee0272ba8c699045e1bac9648498ae9f1a0caca574d8e6257f2ba5c23d125d5d26353809d09355d1e36085faaa7b1a542ee4105820a54f2ba1c06b2e855d1631e91b38d3e46caba1c0c7011d5d06030805d035d5cfeaa1809eae7b0f9421483f8ae77006c0a0844b00cd5a0eb41808eae73110403356e380e65b8ab9bc4a508395cd62da81b0ae67130ca9357318926027ab97d5531bdd5cb63b9854cae574b1441681a8ae5312e407080bcae4f16cc0d9556d88ee55b4b8c5725889a1a84372864685231dbc1af4287850e19a414857238bb2190a449c8930a955bd621f96f4ae43051c1b2571f83ca58a40f45681ad02069ab8ec0e3013d5c6e071809cae33034c23b808e9d3f01b4047411b825205fc74f811aae2f08c403357158a2a15cab89c06b2e23031c058570f8c5e5c3634a86eeae17110420e5709905206b2b83c47507f106ae41481aaae0b01d406d809eae0708ac90157019462210cb8049999332019ab80c47b02e20fe4008808eaa9700ecaa556ff8036019ab7ec01900cd0cae195831d0e595bee23d808eadf3) (q (ReplayFast.packedGroup 6 0x1704b7358dd8cba6372c9ac5770b022f0aaecc6032bb1634627c98d0a7e71d2c9bf840b0c064fcc29654838d8a520a704c12d1c1161de36c9877090556de90495b72b5564b63a7852d080a6342c76c94d10c20e5c18a456385f61e84c76974b129e158c4a654a5a94a15b2c38c68f30e11a2e2dd868b3259158e8f9856332595206347857b290164ce11e992d31bb1144c6e5931873a196a491c8d7124564be33784a0b25b1e8435e823d11e564ae3a487c2924716ec399892332495e5e39a9796b2531e8411c868711e5649e0d084d90b0616b2c92d5a52bba0fcc29f852cb247648c0ba81731e31648e855816f1e89577639995dc9a63134c26c8d30b1f71cccc7d58d1821a019a2e7c7330d16173a382d92315710dbe1b787050b3e1f1c1c9865b078a0da41ed93ffa67a4ffa8dfc5430b511c161b783930cb6342c1c983c50cb60dbcc68858b19fe2d4c38291b7237d648e0a78cfeb1a30dbc1c982fb0eb2196cc685921a5ea254c44091c50a26498c32a856cb1a30e4c6708ab931a22d4ac8fc6c7058d196e3ac87310ca10dbe1b78733323e196c1d8937b1765491e30695f88cb7647c1b7873532410dbe1c983c505f61d6432d886106de0d2c18a436f8726647cc9083b114c21d6497f894b236a491c32b836eb24359f45cd591f8726646ec8d97b6b23b053cc16c57d3059646e97a895325fd0dbe17d888306de08e458b59178cae498ac83c239322d4fbe35d92628ca30bec1e286510f6e641c9f7591984820b1ac8bc6af11056456b8282c684f709b413d867cb22708ac924591189f61bd2c87c6c10bfd64364808946ae971af4ba555df848a577aa5bc34b296d642e12282e6b2130e7c55753ef8ca24fbac83c9390cae476c92359058ae24b829f1c14b27c5640e0a78b72b2031704360920ab1ff0bec1ba40ff81fe0492c7ed8fd06d94bbe1ce92ef31fb4bb43de55a98c2256a2c21c6c90ed6610ac7dc6112fc563de33098f6b1f31a0c3da58f7aaaa1284222850cb1eb16f435c924cb1e70f342de8872b1e308b491158efa2ce410419d9106b1db0f3ca6958eb87365edac6ec3c505f615cc0a498dd0f994fe622986d927f212a2c74c10102495fbebf788c2b1cf4e044299370b1cb5c1414553af858608949d758e3889a141ac70c6af283921ce0f98872b1bf0904ad555a38c22568cad253ad822e053495f93ad0acd60c62299830b1bb46dc1ba58db844a081274cc1f330d924d632e86591d3224d2c6cc3c305f60544c2258d78ea64ae2c6ac6af24e5634ebc78160b0770e6c11c86873075211e2e0863d1dcd099634082d12956211c132571d80ee5c72c68c6bb06dd633ebc7815886df052c1e5836f24c5633635f8453121161be22c986eb1971f643678594b19319c414658c78d2a4732c62c69b0515100620083f0b1871aec3e455958d360a326c6c6111b19518617a94612b2963061e397b8b17f037405e58bda29e45543b9912ab177028cbf6807b0ae562e634b87beb16f07241894f9fa11e401c0c28f9eb16b250c9c0451ba5b2146c2b958b3a33e51cac41c4e93106627ac58c21f040157463d386c72419196e43e894d2ba1194e32d8652b15f1abcb8058ad8d8e4aba048c06b018e0242be1c6c72f8562ae11082e6b1531e9436892aeb14f055c0aa9274aa93017caa458a58f4a1b4490658a3a18a3f1c0c2903cb1431d249b95881b1020e42c32c3810cf9146e28d851d30ca19f2c4fc69909d260f2c4ecfb7204e0614855589b89d2626622f849cb12f0ebca13589587aa4ea2c49c6c90bf5624647188e8b11f13ecc46c6993117118c24f5889914611fa8e5c74d0d2a1bc48e585dcb10f21944a258858d8e0f7ac41d6d9098d4906920941ab10309141de583bb0760dcac3fd7890e590e361c8838d06020ef2c3ec69f093961ee39f97f085ef045c3b282f70331566638a9598b0f3045c80e54b38eca52cac3bc60307e64732c3ac3df213161ce3b485fab0e3114c479586f8d7e23ca41fc04100861802407c67b051507d60fa883f101d364e6c984e0b0db1ab430687550bd161ae26e80cf0dba61a632a84849dd33ba40d4568380da033c0b29682b0cf1ac436d567380b659cac32c24d049200aac31c4cf2ee96186237846d2f1200ac0ec832e880f1d34203585f920257e2c2ec68d0b9945ee209917ab0b700a420097f0b0b31ac4c2558578da611a433e585580ee0582c29d18308ee3d5ac28c0d70235613e03180610c8d613634086110db1612e26786d8ab535694ad486d88ad74aac2b5484f8542213c2f458498c064822be8c3032fa1611e364876b0bf961163d088d911be47cc97a865b06e94ec620993b12bf15f4612197d0b08707bc2fe58418046009c0ac583f89ce60f622f849eb0771c24479520b8d32482aa53c759294d60e6045869304cd60de030805b05cd60d62298486b067039405058318d2623caa63c2f30629505e122830107560e3a84cc3ab282d36a6903805d287d125e3088da8891f123c24b867ca0bf0f54a635033882640ca79bd05f2132059479b582fa992601aad3c6812b4d60b622b856ab0575b9c04f5829a3ce01dc14758278d021844ad295a90db5609607280a4b04719843378498b0431a8cada581f87e61262c0ec62130371da42fe4faf9f5e42840c2901ca4fb008c93e5819886e605e02888bd09c1) (ReplayFast.packedGroup 6 0x19c4355866b0d8a1b1c3608ce3180a347c11a85bd03e6555413386f50c06251c47e836108b234043a785150eda508a133c089046a0b3cbcd8267071a21141df884d054134f65de83a70d221a6427d87a9140657ec37986031a7a0b847d38673244e3a343de8941105e126c1f9840b1d253e9e34c84fb0de60b84afd822f315a17042df864300c6634269ec22f0c062ef41d386910d321e6c60282e701ca3a343de8941105e240469e89470cf6347cb07861f07e63a4ec2e8d169d1b15fc24f84631a0134f630186991202251c68f85c12436187c33e8ce31a2e1144a5f49338d32217c27d83150c9632bc84c89330de60b741ef49338c9632bcc42909890fb5f6c69e941a90bf34342c28d0d03662d540d090c8862b1dbc1af98ed062a34342c2913a862b1eac43e83bd31da1dbc1af864b195e0c542bf85871a023354231858b239233cc9598b552a4e0dec94f827d022e4c44801900f1ece0a6c60243158c9632bc3d5887d077a31241d282f331da1dbc1af87310eb2217c66a868f0f7a24fc430831490bf1ea442f8d0108c63a5495997c32b120f7c13e8c051f4e44bc14d910890bf0e941798e93062a1e6c42f87f50a2633ca43ecc49074a63b43b7835f2255192e1b78abb10fa34ac1cf87310c96349434191990f6d192e1b78abb10fa34ac3989937177a0e7c17d83690eb21dbcca2835f31da31241db864b1d163a3460297c305ba551c0e4831310c2219449f89332656468c3bb97b91a2d65161b78abb10fa34ac3989937177a0e7c8cc932b2346345c8dc8cd4b26f0e7c34887b71272476cca259158c06482434551999272476cc8a487d86de2aecc9b8bbd073621f4686961b19aa46645aa594788ae53662298d010b16338a43ec36f2ac634943a38abb05f61e841b48759326e2ef41cd8239328a21fc43e882f1146212447189231a2e1a748f283b329b2180cca3952519a9651e343808b236207242f083f3298a34042c5985919c553162be94c4a9b34dfc3a294d919a965161cd9914b26f0dbcab18d250e8e0bec3d087590d4a55143e298ed18920e4c39a993710fe21f4417886111ae248c18997971a2e07243018744b26f0dbc35287c507262aecc8ac94916a96376363824105ba6372c72c6c704820b74c8a828cb1bb639416357b98c064dfc66a47058d326372325c3c106de1cc417d8759326e312438297b910fa1a24325868f11ae345c28893f319a964de1cc8c48908f16fc42358ad8f5262b2906c7a72419616e34f985aaff3093cbfc58578f4e615a905c7a7241556fe06595bea8530074a1453e7a7ea4f9a9f7c75d27dd626e34c989aa9571a34a55554d889e5532a48c74129214ef639993bcaee71ce4bb9593380ba191ac98c4570aea1212431c68d2956074443159138d321bbac80c61f26fd367e3038d9e983b30746158413183563b61a58c48b1271dacc4958dd89f61bcac68c6990dda5d4437952ef8d224bbac35c11720554bfe03192feb0c3070c103584d815a3f1abf0c39914fd5ede36195faad1f0354c3555cfa50a2442a40c3c306e946660a589492d1e4662a1cc6112bba573c47a52ff80b6142289fc1a1215d239e47385a892930bec1e1943891eb1ac426986d88efb506caf397c48e930d2c5ef470585f623d2345cd170c22349232dc69b2f86090416e93510dde1bccc89954686db08f41b645af8d62134cc2645638cce1f121b7c36f25fd0f6669e87b486df158c1ec894b236a0dbc2d7873323ca2eccc758ab08b5f0f642d7874906de1f0a2d7c563129646d432d8a610b5e2e6a32dd4f72f6d16be17d834b31d9158e1b796b707b30f6432d9931073e29841ec865b07320e7c398894d11ae253c417836f078a1d6417d87a114fe1d3c2d78ab10b761a248f9851112462ad43458aad2902158c5538a6f05ba6342345c65b073e1e8417d8759129a0f141b788d7073229fc2d78ab10e9e253c4178923156a1a6c39885bb23e6144434487a7326629bc12082dd05120a34c6881c9326e180cbed45af92ca1cc48dc85af154e520455643d992960f1417d8cf107b233fc382851329490f66ca2874f129646d455c98eb177627f41b7876f0a2a0f643998d1528661a84ca384092a02105491143d98a2a33c4ca2874f129646d455c98eb177627f44a688d7129e2404417836f078a1d6417d87a107b2162c67098dd0b5e34542dd892323e6348c3be83450d16181c4a4468b8f4e252c8da894f1a3a1704360868b239248340a499008d1734543d3874f13fa334c345810b18066184be1477d91ae48643ac833f0a621df22d7c51524125f84ca343d98a2a33c44a591b5157263ac5dd89fd328a25443f2894d11ae0dbc1e287c70eb20da468585430ef21dd41a28603328e3454aee86071a46347434d86c10dde1bb416e84c907b2300c2d7913f02ce5d2aca3c1e328661a848dc8403273a5eec18297892502091cc148572b28b0bec6238ab906961cd4c76594387ce1032a52d1b5250a5292ca0c74b2c511df63bc877d0e66180c9048d14b25344ec89b85a5213558ee34d86c72c7515862b09928b27f1b14263593d89a61b72c9dc6af0db1215e42b82d2b2031e9c1e282fb2e960dd461582333201634612086c726a21a9c14481df051a026cc96853f0eea180cc68979eb2731e9c2e086cd241964deb8286c70de20b1c07391ef013e))) (q (ReplayFast.packedGroup 6 0x466630091990bf954462079510b0d318443038d18b0c73ea480b81852135617e0d08aacb0bb163c66b52538c0e57e21fac3f707ea494aa49c15129261c2c2b3584b8a2605442b64199833215b2489c39d12264bb499553c58eae104c35b93c4a247448ca0b419991be20940cc582db21a236a9f1c39f27c54bae3ab92eaaa271ac4a89441f8886107aa91c69b2a455fbe34c84fb2f9f118c24c57b9873e2aea891d12321315e4633d8498ae2f037c15898aaae1f044c63a55b7815a3dcaa04c1a1281155c61e88c72aabb0f24aae53c58c0e4f12aaec3cf18b5544e308984aa8034aaca0054d981163d72a5fd7cf279952861b78c7ea8d31194b0c4a4587a60f3c522542d81ee05629e9c6a709314ec63a998d729fa57729cec75d15c54d3e1e38370a5f308f4c375241a482159a95ec94f29414ace34d97910de5206e451881aa4ef5fbc29e4b878c0a2e1a3e7c6af0f9d49c630295f8a44f1d849d851dd8b1a33f28e5d85f11b519463af8650a3434aac8ed91a0a3630efc84c5199888608ac3235123870e4b84c1481d92505400e373867c9f4f1a64c564e938d0661b4af387b48e9b11643a64e8d8ea6544cc6b4da1a4d6498a69ec60d0c0a3682679c55314031d043c849338e7e1b0c3b385da9247635c26c91bc90c71104210485f80fa0562426c4b70cf9176e34a862f2e1e4d3c2ed86ed25f21e3a41ec8eb24ee51a43e791c50df219249e9483984be3d720b1c07d02c51f863a5840b093658548f547df89f6126a3bdc44d2e2d1c462be87108e9b1aec9e647118d26022c8d7470d92761ed2345c57f1089195e3a987c88c2b15dca0d42a98442070c15481fe895b22bc25645cf901a20f4aae44e380d602ba26bc27d2f35132e39e87be88ab0eb4c2042a1827a485a0e6c45f09d21262089c1131a56192c65781cd31da3124179956315760a849bd8d1688a3028cbf68251071d104605180a5069f007c198c05b021d0c560f98d1e85ab1e7c9c285130e190a8639985c70d160a845de83af2d6d0a861d08862839b0eb4b6d417d81162ef2089c113157505e627486c52579044e398864b195e1ea43b781131a4a1a0c0bc82d5177a0914353817d0f6a07344a08ce31202486c68f860d1d32211cac38c0482fb05e43258caf0afe34048e4815502fa33cc5aa8125074a05cc0ba811718923fd4782810d23e907360898d250d061cc43da893f11ae21844a088e302263494358864b195e0b545de82450d0607340be979707263124adb82a085ab0e9c0be4267849650b20bec1131a4a1a0c39887b7127e235c0bc875902fa5e5c3ba8c490a7e099c150cd17127e235c0898d2502f205f4bcb8c490e9e1cc43ac8777021604344a0882f0f36248cc9283310a2a340408f857f2081099e9cb8d010afe54948a9417d8c064dfc345417982263494341873119aa161c9c089411146212447181791a1a13641338bbd074e022c242848902fa19741f986030d1646c40e497ac84cf099c66a417982f233520bed8690db105e62cf81131a4a1cc42c393811282238c42488a30d0628044ff994702f2338c2c58d0104ce2ef41d3808b090e12141f984dd09ae05f4301868b0dae5eb40e4826282fb1cc42c393811286207449f88d70eb21dd43bb817d069a4ddc6f742678e62161c9c0893f11ae21844a0882f0c9632bc3ac81cd2f2e1ddc624834506021d3c1d5832f273a07242e78d16839b044c39886030d166454350874b31da31242ee82f3074a62da0bccd2524e21ac42679863177a1b641f9860332821a2a089c7310f36192c6578a0113fe1b5418a885f04ce3354347858702f2347c2e082a1177a0e9c04587bd128224fc4a1882f1146212446b881d05aa05f41a78d170b765f6c22a985d039a073c1fb874f19e6651c242841119c651d494684d11a024cd43f08515307220e4a118b55047607dc228961f022617d47ff44519eb660948914411874e162ca3a8d00869f022c34a874d0c3e0d3a16ac08b0c060b5468b86950e9a0d3e8e685dd07e607248ee42d58116185430b82d50b965314a6c848685ab022c36a8a0113fe1d6413191b10cba08d424280d919e64cd41a785470ef10a8636085c119aa161c50183ab282e1a6c122921d029260a40ec92831a0233cc289982d046f4714c5a417984ce0c543258caf0bc605e45de83ab282e1a6c12298290392078c8f78d1731ca181cbed8c0511de22e4be2417984ce33542c3868f10be167c3258caf062a1b543988a03140227fc3ac83a701161ef44a0893f128620bc45188491202235c40e82d519c613c436282a1180a08dc68b86072fb6073cc2e83f70b16340422b848502fa1c4406b841102f105f63ac834f0ef604c40be42378496022c36a87a90b7e1a543a698ad08a2121c24283f3086255c48e681c903ba180c13191b12906036432b823b046e03c427185e7116e0f943ef42d58e62099c66a868f0b0e0e9c3de89411202213468b869504ce33542c387310d1e0e9c3de89411146022c229848509a2132c243879b0b7a4a344808849062a1b543ac874f05aa345c426c6072bf233ca208c14d16a90b561f986b70b8e55c48e681c90c06098c2f385e9082208341fd82d510ba2252422c5132625099e49987310ede192c657831504ce217a150c2352f8a251c68b86032395099e5de83a70d2213ec3cd87ab1a7a) (q (ReplayFast.packedGroup 6 0x225c1a38e9a90ab3124cc38d16868f37f41a3841f1d161ca42df85c10b8a1c4c01b83370256397c1018207057a47b48f78209044a378473b832f1d4e032c4db8c5118aa182499a4347883e3a2c2e085c5061a0d1c7428e5f0406081c15e91ed00c208946f08e771d4e048c6fd8855242e385242ac073031665f442a4e85883e3a2c19b8dfdac3e37ea44bc8971bfa59f46248bbd07422aea6fecc491a560e9455d4897ad320c5420f86750e5216fc33185c50e260cbc0e48a03180a345c6fe860331da59f46958689335a5f6c1469523112e0b3c69289190d5a1b6a6fecabb135e107c33586730cea1ca43318dfd195e0e241c792e132ee165a6fec36907363a145154df79bee38142f28dfcaca3383c6f883371c25398eb288e2a862b17042e28293040e0c541ef8e62b35358d40299752a6ab154c9aa4d9d9b3a3b9acbdc06300ca0d72b10c73726ed559ecbd8d249b3f58847604a1daace38e220fca1d0a4e287420f8ee726aa3674cd596ac9b3b36742df85c11a42367c6d357b9845a19cc331849f01ca488aa85d50b087610e4766550baa163b62bafc42f085a3b62b4cc5c11a3d588676885e51cd1559e71585e51c813ade75b8ee6aa331a2439b975f283553fe09f941ea5c717042e296209d6f39c42f28ec8943b5a8c50e4ead845a5ffa742d67d177939667738ebf0b96396251fce371c81287620f85bf1dce3afc72c85cb1a2d26beb878d28883f08c420f963106ba26bc1948a1c945732bcbdc8d2a943b1c4c33187c11d5a19d43318d2b335a2aec14783a7177926be20f82312c62507a20fc41f1d6e26bc33586730b8200f40218a3f098e28749718a2a935f107ca7f863904621c6c3898a2d083e53fc75b8e850f1616e218ac31518e9107ea7f86391d0a1e2c2e085c50462080c33586630de648fc281841f2a32488c2e0803f139a28fc4d781f3145639ac6fb85331ccd5466742866b0462198c379867526a24924a7f8e850cd61c1411886630de6140c33a85c10b8a080c16282c7247e0d6cb2f95192ace0f6c33a872927160e3aab3c6630e261efc1de55198cc6637276dc66b0cea198c17082c701c21bca742ce851a193ade2df85c1089a5a62742ce850cea19ac2e085c50462080c75b8edb0dd60b1c25c859a9db73adca7f878b1db65464cd44eb7a9fe1e2c2e0871b0b7e4edccc0956723e23b6a742cd0d29fe1e2c2e085c50462080c2df813f06ba3adc60299b91db639c42268297276e1bac74259bb995e0f0463a4eb787be3adacdcc66b0b7e198c2e099b9276e66ec37980eb23e166ee2df85c1276e53fc1ad80e914065642cdcc05f23e166deb7e809cb36b113ccd859b38462659acd8c22f2a4166be2df85c532e566b650186750e5258d41c797b9195d66ae33585bf0b8601941169913081966a633586630de53a766df8e9d08ee3a82cd3c0eb0de566966da8e2d04ba38a2cd1c2991c5566861128200b33f3834708825d1b650c3e7148e2f061e38c2ccec44f2a41666e02f805d2a41666673a8e4b04ba36f2ccbc21504323922ccac71b0e261e42cc9c493081966462df85c5044e4c740f3598f8d1e66362c087ba9c6f38dc714598b8ec20b5262ac5bf0b823152b81c22b2e06662622784a298ab31443028c5487b30f642e65693ad263b7acc3c1d11779661672c8e8504ba373acc1c225250d66062df85c132ff017c02e8640883f17042e1841e9b3b17046ce597d8b7e170468b86051a3d65ee60282d1177936ae38d85c10e261e3c7738d9d9b3a18443028daa9b3b16fc2e08d9d1b4565e636b8e84b2ef1c6c38985530f2565d62df85c504ee65ce11381e6ad573904b558e2cb2e31e442279322ad8303f4b60596f8e3616fc2e087130c7a0894cb6c79132d7113c32056958b82170c25280ad082610946f14e6fad2a39bacb4c44b0a19099611a8264b2cf1134a905965a392118c34c8499094213fcba959638cd219c43775961b2c241540b58f20b2c305a40b88f12b2bf115c22c8cc2a633112c98c595da10e3c8412e9094aa071814a81595b97ee0b445d75959a19246442d3918ab2af447c870825d1ea96206c40838ab2ab05c47a159538d4218849b459518b4a168c8c3541f864e0d72496c92d119a57e29a2c513283d239e2bb88e7250a1f8c9a286fd322d4b363628043007a117c96655af88a656ba32bc6bb0cad17fe2ff8ca6b29f1b243b5883eb0e7189cc3948e1874a64da2c4c8e10b11653611181feaf771a840ed97baab6b1a9cada5343a4ea1e9c3a79342b2970ab48cb575787a65d5aca4c09f014a1a6cb73573980865ce2bf2d2d72fca0a9a4e3c9c724a1503622b940ca6270e7411c83c910f31af443c4707a5561c1c989592186be44c2c8bc57b2701516e1e1945aa14316140d090a086eb144cc9094a506ea252cc8b5947887e1082c3fc75d24c549463b09250a69f1d3c3d3867308de61fa76aced506e5122611e934e890312243278480aa4317042df864290f321e4ca386ff2a41651e93186f910f165161e29606b26f1a0c3db59158dfe0dca1f5c6010bfa0facbe0590d8e9e54e40ff8223065d63b611581e6b1cb0c1c1278390b16f5b9c9184ff784ba3fdac5ac32f04465ab2806d01f030a3ec27d2cfa5030a4032c55d28b05d161bebde81eaa4a31adc928586d8a261d74a0552938d124a4a891c3ab2245) (ReplayFast.packedGroup 6 0x47d407844479dce65e476940f1814e1704ad085f12a82270402c8427088a111c9ad80f101ea51042cf86630ce6127c38987bf1a5e3b8c0b58db11b86371c0c585331c1134be39386730ae6386c70e8e21197f129c69749c18ce616fc33185c3081a127c07589c1143f16dc9a549c18cc619cc2df85c3081a127c07595410b8256842f88035014e270402b820926b603c407a8a1f1c3e36cc70d8df1085a00b4063812d0a665cba50fc0eb143e05ac6d88dc31b8e062c299842d2aa6382250fc0351d8a372476b8e03005a031c216818b025a4e54b6a49c18cc619cc2df85c3081a127c07595410b8256842f88cbf1ac6019c50f8ee3008205b40b58dbf1b62370c6e38db9064e14cc6de83371381287e39386730ae600d470f8db31c3638846f8842d005a031c0ba812d0a66385450f8327065a15e47098e0d042a37baaa0c7270b7e170c031806100aa016c0a2954108195686053866b0ce616fc2e1966d098e1114075840d2d1a0514ad0568d8ce619ac053966d098e5a262da936aacdb19cc2df86630b8610f420684b3093d58c635a95fcab431c9c03080552a8364b46b151f581c65db26b1c405027a5bfc0874d2f9ac634d42bf8d2e9ac715f42c38d629af316fc2e1844533250f6639b868907b104de09b930c935700fc07e9632892716c4ad041358e361c4c11799b1145a0154c034007814e3afc38d866b0ce616fc33185c30e26149c07b8007026a38f471f8e3b092649d4b1a98011b6a10340ba8479089210f47188e41098e38e4b7484a71c5e1e4c3b98d32892738ec71e80a70cd619cc01f80431be6131c4d58e38826b19cc2df86630b8604f4c0a840d23ea127a003c5270b7e17042e18445081a124c00385f108e604d42da8e42826b00d42df85c51d6a38f46da8e3f1c7201ac0638175085a38c4b748e2f026635e40308135021a07a46f98e29332a14ccaa09521119e5cb47204d799d6a5ba47178133085a00b490b930d065a37cc7148533042a55043cc88cf0ff61534135876f0ee638b4b778e40800f16fc2e18445081a124c29384a509ce13ac27484b32c9e1c6c3898e3d1b6a38fc71c802d00d6031c0ba8e312dd238bc00381352c6237cc72087930a661dcc6bc4007add238bc099842d006a17042e29217261a0cb46f98e290a6608543cc8007100e0cdc0598e2b0526081aa94d52901195946299811aac734edc6794bcb979664d45e2547d807a51f2a67d4cf2d11546e0a094fb8896157276dc0f524e9351ea8d8d471db54cd62df85c12d4d47b62d281711581351e2bc857d1a8d3b6ea8d8ab895170dac19d8a8a95e3042c93a4abf95e2160455f4d3f8b06161469f4eb5827a4daa753c03d1d4d3a162e085c3328d398e11082b1250d398615a93ba9cbf11e404a4e578286601a70bc2310f16659a6fec03904221faa6f0c0752461367613094fa9a3f0f145f74d17819203546ee4a1b844a659a48fc71b0e2665bc3c748558c0e5a32304cd1f083f05fc0c08dd2832f18240cb83bf123e301420f885518ea19ac33a8729058a2d541e18caf0712286c68b4c55807a0104166491f98ea247c0cb441f98ea065c20f891f879a2d5220fcc05032e0efc33586750b82107c8f782c5335e0b7468b441f98ea065c1df841f21325aec657441f883e1ca4389832f10aa065c1df866b0cea247c020834905923a9c1c883b8923f107c3948713065e21540cb83bf0cd619d416282cd007a247a42acc75032e0efc20f871b0cd619d4389967d10aa32bc1e08a03135e30143c789b7058a0b3462a80df1b3921562e2967d0b7e065c1df96e503d61c4c63a841f0e3626bc42a878f0c06392c72b8333136e391a6cec71b0e26367248fcea7123e0ee20cbc19718e90c5633586630de603acac84197935e0c5460281971406345c1a48edb0e361c4c20f8d9d8f1e1e440a095909a2f107c2df85c1104218f46ce48218e3616fc2e0871332e21e3a1a4c5c10b8a088410143479cc638ba0cbcde11cbe3a141ed8de11cbe3a141a486750cd64d441a3837b18922d541d58abb177a065c73088210cd619d42df85c5136e63b4cc09631058e06bcb6c961f1c2e667a0cbcabb1bfa16fc68b87371bc219d43358b551cbe34340d981a11c8226dc16380a7032d39864d7841f0e3619ac331871310421e44379863b1cc1397e30188209c2f66940bf81651b6137f66288d2a9b570374bb64d1f9be6062c6eb4821883e1c6c33586630e261e3c3778d9c869319d43358de106920b1c304c9b71cbd0d262df8d17061a31441a38de10c120ef415e80a70e760d2468f8197836631441a38393083e2d546958abb1a1a1a242c281a10f7a38bc7158939066e20840cb4d1f861a37f46924349861a31441a38349077a052420f86750cc636acb2f828b2e0a2d5455d814d23923402304c34902920c3462883470cea1ca41c883b686930c3433a866b1bc24d446288347083e16fc2e085c52c4a385c1638203136e01740308209242e384c6ea8e111c460d2401a83bd035e65f468f8d1704aa382c30489ff2cd9385e7538e17057a5942753c5c50b8601f474dc0f700553a2e1bd83b69d0b19ac33a82c5136e3ad272fc41f0e361c4c3c789ae9bfb19ac33186ef0e0a597c4db98dc9bf708e4c7e4de1862a301262ad981300931463319638936f17042e28897844a080a1a3c3152d32))))) (q (q (q (ReplayFast.packedGroup 6 0x592445d88c902d2387c70694cf1be1232676b8e55299e380a45dd54102d259e242ecebf0e36112442e8061027e4704a90485d9d7e170493d885c916710dc27093210a952176003885d026216fc2e18ebf089210342398d792cc222cc7608ec5086e22ec02b8209044a08acb1a8e671c9e386c01c802f02d24c92459c85d0b7e170c75f8449081a11cc0038d792cc2066c45988c9117638744d596351bfe14cc2dc8a20919310b401d813100ae082411596351c1a00bc6f785332c3e37c2459c85d085a00ec00381310b7e170c75f8449081a11cc6bc9661116605a40b38ecf1d4a4d5472a802f117608246f7961f272922ee2df85c12a4219043b786d5138522ce0a4842d0076001c09885bf0b863afc224840d08e635e42e085c5116622eca9086410ede1b54b28803f01ea5e2c96448bb841208ac45d8e50916710b401d8007026216fc2e18ebf0892103423985c111661b5427289c3116e1dbc8eb86432ad6152c10485330f32587c0178df4916710b401d81310b7e1704320863d041208ac3b7854f1192233c8eb8eb9258a55fcb71802f1bb121762df85c31d7e112420680071af259840cd85c11d9a3b5c50c96351c3e05a44598ec3007610ac42e8641276e08241158e911ca622ee0179324916734bc75f485d8daa3afc003819b1af2598422485bf0b86103450c96351c3e3b3423986730856139445988bb1d722174b718de701b65b64964975104aa082416b8e7cadc70604b714a199d9a00f4021964b259a379c76184a70b722862b28c9c31c3a3b04b288dfe90b706b442d82d2afb7001c0988ebf08923974baf85c1026a370c01d842d26495e86b468dcb1b8e37246db81310b46085c6f741b99b5e371c6e48db11b863a9c2d185331b6605fc0dc575f81aa033c6dd56efadfe5bbc3f58a31011e5cbe6e385a31b915cb6baf8ec308763b1ab7fc13102523802b77d2c50fd620b451881a9011e36c40bf8db2adcb5a34b378deb1bce37a46ec8daf1ba6378c21d81310b46085c06796c38a6637bab5dc6d71bba129c73c56b9807600e473356a7a72a3b12b4cd2c5105a06a4b0f841ead2711e4ba14e91826204bc748568d805e00b46db5287806a001c75f85c1030259b40d48293104e20b475c950d094a17c494392c5005e3944b718e4ea50f08249438e72acdb06047749792ac73035cb5c55a99c463b4470298512b433b64b618ec6aaa71c6c38987932cf25a4c69055419c3e388c3b98e12837303cc7044007800e06e472154418462488a9aac32d2cbd06e675f8ded2a8251e209ac4b50be102ce33585bf0cc6170431e99b10de5001e75f8007016606e409a4cbf8d0256a20dccebf0ce616fc33185c301e204f4a20840d093e038c0dc9441027a170425285f10b7e554c65f871b0b7e1704b1c9354aaa7198c33985bf0b86103424f80e30cd62594c6854418b8212942f8866b0cc6112453894410dda5932a20c71b267132fe31e964d14e33b442538ec6826b170425285f10b7e170c71c84a71c7611146bc840d1b6a11cc01680c72e861fec8eb85271c7a10b4b0f8df30a665ea40968adf04121534307876f2a423902059c0071d7e02cc09a8d2f1c7104d675f85bf0cc617042e18135088a03ac6bc840d143e5684c1f84fb2aa62b54569935510aa3b1a50fc5c10be235e4b3641359d7e34bc339866b014e131c75f8135143e550475f84490b7e170432089690b861034339960d2591287e053866b0cea08bc1128e791cce0b1c14c8a70826b029c33586730b7e198c2e08d2f098e04d476348058ce6198c24f40b3800e029c75f866b0ce616fc33185c1081e32fca2080b301e2131c768813595aa2b4c30286ed15ad03c62da8eb48167103c22480b3018e032c0788d791cba36ea059c5bf0b8611242068473081e02cc3fd9743100a03c622480a70cd619cc2638dc52a8225a425d822f044a03c473d82991cd102ce2e185bf0892103420780a7143e04d4059806b01e2201607595532b4102ce053840f026a287c2df85c308921034239871b0b8202cc4028a31011e03c4075955323e206dc03091c10c855686aa081b0aaa71c6c2df85c10e2613ec2db863d276e1e42078c4490cd619cc33a84c71b8a25a4aa08a7101e212ea09ac4490269287e22482933306287c7348299026a39ea50fc293330611246bc8e5d143e00b46dc82991b7539762df85c12aa5287ead080eb0526660c2e185bf0892103401a8e5b2d32397410c968d143e39aab4cc0eb0cd616fc2e08143276e1c140db55a181d616fc2e18449081a00d414c95a109f61bacb4c91f11ce95a66107968d269639f2b46c42d2f4156862df84490e361704389863d276e149c3c854418b7e17042e18e3b088a35e42068db508e600b403580c7011e1fec3fb8eb901660a4ca2099831c560a6471695538dd64c8aa20ce412882149c71e5441885e00d4ba68e2f2d4638a410b97a92c3e37ca9caced70a66380a65fc007197d4d6e55e80a50af659f456d4d638daa190265fc673081e19ac05384c9098e2aa2078c225058d001e0538ebf0ce61c9c00380f11c1627046bc8e3b019a38fc2b985271c7a168421b8cbf08e634bc71c84a709c222cc75c96e32c3e1822697c5c124f532fe6bc8e3b014e19ac33985bf0b86103402f843d014a131c71c967d197d27067058db502d638fa078c0071d7e) (ReplayFast.packedGroup 6 0xd9e07a8ebf088a04242df85c3081a11cc0198dc7000e033c20f8a31105200f40708ea71c3e0d9c21381271d2208c49644427a45a001a1b3c17f0523587c70041099d7e03d422285bf0b86103423980331b8e001c067841f146204240168ed905225cb4a848e6b06ce37f220fc08f2e8601b46f38ea71c3d0d9e6e386750cc61704b488e91064e5a8c1478ea31ca60984532429181ea00cc6e381092e5a3b64761803b000e033c01685bf0b863afc222840d08e61c9c02083671bce03847538e631c3e39f4036821b011e5bbc3fd9625052264b21b3c0cf005a17042e297430ff6080c148c20904463a44aa54109943e3afa07ac033000e066c3398663093e03d40848ed71b8e11e42dc91ec8213001c07a80d71d7e16fc2e18663006619cc24f840d087a112421380632cc204c4084854b119e475c415829106ce107c0b8816902e6370c6d98dbf0076485c19697a0883f3724762802d02ca05bc01d8e211d4a4b14b74821d1d290d9e06b81ac8523001c06b8ebf0b7e170c3318673093e103422480592c6e06b2084c00701ea3afc2df85c30cc600cc339849f081a10f4224842700ca018c084961f2b4104263318673093e1c6c3898109043a085c14883670f263a540b88479266a2b221b3c5c10b8a5a8c1018e72852336dcb518dbc82130a44b3085bf0b8a0424016968d2d4607a46de830d0ee64b02148c1232cdd042609880d72cc24b143f588cf1462153c3b7810905225ad41b388ba852359840cd85b92cf5042675382911d8a370c0848de2852314cc9868db11c06374c084c1712d2503d675f85bf0b86198c0198673093e103421e8449084e001cb308ecd1b8a3b447608131005a033c01d810901ea37ba084c21d042e3a3cb518e5081eb14ccb0f8dfe8067001c75f8d790066031406b80d52c723b3c73d803d00ea49d49188ea102e603d46bc8ed1007a01d493a97051af21c6c3898109080a479cbdc87932c9903d61178109259100ce42e8ebf1af2001c335867301ea3a9c4d5963500865a942638473052200cc6f595a114e2285a019c04313565bfca859661083e1fc401988bd11a613947668ec11bfe183e299854a806700cc2df86170c0e183c4ac80508c2f00cc2df85c1146e256c30b80508fe316fc2e086110c1a28da20fc04313565bfca859661083e22f4469854f1d9a379c76184a709c1107e339866b0086131c020803313565bfca8596610cc6170420f86f12d3601444ab895d12b65aec6cf441f93565bfc2df85c529f2135c73988c900a205cc0178e4c8523010c02085bf0b8225cc4b8896b2a12367cad086070c0a270a07ace671d7e35e442e950b000e59843f896a314325a44b12810f23ce0a449db876f01ea2bc471140f59d7e35e4a85800701ea107c8eb854f1c02394c01b802f042e1e6220fc82b035205fc20f8dff2e0a11ccabf4291800e5a44a85966103363afcb248af102d20a444644af18b82387c7068df1005e085c01b8def0a6649ec70d4a198fe2001c1938a19159f4e540b481671d49286633187f12d461c9c33985731d7e35e442e950b000e59843358a190de208b40728d2f15e204c4b7f8ecd1dae00fc6ea9223325a01d421e8de7098e3b0c253935b159d2bc633586631d7e35e437880e5045a5a8c00392871bca39cc578803d2e0a10149114af19bb22bc46ed4de5845a598a697c22d0b8217147118e1f1c1a04c410b8af10406383a578c02f15e128663f896a31d7e35e442e950b000e59842e085c51432388c70f8e0d2c9a04c4017821706b2080c7078af180724c9250cc7f12d46399c75f8d7910ba001cb3085c10b8a03d4b268359040639cc6978dd52dfe2bc401e80331431375601f8eda9a5f39cc75f8d79000e007c03a969f1432047cb7f4a19aa16001c9438dd9005e5a6207acebf1af2542c00385c50b863b649908131007e03d4943802b00ea37aa3f8cebf1af22174a8580072cc21c6c2df85c10b8a170c38987931d2228643f88d2f276e593401f80f51c4600ac03a8deb2cda4a1c14994f91d0262c47374d2f800e3a4475f8d792a1619ac39485bf0cc6171438986d50de253e4197923104fa01d4c1284731a5e37946fa47f19432217475f8d79000e19ac39485bf0cc6171438987f10daa1bc4a7c832f246209f400c98252c6e11cc45d8d2f02d23b3c4e18ed68fe328640038e911d7e35e442e950b0fe205a40b38ecf1dbe3a547529553043a0cb4918827d1caa01d4174802f1bd20a4c01a945d2f251fc650c80071d221c6c42e87130f263afc6bc950b2cc2388c70f8e1d1c42384caa08173043a348470a86d7065a38447069231005e01d46ea80350fe25e7250cc0071d221c6c42e87130f26399c75f8d792a1659842df85c52c4a043c8f393b71432533c0f58283272b38840b98e14a3cf007c6bc866b0cea16fc33185c50de24e5491894f92c3210148f354cf800e3a4475f8d7910ba542cb3085bf0b8a28640b4816703d60a0c75253b7ac9a4c829cac01f003619ac33186f12c3203941718066a643001c75f85c124f656a2733cebf1af22174a8580072cc21c9c2df85c50b86018c030805500b6049c206992d021211ccb12920f2cce07a40158075143237947118df5a50e37aa6f2c71b0e261e4ca8580072c9a1b5469792871bca379c6ef8773138534be70f8e1d2a82270a50cc0070336)) (q (ReplayFast.packedGroup 6 0x12c06286750e5238ec06680d91bae38b473196d91bc238acb3e8e31071e02ec719833b06d6317a0face0b0c1216fc5c141f18b8a170ca3e404b809607c40fa80d10276068c71641f583f207d474281f10276031400383f30b7e17040dc8291069247c46f98e3d1c82287471c85331aee5a8c71b429183f206e40fa8e8503e204ec1a482911d6a1c6c38987931c5e170471e8e41143a1dcc649429186925ac41a341f983e2012c069813b018a593c71d41f5818a07c49a5813b1c8507c602581d70b62034c76941d7800e0fccb35404b8096370c00383f30e4e1c4cb2a852c809736c409d8db5009614cc6e385b3027636d40d1c13d018a06da025c00707ca068c6e2813b1b6a04f402580c5000e3724bbd92b11b8d068e09d8db5018a04f4b9a413b809e031400380cf0192068c09d96a91b5e06e47318dcb1b7207ac6e183e50bca075c6d897a71b6603cc0bf81f10832204cb3841f183d6370c00383f30ce614cc6e384b90b62112cb6541d7819e04ec0648daf007a5b0409d80cf034603246d78e631b725aa40dc8dcb03d6370c2f286750e5217046d981f11b7e0e3c653836b03ad07c609d80cf034603246d78e631b725aa40dc8dcb03d6370c2f280070b7e1704cba8db70b96343a0ebcdc1056a5da209dc13b2c7200f403a96351baa035c09d8dff034658e47318e691bc23a8406286750e5238741c7816701762a2c75940bb80ea02ea09dc1a306920324b2d813b1d0a378c00381a3037237ac2e285bf29f237642e5871b0b821c4c6ed85e503ae07c43c68d9883e308b43b796ac83af379c6f5871b0b7e170438987931bbe1dcc6cc413b8192596c7428de3000e068c0dc8deb0b8a16fca7c8dd90b9603142e0844b0276374c1a48ddb0bca28dc98b8ddf066e324209dc44b000e0324b2d8e851bc60f940d181b91bd617142df94f91bb2172c02780c5007e04ec98b80671bbe08846ed85e503ae22541fd41d78376013c0268841106a223c0fc81d7069618720f5c4b50b82170cbb741b9889a39720d2c1f50231068e06a975f1a2e035cb2d8e7a800f3afc2938006826b10ac96240bb856a02ea084c0df1cc103d60b28e9e80674b8cb5c4007800e00cc08481352e5e05c40b2816f1c423a94b7480f50212001c09a81a3034a068475f85c1005a05c40b28ed71dbe3a54710843b0ee608747538de9006a01acba68051258a201c46988752e2215341ab84a5061a17c4b1296a6826b04240038135005a033c0b8816502de3b5c7108ea502623a9cb748de91d2a00d407a8edf08761dcc10e932681eb001c08481711d7e03d422281651c423a9c6f4806b02de3a94b748e95019e16fc2e1840d08e639744db93551cfe39b4ccb8e550532097442b826a826b00cc6e741099d7e03d422285bf0b8610340198007021206e44db81eb03e237242d18291026a54849119994826b3afc22280071b92168c6dc80391cba36ec106975f026208acb4697db264a36bc2168299026a370a0f8c007006603d475f844503723974baf89b7021204c42df85c3081a11cc2e0802d03e2190431e820904560d9c2cf85a32a9e39fc7368e55007209742598dd1085a3b121b3c6750cc60a2c3b7802d000e5d7c09885bf0b863afc222840d08e617042138039083e4c9c57a842d09ce17c41b344279cb6391c12e8a60883f00b4003975f026216fc2e18ebf088a103423986630b8200e4993842d06ce17c409a983f2c8504d62df85c3088a103433586750cc617042f88135307e0b1c53943679cf2393c12e81ad0ff202520f8c603000e04c475f84450b7e170c20686630b821c4c27d84e90f7e17c4b5c836715222bcc5688afb15ea1d8c35b86890e6e173447788b90bd257e42f381f1085a37ba1b3c5a31dc507ae27f9980837304242df85c31d7e03d4222840d0066001c2e085c50372017407680e11176080c0f583668373001c08481310b7e170c75f80f5088a1034239871300661c6c2e085c50c165d7c0dc820325c608243c98617084e217493d972d2cde1fc4753841e90bb06e42e085c50406018409141b98c1604243898ebf01ea11142df85c3081a00cc003871b0b8207ac6e58dbb06ce185c21d803d014e04d43c981b924460d64b1241ebad36001c019975f021204c42df85c31d7e03d4222840d08e617042e2802d2c3e49ecb9696b90fd637445188255011e5d0c034806d10ba49d408580f703d6667a42ec5bf0b8a015c01e81e72dc9182e08480330b7e17041a4885d007e010c4b9897112d637dcad085330c1623246e1485d869204243898ebf01ea11142df85c3081a00cc003871b10ba232430b98f10f2523261a48007021204c42df85c31d7e03d4222840d08e600cc2e0802d019e587c93d972d2d721fac6e88a3104aa023cba199af00da5b947538e211c46168c57844279d02109c73f48bb8b7e170407684ff09fa3a0473f85a32c89217639385bf0b8a0824739992d03d11fc601685bf1ba21e6412a825d0ff642dc74f8e0c8c2f372c6e484278b46593427d8af8883f00b42df87991ba21fec12a825d2e8642dc6ec43678cea19ac16782c70b7e17046e58dc91b5e36e42d1829914ea29dc539860509f629e2148d64b09f625b2084c5bf0b863afc07a8445081a11cc01980071b8e033c20f87f71d72042472e8e7d06ce379c06789b71cd60a6427181850521) (q (ReplayFast.packedGroup 6 0x26e496e894f105e252c3f1897112a21f9402a801b00325c540ac89cb142627544bc49cb8f8a0eb40874971a70663e42c289670d0612641f9959b12e126e62cd8043007a165c23484c70d9627c24d6c7471371249e2cd8a03008600f42cb898908d2131c365872f0df2249c51992b912a21f944d68a3d1372283c4ea8972935b1cdc6ec8a371bbe283a493c6ff0b36280c021803d0b2e262423497a5139628844d6892707a6253490c94851389272e37c8a0313124ae44a887e51396288c50389d512d5288e3978597137228a439b8ddf1445275626c85831bc9272e37c8a03257225443f289891396275426c8de50b0625926ecc4d90b0237924e5c6f90b36280c95c89510fca1cbc2cb898908d226e402a805303625c540a489cb12f21cdc4b8cddf12e1272e021803f03425d646ec85851395376685c8ff10a6616aa4dcc59b008600f42cb84691bd2127c50189892f4a0154029801b00325eac6ec83af036205641ee89b91bc225926fdc73d0f8137de8208fcb030a43226fad04103163f2a6f8c1811ee137be0bf90409bd70a647e44de98cc2199c2634de7831206447f74de5807a00fc81b8fc1030a16b24dcc3d1079626e26f0c03d007e068421340ab80aa02aa6efc463255937763988ddb8b0e4e02268c131025e1de2054c45309a202a42554dd980a6006404e4dd59dfe11e48164b1f8892102c3214b1b963e2c6c2098b1c9ba756242634dd1849e5dfa6e3c239073a64543db4dc18c962d426dcc179267608bc27486990d8a117cc4f849901ca0fcc003928f315a0b9a2edc6c723de1da4313963b2c3a42dc3a785da9b6f131425f867c9b6304c40b485a3035136be21584371e9918a634c888f11fe17041da91df2c0218a415490b32c1518ae3158edc80ff4d6406080bd0a1a141c03f86c72f01367e6a3971515d1366606781710129364ea798a7e87f70f9421483fa9b23017c02e86449b131d5c35884130c1a23362f388cd095135f68f086eb0c7d03d606780f49af31a043ab8543287135de289857f2be134be2c38a469a2f1d5c2a195dc9a1f160c5234c938afe291a648c6b111c622bc26793f898bf235c90c875906965e5c19e860330852e0e22986b109512bee14d829921ed2be67d08f9b052e3eda472c4d9270a4aac47291be95eb1c9498392ae95e31d3c1d5832e952310cc1fc4a8b96fa2cd41e28b3c8173093405c8086950b092c1624a798d4a0a1c14681bf03d129d60339317045e1e3a539c6950c5e4da2538d15d1e8a11dc8ab46298d321b0427c86290dd928fe018847708624f2250fc3d7263d286633d849c942f1ce4c7c49c38d0663024d5c18903223f924aed5b903a2476c927495b8a8644e24acd10f1e6a098486849578f7e1a941d9491d8b1e1b243b5841d27a9233e23c91149193180ca8e4879879221e245dc58109b2462a44ec1331bdd223e360987290f308f443c488d8792247242ed2b910a7214cc7c48578d5e0f44a0e48418e7e177a41dc6af0db520d634b84ca90271da4313878c8ff31cdc9c147f18e82523a3eec6af0d0657f230ec5b109350c4e1a582f30625185e9c293b525d5182e8cf98d6883f107c25045e98d061eea2a6d2e90cba524a25ac68f274d109e8258f8d1fd5107e22f850c882f1cc4af7436b8b2202f21b3c6911bf50c3e03580c72a52138a148c041007a19ec33782cc83f35d0c2538d9283eb03840fa41f7887a650a0fac43f096a14220f5cc0503470f2c5f740bb82fe04a4b40404d8f461ea41db404b8a4214a439640458c221abc34487532572253cb808e8d105e576a00bc0450276005c0d18df2808b04ec00b8df30096001c1f986730cc616d46ff80cd008a374a00bc017009a16d40d180168157006c087404f87120572026c017009601343318673000e0fcc0629675027a001c1f986730e5216fc33185c50e2607c4087804f29f20cbc13e84993049013600b813d0096031400383f30e4e1c4c02681f1009e08b48f8852d000e0fcc33986630aa21264b7e809e809f35f46ee80cd1cf5013602580c5000e0fcc33986632ce9005e025813b000e0fcc3398663002e38ec0668dd7008b1264b8240178276012c02780bb1c1603cc00b87ab008a38b4065965b1bad011600f8e3f1c16001c1f986750e5216fc2e294f9037248c451f8e31071e05b408596dc802f04ec705804b0b7e17140f88dd7019601cc71694f9037238a41a48e85000e04ec71c83e51c82011402680311c5628740dd80170fba227441d8417015607da05dc04b0276001c1f985bf0b82171405d8e3b01ee58cc0f880410086375c0658e2d29f206e451f8a1d146d02ee09d81ea809f04ec02780bb1c7607ae0668ea71bad02ee02580c5009e5d4cb3e80f702761704b1981f100b201040218a3d1bae28740658e5d1c59013e025813b000e0fcc2df86630b8a1c4c05d804f03e2375c0658e2d29f206e451f87bf03e9013e3938673009602ec00f8573027638fc062809d2cfa006c705800707e616fc389852d02165cec148804f05065a8c91b8e31068e05b454c404f818a012c04f8473013a04ec027804d000e0fcc71481f904fa38b40658dd703d638e41f283f9111a28fc70b8225068e38ac0dd957c852316fc5818d890af216c46c841f98896031404e813b0cea47e471881b9262e0b8c0b68e41061e2a1205dc13b1c16) (ReplayFast.packedGroup 6 0x5344c248c792c217c44f5889f0afe27ea243c68f090d227e4b08393074a0e7c1d389b1139e266c0f191b9048a1a84c1494168be315fc516423f8e82154c024c7670f21011e3179208800b0d64911400193be27dc3a085530ba227bc016858b27e217c44b089d713b6104c00089f3000a274c2c6939713fe27ac3028c0a800b11cc2c384cf1e9e45d422280e70a1100064f789f70aa61d049f8858b0be217444ed876113ae104c35b89610f361eac2cf85bd000a000402380490b1a27fc69f89d30d1e161c22988c722f2284c44f854f073e0e9c8cf890911a22614a51823e942727bc209802d142534fe23184fb0d32127c69bd1f50b71284e5098f4e98fb01dc0ac4c77888a1422509c9ef005e104c93d90dd228a0a0c19683bc93f700c434f874b0816284c8a045d193de27ec4fb85d12cfa266a2e8d5eb005a00c4ab189f313a61a1c9bd89eb0ba223dc4528c0f13ae162c4b094c513bd174634085d0981f00b401884530d0a133c2414c0babf249e49b84c09822e4a548f14c0785e651c2591c62f2dad22fe1a28794879f0f3c45f4a2d805e00c4a8c4487805a00c422b857b090d12261cf84888ba300bc01886050ba1284e0168031081646cc7a48283065a5fc40108025066247ea467c6a1048a0eaca0b81e3237260a2463c02d006260d2439d63f045e28b232fc76108261adc22c8513257612a218acd471a7e361a152c12d2d8506663a783bf2eda47d409e81b3300e017c02e8053018a037407595630aa6167cadd83b50dea587c2f186030c4e0c5438296570de619a433f8a13040663b416383d707be0e143b3858f0b1a14ac70b842306f60664152865f10e6447423b911690e711ec467465f9e663cc423a8f2e854b21cc5a082a516463022152c2350cbe02b41528f6518fa045c69b465f9a5a31dc69a8abd022e0e9c80242a58d7216f4056865f054a31e2439cbbf17462e5458c947b178d06663b78873118e06645914bc39c362f0a591cb23181e301c70d8c0a83332d046308199198d231e463890515722e5e2bd8aac920b161c2be8cfe918f2414463903708ee3c0a439ccc5175a2fd411a8cf119ae2d146748c6519d61e6c2dd8872918f00dc4828031118e10cc0969327041a084c8664a1380525ef420693f092430574487c58d07b524167a4916f228243ec7dd916b04be129c14c8b96918f45347ab8fc52202614c12f82991729230e02a81ae917f07cc1a042d78256216416b48678256284a3b8c28d048e09140ac47238c5e63b212ecf4304ba435a2f1c6c3310911c604284708683494493c93ee867f0814a2382250f2906660cc81ef068106662f18ccd0d921e7c08b871d0a221d94c0e86011996103c29e88bf067e066461a433f8b761cec179892083330cfc0cc8c9a8683178c66683cd022e1c7428887150eca1c8cc49840f0a7a1e3c463834510da0d02391c5e3199a0f343cf86270c42333c665833f19361dc496b82f30e451dc62dd85110eca21ac4338851121e2ea4b018cd30e6e24841798e511869178e1e68293022e1d942f181f30ee217aca288cc30a7e230c4a3890510da0d041a28e552ee2334272ac6b90eca0f3408b82930bc607cc3b894510bd6330c461894724ae25349318cd50a86163c66448c38a7e0dd438e87150c06230c1ef858f0f1a33242a18cd09187180c29f8ffb288e5664807877319a11dc60f986b9079a1d9446388c110da253496b945b24c60bcc64d8cd50e4730d40ccc71d25162fc41ba81170a221d943b887230b1e330c05688c308260664666472386ea045c391477197e25514aff8ba9199e0ba4168900a8e473324669857720810dd6393871d0e461c54c74433f87860bec08b85110eca05441ba94a519aa219c45f833f28a20d1429f977119a2150c3b88cc9308a163ccaf856c83334c042c783bf1986657c5a080ad022e06640a68aa69ca31f8c995941b154e15fc0b98585198e39446644e53aeb23182728d4171682052463097590b1a3352100c6d10d920802727c44b25ed391e998819103123fd271ec12d0a66129c4594e378d1a63ea719c6852d1d04d601d81349b8f1a446e345db8bb654e205dc0f301750dd63ae83749c571a04a894e298e664f1270fc79f25f1387634d98dc9bc31d946f04dd98d8a37626e8c0831ba12e0e2678b8291cb15d447242678f52099a0d1c3d3034534fe2bc8d3e87d719bc1f548e18e72238270dc6b7244d2bc63988e9288d70c0457840b988d602e2271c0c709c5385e3a79422865f1d3c1974e13827e05043ca4e118f42513232fc79f0cbd383e3a793bc9c1b1e84c1d4e018d025f8a6ffc79b2ee537f6bc792149bcb19bcc7b4de18a264eb26ecc45f31052a2636897fc947f1d8c9784a3d8f3661c251dc7332b4528de39a94a694531cccad34a238ea65f2a510c44d2b1d284e01896b280171c54ae1400988ee002c3fd808f0012004451f4a0784f25e6a09ac0d7026927565a98b3b073a2c5a4e5c3a707462a224dccd93074e0e945cd49ad873e25224bcc40b0a320bac93f80990941230e289853d291a22bc4614971b14e4b62493c03d0086166c2cb8469098e1b1449389f48913052c244492793d2249c2cd8a03008600f42cb84691bd226e496e894f129620bc3f1897112f212641f9975d135a4ab451d4979807a010c2cd8de91406165c2348989124e)))) (q (q (ReplayFast.packedGroup 6 0x14cbc4499d93520b444ce51d5a0f243040bf903890b3133c66d42d3843221641694af78daa584c57b8c0ca39b1914ca78066a387010c21e8066a2cb06147ed503fa07e061c8b2518f805e46261099326a30b46142d285a7231d46168c485a3230946fe01a8f6ca35f032c0688eea854b00dc152516f81aa45ba8bccbb305a22fea8b9d043030a3f328b8c185031240a28b7c0cb1f2d45ae5d882d117f1450615e9538887710eca8f44e3830a138a89cc0e70a1d44264fd8c04839b1a640e650d38d421cfc8e650cf80624f22824c7a52a0d3fa6190804a84f309e4c194fd79fae442410990d29faf085410c90ce90df43bc106910a901706f49194119844207fa009c215066a5b344378871101620cc009811898131d746044d339a4213642698d329f173e2c824818b1fd13dee7eb904b030a3dea7b1d139031e060c0c68f62a273109c0c0817f1ed5003614c800ca23b2a745238151155906de5958c3d034229fa0a2d1f1036e05143c84743ae2a1652005c1b32bd61d9c39e87a30f7e4dec3e186630b661e443c68143046206bcb7c872d00161d0c1ae4f4ba23a44e47ae84751e9544e623b847922e544768b88f5508f6462a88bcfa3094e446a7a8cef5094e3d424acc2150432434212ec95926de097288ac575290d44065559385155943ee55a86970e2e1efa86ecaa70aea2ab2256c1f3082612b2866c91911e942e655a88e5956e2abc5558aad11ca2a9a816cffb148e0f0c5464ffb86022a727e4c31f24213f1686481751e413f0693f92688ef7050c075877a9f7709047d0c5bf0d4219f257ac72915e93e3634893129eaf03dca6d44ad815a1afc96b97e510d619742564f4f807a4c627a6c1bf03c93d2638b872b0a593d161f297069e5f19cc33584c69e4701f404182c89dff1764bc396869d5304c4754444981da1bac2268508856706f415980410892176485b827b24fe0fa2774c10128693b7e3cd94609dbb08940e34edb8eba470a54fc1c504052a3e5478acb078a2a7a76cc3c115353b5e2ac92169d9b04449a0817f030a3e0259fc14f167d3b0e031810e9d7f49143339714990b1d7c3ad875d19093ace39e85532b9132e606f806695d32a84528990316792a865748aa1029a32e2574c14b02a22ba2752d09b2272169c89b495d80820894033439585ea0e544ae4ea3847263fa748c4f309da019a57bcc25099e3052568c4d9099a2b5a478caf71582133c56847e98fd223c216ac76505a92a2e54583cb1d213a863b486409d3f09842e58bb29d27417483c86d721013a4664783c319793156334866118a93a36018802f005a3c8a45fc603117d3a1635d926327de4a443af8c8485770aec9ac867c9cfb0fcc288852c9cf713ec2dc47ad8c9e1bf43d685648ca31ce41cc86509cf315fcc36461788ae1a1426c86170ad139ce0d097589cdf40e4a7090c09cd753848154e6781860304010805d03fd0dc611e83c906e138362c18e0c9cc711b49a74e618e5a14b41f980069cbb56f446d4e5baeca651272ac05b06b9394607b815a9c1b115c26c8d9f829a06848ea85689b0f0d2c3ac87789a7f4a240ff4d3b8afa41fa68fc76713464c04cb6878e9913018ca1d4a13a16e284c8f74a2d89ea0b8405b8de90de522c605b82db3231214e42998d48673498c19c88b09427187cc6349a7845a08a414349a58d2e1b0c376489dadce5cfa43ec02d01a24b12388cd471a7611cc6cf85870629185e2d68165326113762de841312150f661ec8c050c2e586c5f898d724d638aa1ecc4dd0b1a0f6230bc4dd17e6185c2c78c048c2f2fcc26e859f0c221ccc3a986af0c2e2fdc3888bf130420fcc51d8cbf2b4a609c06c88ef105e467c49892730eee04cc459471193fe2fd230bc58b09bb2fe430886810c2e300c26e8bf30e2216445fa841717ed185e43e861717e521f65fc887d07b30f645fb487d8b221c465fa8c050a864ec230bcbf909bb35e45fa43d98b8e0f64b0d8bf087b30f642be8a6e87b32fec30886810e66269c4d286171806645c43e83d9128224fc1fb88e311ae38ac5f9871117f2163c602875313fe64ec41d87772bba1374109889c8e23105c5fa461797f61c44399861117f2185c5fa471197f6184434086d50e664bf43528b9305d228b438884cf14262fca388c74708ae572c1f9852d0a221c445374a2d88ae1a043cf85bb0a7e16c49d88bf5180a144c2c7856517e6236c35884cf3062447412c91ae93ff115c35789ff24e5284e5fd8bff0b1e3014357858b2c362fd45fb8bf124e6115c4ffd4bf129d274e35884d313a527eeaae8d1f17c9173e66782d117e106962df873f0e5902be46d88df25ea3832007c6a126d1003610685cf100e02bc006800f0349138e0638ee909c527de1e494d293e7092c163490d844e0cba3e7c9510f9a25443e789f3121a52ba4f9c951128615dca5a490d93e625443e6890d0eba32224f9c951121a20d4a618c708a731da44478627081e1e3429f853893df115cc8b857b2be927aeb7380a093b7113428749d78bea47ba4e9c5a931221b624e7c45f2c1e037c93d84c69337100c085802a921303dc03b921700aa016c015953111a311841f848c7821e00940f248a78052227e17583f08be31a0ca7298d48ba318bc376448788ae4f32000c5d1000200b44b0857f0be227ac44f88c713a6121c453881f02f6) (q (ReplayFast.packedGroup 6 0x1b3ca1c82cb0f4a39dc176827f31961c6c25f54a780b201542ae44bf897e652a472cabf02d22392a52c5b32aad3bc67788abea8ff16ccaa84a57889616c452acc890ab9293e0c08fb8949b2d145a38b5326f22d02525ca57149e2924526937914b1197e525947f149e293432f8a549de33a4c7788f3303061b5c8af53bd91e251f486093bd20f1528e9988b3711cd524e3a783270f1d52360a087670f4a524c2a987670f4a5232a49d2d91fd1523e8c591250dae464aa46c1411fd2198c33984cb0e223b8aa0ec0e52d4a29d29fcc27d30494ef60c08fc2a50f4a1c8738f83030a3f829a0c66f0ae54abe11593eaa1cf06040bf8f72a09f037c53a4b37966e43227c8cf4b154d3b36174928b077137c67f78f910316413a6f7d2af20b92cde6f7907e966b4cc4100c2011d9a37c49a04a53a3aa294c5258a4914a2296439b93e48c1318247124b318fb2632c337971495f72cbc5988b37166a24b45994af995f62be48739110a4030e341dc4abfa4024252388c3151a8e2afc3885093821e5bcc00f809d259d423679784c7283a012a839ce1725ed40a62c8815c9fe301f4797978e9fbf3fc40c88f929e673f7c839817f20513cae8538fef031a413a78acf2b1e2a05cc7994f159e2a05d48494f2ba21a42340b88f2aa5db4bb4ace400d82560032050c077014128663348a1888cb119404343eba3660fac956539386021142835c6ad0d622b5279ecf3d15593cfe9c993f91e7e0594835539382ce05cc9de4b5996ca15fc5ac4f3d95722adc5559379154d17760b981711e79147e29385bf1e825eb2195c74f0bba4e4c28f832a87d758741f55487aff60eeaa42c66508164f72a3fca4b099e2922a3eca5914a2292c52b8a490e624f92a3dc6630ce61262967c6630ce612828a4d27f259e227a85ed1c90b293d4e85e914902de3d4a799c16f1e6551c61bd83b8a8c3398cb8a545d94c20b4453750e7853e439aa2dc7a5020a056a3aac7570eaa33aa006c3370019401e01b900684033b347ee41bd837a080220fc41f0935514e523944d96760e7c5a9543b96760684651543980ca55a2a11c96500cd5076bbc92f6a7f305c40b48f08a7ab4f5402553ef8f4a17043b591fd27ab0c8497b53c9845e32e29e2cab72cfe29fa9dec16f1e1d4ede6a38b46a0a33fc4855818d20a14eb6b5a8e0b9c7e38c40b68e0a9fbf060c0c38fde95f72bec57c48e7a75a239a9dac42713113cbeb2a8f2ea75b292426c8a5091cf293c5288a4911ce29629d3cb4d16962c84bd18b2ca72b2d343028b4a872f0e5c1d28caca6df31f4b8a53698132026cba4535b865a0a2a998cd47155947e62138a46862b0c542c291f8a47304bc91c5321a42e62041db428f8cc619d41474fe99fd25bca699c74b0b7e149c7a085e0892f125c6998ad116fe34c42c29319834242f28a8c271050219f2851c6630cea0a327a0c141245654ec0254f1f9e3e428c7a081731eb5428e0b7817122a13c7e78f90a302ea431a98bd749013d4c4e52a8a53149a292c7148a56a60f199ca2952f98cc26322585c6110c1a352a568c6d516152af63d28105319d23c636a88f115a2134c55e4b0bad162c2a220c44108454bde0a093a0a5e35324aa4855ca5cb0904a0c52d78d4e127a5fdc22f2fe50f661ec8bfaa3c7478c5dc52c38e96560291bc6d1058d473623384c6a37f62244a0512d98da319c632865f18c5203e333880e994b329c3028ca49b372fcc1688baa913f227c0154d3d8d06579487a44979a7a125c6cd50f58e7264da876c27705d1416622792c2950f5c7c0e08a869d3f088c54f4e819d3e3a027d9c187030a3eca803c03b237d3bc6778818302fe401a778d059030e3f4275ec5952d9e5c5268dcd1b1d7a344a73bc63f1ced3a7e06a8ef09d033bc406c80d11e3539de16592e50ab939261c2872c9b772c841688b16883f112c20f4b87800e0a1c6dd8e771d023a7c7244b8189a613646614b7f970e2e043068b7ea1d711042ae501188be131a7fecffd225a408c19b90f49ffb43ac80883331ff943ae19a833b21d53cc619a833b21d9109e7988426970f18445c350918cd25e4268dc6111a353dd6b0e9941246d3d8e94a8b489bcf3dbc6f39022884f109c7b18f7503223f3a42dc0d510b5421610982192109416e11791cc802300c43cc87fb08f65bec00893c8950f1714396402f805e172c21a8a86a013424482d817f20114aee7d1905d0316402a958d0951f46061480552afa12a05fc80546139c8e3ee485781852055002623b971900121fec309888b07f94a263348249048251fa916c0d3018e3f0a21dc21d087534c636a8d311a6734cc6844f7b81ae48b27b0c4312ad932e601e8cb89e633d8c7bd8189030e3d821a9c33706a53bc677880cf01ae3cc2778cf1501a64242776ceed1f0e031c78a4eeb9de23bac944529589b2134c5ab5275a4ea3e42775c0d3019a3baa944cf1b018e3e42778c0cf01ae03247785287a0aa3e5c0c58ff4a4f34d7c26352759bce429a934cfc3030a40e2271c12909c5493e01e80db00cd48b60648fc29b1b459c2d2915e9a6718346c64d319a661844698522796760f145aa4eed819e03247764e118eca384290ac44f0ab947ee2d2911ea3f333242bd8cf49b431abcc9d8c851b41107e20f850ea3db4cac39b950ea3cf173c5d451e385a230024f5c9eb2dce) (ReplayFast.packedGroup 6 0x3fa41439323045e653c03382db07ad3fa60a08fe883830c8c11581c09f9b1f5c04b80f70f4a16fc3508dfc9a3f0d743c585570a521d9c3d293010fb219843388d331a3e4c8cb2e435d8a521d9c3d2878f2dd20d74b51828e86bb269c290852902821cb418f835c9edf1a9c6fe4d318fa61cb25bfcf6f1f9a2dfc69882ec9f9b45cc7b1918c9f5b346c7cad17321953dfe22797949edf432c69890c09ebf402c0c391129eb73c848648479218139263ea8e489e7f2afc8b992b11e7b1b5c1764bc396322f1c5df8bc317813cce06480cf1de93c6e72c91789d9b3ef40c2902e9d7b6104ae24e259ffa44b2256c3cd09592c6e03b837f02b1096e309825a85db49a486040978daa0bb404b858f0b6616c40a08ecd0faa154c75e844f01663894a42849b2122549c58d87a5089e14a429092f71e82385c8d9979507ae488491b4ebd8a4e14a4290937f093651eca9387a50e5a587c97b8303250e3af4c23923314a2291a75ec53f16fe3af49894f11a1363fd419b90889d9b025c2d885b30b1e0bb42a98ecd2a4e372a766d3012c3e109c76686d51c4a14fc9bf93129d9b587c36a93011c4a109c980937f16fe3af68c9908102d2432a712c44f0c8a08acba24dd388c6512220fd51b1b95025e17691c90b2a1b3c3d28dd30faa025ca5381412a36149c29490eb211a51ecac4849a812f374c3ea82ed2392165422f86cf0f4a1b54b0f8097096612e475a84eb083e125475e810b1c4a34cc29385590aae1d044738ecd0f1e015c02099889d9b557cb7394110486227a75ec7a52c3e156471296f29baf668c6eb4e258c5a1824523462d9dc6390c0b48e24883f149c2ac85570e82107c96786690d3e5bcc473922b009611943c78303113e257402b9988812f149c2ac85570e82117c36787a5093651ec9b49091271e5b64b7988e72456012c263878f0606010c910862d11ca0b1c04b465f81aa46ba316c05d0c5a197c04e4097a406190404b841b2fa5374e17691c90b2a117c36787a531961c6c3b381412a36149c8758dd30935388e353828c9c0b410c80586d7207137d636b91689be31984c974dcb8a4e126a4e9cbbb17622eac2c289d299730cec19b913097ab40ac8008333202d2d7e6f88b5f030245925afcf7f02fe3dba42cc85919912d667ca905303163fca58dc0e520b5096e7b1914b223e45dc870825b163515d62ba8bd4966b1f5c33e4b318e7a1f0a53acfc320f2062c81c4a4da0363eb40c59066888f2d642c38b590afa2dda195cdf520fd0bb619582ed2db6111c2c68a4d1e790ad615a92a094b31ca4197810e949b0cac223858d0b1e16cc176944b2db62932529cf1b02ea427a526c8bb2a4e4a1c5268b5094a32afc7498169291d111e17696db0daa0cac52b87a50a7e0b2caab84470b225c5496c8ebd0cce19bcc1593bd11773cfc251cfc52149111e36a94af2192454c83f816721710cae3a086d506561e2c5288821289615642ab93c90ece50742a9956503660bb43d287c316621f5c2239715124a199c90f822f0ab2155cb798d33060648cc251444791760c542234a518ab2154c3b382ed0f4a2cc43eb8a510a2a5c5496c867b08da5bcca73934f26a20f5a528c55305da1d043e181b30a7e587ca5181b3062a292e864915302ce41fa18ec31d03490cae2ac855706561d9c3a0878f045a32e436a85532aca1e94473867314933cbc3a148e7ade60c7c02548e581ca29d245dcb3514b2292445d8a508cbf008c431451f957e3a4c0bf91d51bde1b5c821431da1a65eb418e822927d50cae3b387410f1e155c2a982ed0a7e1b543e181b32bd20cac89c97850a0a164425787110402239c223cf3f21910cae2a987410f8606cc3b387a50a7e111c749948f157e05a499885912e2a23c43338a530e821e3c1959346892f2d8c3068b5e85db2394a4682ed0aa21b54290852927de4b4c9fc85b30b1e1634b0f87a50a7e125c9bd92fd0cbe198c9ea87d51ced125e472948d05da154436a85210a524fbc96993f90b66163c2c6859f2c3e1e9429f851f0cbe125c5688a4b0faa3b349ea82551b96388c70296851c81125e68d84968cbf197c5bf84968a3f148429493ef0a4e1e942ef851f2fea43b411392890faa480224bcf33092e3c440b8907c9e673c8482a816b218d39de9ed90551fea06348574a4b9e6642b47f9818d20a9125e0b281691eb50bb647293f9291a05042ae92a727be43ac90a94a70596587c29485270daa295c3d28e7725e2095413f96290da21efc7a584970b220bb484687d5084e2dfc9db9192892f3af424b8fcd21023d7c8c6918121964d94253953291cb1b54a468a570f4a292c9bd88e5089e18f4059876b1de314a49ea48e591ca16cc36a948d14ae3a4c223961f0b1e16343d285291de22afca4781690a4214a429f93ef0cbd292e36a948d14ae292c22780b30a4e14a4290844f27de191411587a527aa4fbc3ea863d2c2a50c4334920094971b54a468a5711ca523c74985b3157e05a4223961f0b1a1e9452585291de33bc43ea93d491cb1b54a468a5702824854749948f28fa3afc165934b11c952d679a8f5f0dae3d52a3ec6d5291a295c0a09215291e0b2ca3e8ebd2d9e1644388547dac3e1b54a468a5702824854a478e93059614fc9a58abf21ce05a49db859128f952be18a9330a7b74f6c83a81871fc14f6e0c193da85db))) (q (ReplayFast.packedGroup 6 0x2cc376407f81c201fa7eec6c32fd13f4e0c781911fb93dde7e98f77030a411a7f9cff320a13fde7fb8187030a3eda7fbd02703123dc27f9cff3030e05fc8384ff39fba060c8134ff19ee60a648004fed88965e127f4c44f08961bd27ecc007086a10a47634fcd8ea61cd4a54834b28c93e7e631834b186d3e3e02085c1131227c44b281a114393e1e5c58f4f0de5131ebbb84c69eff4bd4bb34f7d8d8a40427b7c2df05c2019a7b6c3b91ecb0b8c98e4f53878a31ba7a0c58528cd1eb63dd87ad0f713c7e3ce875b277e4b721cac68d07293c6e5b084cd16d13bfe9a982ac971700f482742b985724a8243cc68310f11e5e341926f0bd10aae15582b70cf91ab635786ad17150a6e3cb829705363e72404c87710113bb67768eff031a063c7b94eff9f0606447f04eed9f7240ac0c5907493f727eccdd91089d6f3adc7c78fed0316413275bceb71efa06147ec4eb7830205fc7b641a79462069a5e3c4b9178d397e8b3904103223f2a0fcc42b03f1034e0698e5e94a7511c5294e258d1247b2516c6c7145937d603e942c8bb701042ed48f58d0623d22f5c7610bd52c6e0818b1a8c6f04f4b57446184563bfa200c4610801003e31b800e837b087c0de4dc98d0a61da32dc6c70cb5233635b88cc83f3034c0fc40458e6a011228dc7a70a35354e7e590c9030241fa6a7d089200206147ce49ab9f3e26ac7b281871f0d352e7fb8efc999737d48af41eb82d205946e441a383d6068c1e38cae94d30ec4b6c4a5fa7622ac252eca6914be0dbc52e4c8ba1ba2aba642d11320160cd48854bc781c265a25e1c7a929150cce19a83331ffd2f063a0878e90cf426c84a8ff5217642d410c8866977f2abc556857715712e8e2cb859b08d25c52585d08521060854845465f9616197a41dd26524d620ea312c1f70c4a49ea5cac6610cd20b120f0c1e12585025e0778096970f0b6c16c806697031a0cc574b7f8bba3c5436b8f1e94a754e41038303065d17767a985dd14a52d5e1c283da90b32e0442c4b19a5025c5257dcccb0c0a3332007c1e1001d2a7e3578c8514b3564c36e4a57954e13645574a5581c24eea4e9d96121923d740b2907e92af089cbff48e7a66e545232fcd531a9d18760ed85e08bbf033406c8fa28bab161c2be8c8a8b9f175431e44a38896295224bc0d101a6447a1aecd1b23250c8e1128747076d0c76013840c844b255c1db41c18cbe3bb20d2c435085e45b20b0c4cf1551025eb2e8066809f1e9436a8097028203dc027816100ee043c293852103820694293814101ee043c03b82cb294e546c98b97532c6a608c33385711ede4264c6941c180ee1d9c2a98557038255842c8815a838351ec70b8c7c82c3013c0b085270c3a107a0b0c7a5012e1d9c02785270a5214849678df10e5a1f641c29029009e149c24d85530daa155cb1187671ba61284353867f0f4a14a49678fe90646050429f88e71e821e3c301825d13a62982027c09701ee058402780772a620b2c0d2c58d02b5013e36a816114ae025c07b8141009e16442c790eb29ae164436780f70f4a37a47f8815a809f058404b80f7009e4e2c165858d29ad013e36a816114ae025c0a0922f009e16342ae921527be555c0d285bf16fd069604b8161009e1634aab81410aba4f7c90a85290a4e1b5452b922f034a1f540e08224834b025c0b0804f0b1a555c0a0855d27be485429485270daa295c91787a5034a08962ef8b7e838305040b0804f0b1a15749ef80970a4e1b5452b922f23de485c19494a51e96184c24b8afa834b14a47a0404f8daa058402785bf2caa3dfc2df85c11a363b9a027c5290a4e1b540b08a57012e48bc29f81a50fa61dac3ea8441009e180c227864525a6416431e954d275e51fc1128e2528623d2c5e186130b9e445c5ab404f834a1f543e9871f012e03dc0e0952f009d07062948527012e03dc0a087a50daa043c19685df02b60574bc79099075a1aa20d2c0970a423f340b1ce1702b9058604b80f702821e943b3816300ee1d0408796a52d7a5fb42ab88e51fd2239c7a0846b2a8e4dbc0b041638ece025c07b87a50a5214840d28ea70e5a070436785910fb20e140b141c1812e069403e80f727464c540ac41a58daa0d743d280970ece0c8c0d286a903821f5c07b831d0b8237f2191c4cb1662198c7f4431d812e070418e81a50aae1b54320822b0fae1e2c1ae80f702821e94354832314b237f2191c09703820d74a3841a5812e070418e878b0c060d7429085290a4e154c3b38141245e1e942df86210c6e06947f482f1070a0c8c33485d702ba2a7c2c88b19246a128a478c39b073e2eea251c6d50a0a3d2c57d82ed11e2128c0d08cc895f71b542828f6315f640e487f8337226d2c6636a8505246e3d2c12e8bc1177e2c645d18bc7095a2e5212dd00d2149070618e835d0aae148429485270aa61d9c04b922f0f4a1b5498087d90cc219ac367872d1fd214142208323264665fc0e0934b04b50c8e31b85e106464faa18ec35d0aae148429485270aa61d9c04b81410f4a1b543c796e9063a347c7e6831f11ce4b8ca9f935f170e55947a58e591d6e352a5c3c675170e48dc78d4fcdac22025a68fc3292c090d760a080970daa0d743c58d1f0fae3f347f986630cea6604410891f2e060a2a7f9c09706ba1b5468f8fcd0aae1484294876702821e9439683850382) (q (ReplayFast.packedGroup 6 0x4d1e16e86c70e092f26a7494cd29722f2239fc73f2366102c2a981db12f214b262cc68f199d2f7662c83a117b90f661ec8bfea66f0b445fa43d987b23002998d61113a53c7e2de8f1e990f1d4c3af8c86a63b1a1c3428ba88f9708f41e487ca83fb09240fe53178e9e4c5a3bac7310ee94c5e00287908fd308e43f49838827304e4ac553138afe21140f989c6a5ef1cfc3c652f183c6654a4bcc6a712f13b564d1870f317131eeb0d8c7a9bff1d2cc634c5f85e6317a2b4c7b712724aac0a7857f0ad2159c32e870b1da91ef6c0586d88cb31c7c3c8456b8e720e943de8dff127219642b5524d88b2493442252d387e64b463a393f0a34b03348d2950ca5871844a554c918d0a324295bc41311994a56289991c9cc31c6c73047ef8e96100c1f898c7081e180c3f752898e6e340a76fc7391dbd4a063b4873f2b8101ee052809d21fe123c34c807b093149e6360876ca4df092cc8550eb828243aa934c76505f647ca839c7a920e5499636382dd2fd145ae8b58d06890f15f424352338816567a62ecf4318ba454a1b8c37113ed46de96696a486e346dc1b84fd3a0da42940b491528e571cac7e9400d8196003205ad23d0169487e333866f0dd9483642c8d06a3db119c44f51afa31a15ca665cccb222546363d386670cde118cc155185841e086487440c79e66031c7cb517990b253ba7edc74f31d13f4ea0a83909f6f57dc2b94d1b9a363444c348d209cc31c4c39487271cc13e060fb81e123853dc6031805b0a193cae7ed8f2a9e373c6c7db9027031641c278dcfd31f0206347b84633a52a3c6a318c6330c62019a0dfc1bf32e501ce03680731de945de362862724f142ce33290b32d9145ce31399a09073454c41c9124a2cb0f2c64d515b85560f7289ec7870f021cb2837c6690ce21bc2811d0551f2e063c8574fdb9fb6060c0bf90229fb741bc0c38fda9ed306040bf8f68a273582c2824b7396f615fc5b942eb85d64b4242dc21910b5383e4a688d7129e20bc3088e0f0e5664927efc6111c1d32f67fb8fdf313921e61cf88788c3b1a8430e4c5d82e2429259ec7312f7d2a2e5458cbd167a0f4462e484d89222132896c317222f621c3db4edb8d5e3b6a884c73905ea3b5287fc0e72f5e5044aa150eda3224104299917e8177035c05d4bcb8da60b222bad9350aea2f2a870c71d0a59158e2b197149f8b14548e498ba99833f140b781731eb9296e8469166948b29bc5228a5a9227244c586466d8cda3302535c6830d0e29aa536cb15139629b2863c46308d21412861c6d31f7542fe0739530a153017cc994cc198de33045c750a7974e0e8c619509da15242742d085a3214d42ee8c290bf218e1684861443b826610ea050c0e70141296e52d83cd1535146e363851aa1570cbcad8872b28c142a684e915b0b4a42a20fec1fd058d355e65994a11aad42768b0915d0b4e42aa848c7312961420e33482c68eef1d4cacb87768347075c0d1507da27a414e0b8909c83475b6c0d14f53a9ea53dc5cd49db98764e1461a49d1b2fe276a336cf531951068e2cb866d034627446738d0d1a16341c55798d512961f8c4708c3d20a6454c99585871a064e5c664505399ce2abc6859059119e340ca0d858702e63324b0f97d7278213042cd49d1834619b42cb8ce7194634346858d070eba1a0c3578aaf073e42ec8a941a38cda413c0d185972336166c25b84b313a2414cbeb8bbb0e9e466c0aa815722924fc4b0b84913209414e82797a7210632248c8917f261a41f20d1c9d1034623c24e8d05322a5068e4e8866d0b2e1e9c2cd84692eaa42448a990c932b212e425b81a3241a09046448fa12ca643840d0944ca1c3291c6a985152ed542462c29083153a2aec523958707960f74846507d9bee41042998b44a09f41f4cac49d19a56274482783db22cd413e69589d107b64232336c5970cda413c8489059233605546858aaf0b3643845a48ce718d20494c3c50e18f4e161c66481cd2f060ffc6e850918b2e424482750dd8d1257f2869c3a5187942b63a093f0a09f19b4651904f215942ee2c38cc9272e414468150ad9a1634345a483cb2b662e8a391c68f2e0119b68569153215a656485d85972336166c856866d09d213bc27a97ed0e4643248c88f5d02de2aac2a18ab68e47466c2b88bbb06021e9c0028795065e55dc0df8722977726e455c8bbb0742311a85dd0ad0cda454c478d0bb11e22e941d38caca1772a74530839d15711c5638a871d0f1942e6ac8878c89ff001490744f989fe13e403350ada0fa420c274859a8cdb165c3369091a546166a121c243005519b68488ba283470f747e590c922ce068c3368b54a123165c34d87a701ee633c362859aa11b458c2d190aea11716045a9508981ee633a841d083210b16142c18cd2a1072a9c2c08ab8a10313a4bc1989f0ce209c4bf4507db2a243142d090c0a0f31d04a1e50678f4e4ada82dd4c9276541666858bb1074e2aba828c7372bf92efe8288cff0af22efa829d14f0b464292828c5850aee2ab2827cca33212342a814d029155d41362bf8aaea087342c6518399187940e6333866f0de5131e36284e9098e4cea817c2b526ea1bca814ccf50afe342a808cd2118de0d2c6214099813245226e0cb2d1b822cea806d5430de53ffe34c867b04a2424425084ff01393ff6003847b08ea3712059c66b0cc6) (ReplayFast.packedGroup 6 0x6cc335866318ba1bcc377996700c2485c316486fa30a21ba811d0230312060c7c1500d8d321ea480686f3048a43fa1d7c1b70ac606cc1d787a92b120d7cb1292871daa441a426c6c320191f16361869921fe62dc37943af836e213490685630f8a0ebcb0d97ec966b1ea41c38b34909b06cc0db80770ac6213407b92172c22021402a805b2a625d4c3539243243a509c3eb81a29fcf1bccbf486992fd92e063d4980f217e0914aa1484d836606dc03b85630f5256241c9837b077a0a0c7f3809b2086439c5c0884d209e46cc98081b31692184c07e80852e92346e1f98d1b28f92e060db85630f52562482190e71fce0ef414181b3109a413c8d98d09187a2e04685484d836e158c82183bd050a21347b89216a1cf158c1bd8393036648bc3098b2b16a22d3c39a804f10bb06cc3098b4f16a62d445748b550b0a1d4c42e5043836e158c3d4958906f6135c1c0930f077a0a147f3900d0d82589490b921100c208145bd4fe7836e54c47c4c05b242d3dde97c8287260e496c0f44f678d2a5fc276acb2b16a20d2c5964e518b2e4a5c2cd4e158366274a0dbc1b3036e274a6c7c6c50cfa12bc3794d4b9eee352c7c4818b1fcd352e0c0817f1ecd06de2b187a903662d940db4c5d8b7e170431e8d1b1dcd213625784b723c506de0d981b70e47330462e41b78ac60dfc1bd8723036e625c0d9937b2662485c31f984f2c3632248278bb119924edc68341b78e46158c1bd838103661ea41de961f266203dc90b921100c6018402d8085109a06dc82793011a12191491d93eb273d0216042857102b506de02d8063077a0e4c0d9884d209e342457493bb2716430cc27939f036e4cf45c0cd0d1a06011468347238ac60dec3918ed50e461a5c2b18b81267e5ef4930859923c603dc2334b818e462df634b92448e47158c3d483bd0d361c8c36191e32f1e15c47284723877a1a6c2b183810f5203dc90b80550e465ef4a4185988e4706cc90b805b00c24844b0f9331077a1a6c2b1837b07020e4c3d492a30ae24e2cc5691e30c261b041028b7b2c16413caaa872296f706cc309944716a616145a44b65ac8e3982592cb250b0616145b24b5b822e352a574cd090c262de45bd8b8116f91c8e6848ae916b62dec3918b7c964b2d6c2c38b7a8e471af43914ae9981a309c59285871979158e2b190f92db20ecc5ee9043036642948369625282250ec87394848ac7410c0d983230ac6363cb3e83971c2a38c4574943b034252126c7cd8f06465adaa45d43b290b053c5a34d8fa1f2410c19185632c4a165c3d295890366363a87cc323208606cc45d45638646410c2b190f8a8ff1a6c361982b01ce595a87cc397208606cc7e94cb9a1f232e48155043a0860ecc5ee81b322a64294a029954a08705742b888dd0366589407b921724225844a02815900c6016c730807d01060c8cb5b839720862134a33825b1691410e0ac808311ba410caca547d9a16389468150438106582c8279043212f1b84373978e9f4b3e9484b484d8a1a143c42697d8a7b3586c9ec5467a2a6453c2d0914aa8cb615c31954619faa06147bc434f81860d3c060544da96a05d4a4750638dea55cc3794fab9f5640640c590628387070c3154d579aae356aa24c6f30dea1b0432154479cbe00329ecc74726f64f62a1ecf8302ca3bd2198c021004a0cc404f54318b821e9c23494dc9ec73d8c5bc541d80ba0184b345411a3921042a02c0f718f94ff6c4d845f24f6131a930c6c30d8a16628f2c063118d3d3635384eb3079363e9438b73149507b67a6926103d92dde14080e5209260ac6e9915096e72dcc2bc858516ed172e2e58d8e972b2e54c5645298a5241ca53cd1e514f14fbe64389aea1cb085410e90e4a1df0dec1d9433b867643ba9ded3bd18694fae89d81711e714f1e1229410a77f4ebc2bf91299a4e311c1a58c72a2270b0c4fd5107a13641840b4913a9e673ccc0638f20a087342482198bca11f3dc40875015947244a26ebcdd71c591fa614d911321d20a7c7d1439b87361fa2315c62b03fd3b2e3348eca8c5718ac103400da082441c89d9125001a3f2a798d61b082100be10b802e86673cc419990149e5b3cb40b8908e913b039c44e523b9a1259dc61e51e38f5261928c6c673231944168f18d209bd737ac882474997ca1d246005129848244a41454be797da15fc5f3520d8d4a1a8cbf65129a92e48ec16150f1a2523eac80c800d21e1316e655834b18b545e68bc920ca77b33441a58c609f3f3e7c66f536f827a4e8272ac05d1ca949b609e96f2a43707443468268a19b4b7468c4d5d86465b6a69cd2570c9e4332696cd391a5a13646ae4d3989a634e28bad1750a6640da6c3c5431b0d3d4e30698f924da23d2495c8e31ea5105e97584171256193cae750478a864f1a7bfc74127f924a649594051251248e2c1892286db0f247bf836c9ea7180c47a4f37899a56ba78bc44126dd317e62f8cea98631cd46c34bdda9ea3d4c6184b9fb2b633ea41fc5850af233fa1bec7410f5217043658769107e0df22e8c6950ba10e5e1cb8c31073e311a4e5cbdd13960e945cf437d8ed2486c1be94150e593c1e79b8f1702e205a47834f17a08e05ac78b53b7811652d29d7cc3b18ce0d2c67e4c878eba321a9b7d30908494da639c8c44a6cb1cc4c7c528d8d224a3224fc4fb0d32127a9a7c68f1751)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x587c08581eb09963a9c797859b0fb20d1c379872306f6056400c8f6c868f075c0278f2f0cc6132c3c5807b0cea208448f923718de1d0c4e081a1068d270659286331d9d1d0e2e08d75184a35a45bc96951b29114622881d700f6001c1f98673021651ec0f896bd149111460eb807b000e0fcc33996670e8651ecb828f2e869308ac19742e3865e485a157d9971ce907ae0f589c080f71c842a98e6080f300340db82af06921b0c171807b0602505c1c7845100f25864806407b855e0d2436187a500f60394ca486992dce2ddcb0c407b836e00341a487a5055e2dec3a78ae90d861bcc76597e90d3201ec47882cb26ba34246518cc918d22d246858bb10b0e1cc49774b7b86921e9436182af01ce652427490bd05c706dc361940517021b0c7f3979b140e0b8cb56846a86932e8c5bd8349055d31462f19228869303dc04287a92b1200342cd86c5236e2e041a481a296f750141574ae98d2e1f02534d3e911e127e64f689f90c0e27c242ec85d1979296e0ae952f24512176c9190531e750d26875993f0b350abe0068722832f3964cc28bb2801b06ccb0f800d18ba00346288349001a171438d819713461704157997510ba135c316485d800e0fcc33986630942296ca38837b10b9296e00383f30cc619cc25092d903d60c5471f485d9c3a0f5a1a4c00d0e36065c4d1866b0cc61bbc379996700ae08ac628800d069258d43164349801a19d4331828b28e218b20cbc1b7064e065a0f5c1eb1c4205c46d94197801a21741a48393032d217642e800c9437286c717812b1be5286e094812f1bf12176335866307261bbc3798a1b3366065e62893ef032e16fc2e08e071d2e39c419b8c7118da31cc63587310d6a4372006c1b30019202636190628fa717cc31e4013ab9a418a006c013001a1e8c98d43b1829a052c650400d836e00341d88a6914b50ec6006961b0762004c52d80a3014a5ebc00f805b0596047c94387d28f8b21745a8400d80260ec400696d913a500360068a5b002620240db83b906020ec482f87c505d2587c943832715d24804980986116f52ba60098809036e1d3c3ea87d727aa43fc3e9400dac3e06dc19388090762004c1dc830120be4a1c5928a5b01464fe4052802100ba07fc0064a5b8762274a491d039327d21765a485431689202600983b113a63f142cb47d3a09e2d221d8c1b7021a4c3407b832100260e4c3a783b12db2135ca0297ed2ea6603c47d8907075a0e0402e82cb0e5a14b4827848f0fa6385457443b1836e043498683210e9e21741d883ad2c3605746fa856f0b2262e439685050faa184c82186338c663d8a1d8c85d002651c498083b901ee02140db810d261a0cb419083930e9e0ec440485950ade1cb43e991e31246107c8d98a5b0a5a413c68d49238a0a3cb2404c01328e24c041dc80f7010a06dc086930d065a0c9c3a785910d9e2024a6b98cb23c6107c38e852d092249ec6f443b1802651c40db8327077203dc042832d0d86478c34c88090d3239441d8904f0a4e0b2c7a5938b0c262d02404c1b7061a12942c894d7062a32f487191671f963d74864913b1012410242ec1b7021a4c343a7942b10ba0eb43df98a11bea1a5c3098b4516aa2d045a48b51169e150c491485d8b2e06dc190942b065a0c9c009839307720e040ab8cb30b3606dc086930d10ba5e9c6db8f2d271e126c20f83f3209e51f46848d070c22340a796ce51209e1aa429392152f592176309885d16a21cc45a94cb38b3606dc086930d109a627c07b80851ca20ec4827852721d632ccc9f9717124e071c8f643b1836e0c34bd3951b0dd21b941b1861303822c941d84e519a1633245d88e278b0e536270ad00d0dea1b0458f98229bcb1cc47a94d318dc2400a659c1411fd215725eac4b90a090cee5ea833506752dce19a904094b712449f84809ae262024b6643b19eba44ec8c883b1232500366fb800c909b4124728483f8d2a42da21dd7230846110c83743b1805a10ea142cf2d222109fe33886790cd242220e1c669038509d641f90288027004c31b81b70762004c13e828504ea09fc42683ab0f4a5014b0f9589250e296c5b990c9291641fa52dc7a52b12587c94381b70e9e164452d8b49209e55849e18504909b1e94426947e86cb051ca1c836484ff09fc5d14a5b8a420b2c8d743af9c4e39140b48ee484ff06dc009827787565012137c2cb209d004e0d9826f04fe004c0db83ab0e9e0c844e980f70f4a0574c67856f1a6109be0d989d3036e0eac00980f704de0eac0ae83af0b221a9c2829179208509be3d286c30d36633a009c1b3196609bc13f827714b606dc1d883ab0726274cb748df513a603dc0a48255036e0c3446e815d2c3e0214c67915b0c262ba46f292d7208651940094de581da12dc6f29138996732cc70a5043a31643040b88f54996706dc52d81b307620cb44078cb325ae0eac6fa96e9029209541c9830d075e587c1ed8ae90c2628e40094cb394b606dc1d5815d30820ebc2b786a10d4e3224b29951b2ed5296e70a8a5b04de1a6c8214013a09e64a42938f4b002616146598d5b239e3042009d0e3208243248b381290025439e3d39212a08723747284a5b9c2a06dc34d83ae8ac727ec52d43af8756237419680f7051619c4c6741b7875e158c82181b70e5219d4b33838ea087410c62883aea0870ef40db83af04fa) (ReplayFast.packedGroup 6 0x58d496c94af2cfa0b2c0524039ac6a5ebc96c967d295d004600b81d704ee546c0eb8ee304ee004472081d7051e08ac2df80170b82113cb7680071dc638ec23a99b504ee19d439487210cc607c4cd2828b14c62d94006832e8023001c00896371da211d42d28ac080230a3c11582090b7e005c2e0844f2dda18f436a814103d62574cda813b000e07c40fc85a51cd23a3c6e29655007204bc0b88357002107e633a866305163ff409d8007006228245608bc502e266646e2812f086219dc0fc41f183d6005c2e085bf0c7a19ccb1a81f1014a59f438842e3802e34242df85c11a82181c6a1428f802e6672144d335002e2b2213ec0170512211a13bc2770b62075a13bc1d70b82170c43182771dc6001c1f9947b0cd6198c13e8e411c7611d43768289802e17042df865f1a9a21546a8427d827609dc77180070066167c33586630dda001c1f98ebb28f6005c2df85c11dce3b4c32f8017000e16fc2e0847503f235346a888b710aa222cab78ec684ef075c00b866b0b7e198c2e099b50de618f20fcc47509c907c696c800707e651ec3358727317654c4072979f03d7005cccd41b9836e2aba0cbcca714ca0e7458440d1ad420cba03dc39d06cd00ce23a8ed2802f075c2a981b300f600cc06881d7002e1c6c39485bf0b821714389878f0c0606e40cb803d1e5e07ac19794f9100a07c44b3896d12d625cc496896883e3034401985bf0b8a01ec39481eb065e53e438d87130f1e06e40cb8043007a005c2cf800707e63b4c7648dcf1e9607e46f641eb8156065e019871b0e2601ec3c781d7089e208406881970e520cbc0a09990832f075c2ac80331afe1c6c389807b0f1e06e40eb844f01a2198c3e0801711ca0a3a03dc1d72d461e2c00b800707e616fc13b403381a2075c00b800707e619ac33a87290b82170c019947b259e112c073819704fa0cbc0a082890216218c0f882e300ce087c163807b1bae287453b407b8066001c1f9947b259e039c0eb80d10e52065c13e814108960cbc00b828905c6019c104810b03e258cc03d85c10b86218c0f58fd9006204ec963961f14350b8e00b89648513001c1f9947b259e039c225822b284509f606881970066001c1f9947b259e039c0eb86630e3619d439087130f1e597c14481412125065e019800707e651ec96780e703ae112c33586750b7e198c2e081470f164b8c377819706b200144fa89ed13e23d3c9a886052d2e26a20cbc1d7028e00cc00383f328f64b3c07380d10cc61c6c33a87212c7a0a24849407b823e1822019c03301a21c6c389807b0f1e5a8c33187130f8219d41448ee3032e66a496c94ae80671c6c389807b0f1e075c00b8007006217042e1859f10c63f6401992e32d36390c09d93250252587c703407b81a2198c38987c103ae16fc2e2878b00f609f4a5792d905c663b4ae396a521450b8e96c81410e520b8a13ec1d71c7e0d5473f40d183ae001c1f9871b0ce61c8433180d102820fdca3d92cf2c1e06e413e949321250fde06881d702821c6c38983f70372132a1fbc0d103ae050438d871307ee132e3c7949327650fde2e081d700f6198c26580d127f2050400b85bf089e4c8c7718ffd295e259c4b88f6c86af001c21484311d810c963b0963081a3005c00383f30e3616fc38980d10f1e0c9413bce59156103460eb878b01a211cc2e085c310c64d5413b8ec91c86001c018813b2d6604bc74b40d1a6aa075c0a0878b0cc6132c7718743089601ec2e085c310c6001c38d866b0cea16fc38989d110ee1b5431d8f87051607ac1fb8ec908520344cc2857481a301ec771887701a209dc0eb876f25b23b5c917830d14360d5a1fbc5c10b86075c43181eb00f63b8ca57807b1dc621dc068827703ae005c3b780070b7e4b6476b922f15822bcc1868a1b07ee0d5a1aac0070b82170c4318ec5085200ec09d876f00621e2c74a812f06aa26dc736944b066e380a3a1c07b000e0fcc33585bf0cc61704a3d87430de23b8c43b8ffd199e3324b558afb2cc921de00b96a52c6a4b646454743800e0fcca3d807b0b82075c33585bf0cc6132c379996b2c9608ac77187431ffa21dc72185a51da521de33a8663051666145e247438ce658d496c87108c5b013c55a41978cea198c145800707e616fc0cb4325800e0fcc38d87270e4216fc3898229064a2a1a24ec05900a6141a068c13b1c5a03446da44518ec2104c22988cc851f0a3c33a8729242e11441c788f088a30a3c00383f30ce6198c24e85bf1d3a39345618a8103a2298a157caad1566291c5558e1b155109de15799970426392a0f5c03b006a378a00bc01700f606ca00bc0170e46075c0f5807b0b82170c431801704ee58d422881b91f1e27a2228c01700f609dcb1a80410cc637ec33586750b824d444fe89bb13d227c44d4858503e639b213bcacf1c15005e0eb814104ee591c085811f03ae09dcb238327143617042e1807b10c659bc00b800703d61144214832d061a0fcc339866309421dbc38d85bf292606e44e886d506ae2c2c7eb999702e236f2228ce391b8605c47624357800e00c43f6887706ae39d4ccc930484ef075c316961104ee66a21a3c04f1a3107ae0eb871b0e2607ac3c7866b0cc61bb400383f300f619cc228849d2c8e0c9c9d68ea71e5e45e42ee41eb83ae1144b23800707e619cc331849d0282113c03d871b0cd6)) (q (ReplayFast.packedGroup 6 0x2dae1a58ea496c7045c6a14b61822e3dca326c57705f608f432686fd0aee05448d092d5127222043da91c50c9e4ba2464c7910f2a1cbc4644873822e4d8a25ec15d250d051625e814501d2669a25ed2250b6a21cc376430bac021b0c96f931f0f4a12f4210935f0cfa009c014838306152d769a48b6a8a6f1e6c946452f8a6e14bc81e4b3fa2fa14c481a41018202049252fc4ab115e4af2528c68530b123163a988679fbe51ca316c173265515362bb854c8103506404080c2817747143f288c52cb216ac2d480bb257d12b63b398ca882323c475842478d221eda00fc62d0e8e1f0c00f83ad0f7e586c12385b32661091e3528410803f18b43a387bf0d4a199c3e1961b26f6558c2a885550aa614fc2cf8225003e14542c597150b1a62ecbaa85b30b625c2c986840d2dd20cb46fa90071d1a3bac7a59043048e3fd49eb90b110ce426c09598172f624392123cccf048e37dc0b88f511985091e256824716c5007e31687470f7e1a943e1961b26f6558c3d185550aa6057452f97af13da4fe405180a529c6007c854811f14a24a1c5b08b750afa2cfc83f4a5f8c5a05742d989d28c5b558c3168abb0aa64decab1853f156a297c55b44918cb22b9c3ab8b12848f4ec45ae4243848e090a245c491091619f26dbc731277136d6348934e9b673b2c1634d9fae16451a6c7d2191a8535fe7f488089aa31d3cbea496d8d3625b2068d83732e603426a6d26514ee4d649884d438eb252da040c0810cf9350613383de967f053459f47c1876e1f041dc4d31822e31ca68dd8b3122932ce3b092b685832aa455583cf15650aee16082ba82fb05f466a4007800e439a59ac00716692e560038b949947001caba4c8b800e34c244ec007113931d6003909698db001c9fe41ed800e07b2426c007109909fe003827e80f3001c03c4c5d800e363a612c00723c514a60038528980f001c9364bc7800e4dba09cc00702712f1600393a09787001c8394b91800e44f25c7c0071fb52e260039080898f001c2634b81800e45425bdc00721fd2de6003906696ef001cc6742ab800e0aaa5b8c0071de12db60038bc296d7001cac54163800e058a25fc007097d2d9e003945a957b001c55e4b65800e3f024f5c00713d50aee00382ba96bf001c77442b3800e0aca247c007091d2ce60038db684cf001c1334b33800e3e9a13dc00704f501fe003807e8097001c0254b29800e6522592c007316d196e003865a9617001c9474afb800e62b2579c0072ba12b56003978e959f001cc544ac1800e6292543c0072b0d2a06003920a94ef001cbe14a65800e4a8a531c0072fad0afe00382be8a57001c2954a49800e5e0a50ec0071c2d286e00396e68963001c25842ad800e0ab2504c0072de50416003810493eb001cb054101800e04024f6c0072b1127460039494939f001cac64525800e14924e0c0072a8526de0039196924b001c4924973800e47624b8c007245525b6003921c92d7001c6fe467d800e19f2396c0070e5925a6341993a92cf0534b16495d879a31d2496c4d12649247e1a58c0681b30364c0c48eb919e1f2a402c14d100a23aca548c70919b1a64b00441987ca10622b4c39f0ad1229e96e875d15bd1c2e33486710dd9185e0928123003e016c05e43f7ae0a0fda256c617171d075e35c8413095a045c0f9870b03ad21de8e5884490c7001c3d28e4887630ec4a428b3a8c972adc54e864b1519216e2e287cc908f3a149488ad48fc31a6c3f048218d2a1bc2402c7530e6246a4be647e1a132178c89147cb962e0e9c5a947c18d36090416e935b2a451e3e94f86128e874eec30943f787ee109a2bac57517211ca64d68c6e869f587c1a792868e4f0534390d5ed2c590f2e07b94d682bf0f2c0af4487890e2d0238dc007027e4f3c89e4713a51629ba388d2a1000e037c77f470385d2505c82d4677a856184a33ad2b931aa1d7c59942b596be0ad479540b5814a609402e80b48ce7086c9d5466b873e32a2331d287056a39da32fd337175919663a9939c816b5c1405180a50586008405a462b8d9a3e8230bcb67099e2db2304c2192755171652383d11519170e35786bb15ad170638b86588b7f2d4c1d28b2a8aeb2dac5b88b2916720f3c5c444cb87a22f921fbc1232ce604921f5c3bf2045046608c862a86db0e6488443678d7a1f2a1abc6bd06d90d56c4f90b286a709147ff41eb804607aa0e1c2a903850b8e04d8f4c818f022406342a585f65202147c51720f1005e095801683fb1b340fe42898b623fb2136c5b1178d06fe13681be846f15ec93392b90df2115c38182370ac909f69c783ea801310c400442778afa185a0fcc301268507c627589ce83d7007445341d78ec249da09dc0cd1c7904be21682a481671a7c3f0403987863842019c12f10b5005e1078352802315e46cf4007800e06cc0084007802e004400383f30071005e7718011000e19ac33181d70b6e005c376803304f900e62da947a802f005c2e085bf0c7a00442db844f01650046008801704ee1c84a538e608023001c1f9801128f6075c13b80172a35004613b8ee30022005c003813b007207ac6da847b03e20a220f5c2771dc6004409d8039000e07ac144847b1b9d07ae00b817302e200346df413b80223b8c0eb8277002e04ec7fe82e3051207ac6da81f182ea003471841eb8b4a05c46e2413b802e) (q (ReplayFast.packedGroup 6 0x1b1c6d948bd932e4b344c548b78b162764afc89dc916b1a7cc4548b3808600f401f8eb6913702b40014895a30642b4b0f866522e921d6358993c90e31d9ca4e486f8ece52f2081c1032ec2056241bc7532bae51ca419c2e92ace0022416c61f308d20469c2879f08ae08d4c7a44d589aa50ca400c74f2f121cb23f6d10507f91fae61c8c65069633ba380cb97154d01c61cb8071157118963618a808c1f1af4c3f4071872e01c42ef430f8d7602b452f429d8d1e1aec3cd85812706250449c8943114622bc8cf87e523a64cbc95294250f920c3c14e8701319917e637192f88bbf0e5c53f45b7888255643c6430b8d321d043b387a50b2a374c274830b098d152e8b28cd48a6b49d47d98de68a47054488a93031d4513966898c3f069631aa270c219043a1b6a26fd0af149e41d226dc1b300f1135620182428173286c05c44c1969e0f0c654449d94fe2a345b58ab6892f00343254493893a249a1fec2e900110d4634b8d0684172abc09ac00d2db5047649993e682371d2c01584031ecd031e0b4811a802f1c3c870400392ca000c7d880171f2e05cc7e54017a3ea005a001c0031f52006cb75401780063ea477a80171f2e25940b7943d2dd23ec200bcef500063ea40208f9d0036483c1868329064e3e647d88d9d106e20cc469888900823e740018fa90036483c1948f990416010c7df83fd007e3dcc02991f1002e04b47e385b70a4e37b200bc0031f52014c8f8859f005a010c7df803f1ee60d8c3f5922d0926183c7e34003818e005c020803f1a863e741078f730256010c7df805300320d8c04f83fd08e604d44088895023a000c00a87ed07f247d47de8f972e623dea09ac135008200fc6a18f9d041e3dcc0958350818f010c7df805500a63bd41fe81af018d10ae02a8053035d031e0168135008200fc6a18f9d041e3dcc0958363018e5b4a1fec429085a3ef42938fc68423014c02c850f124d005e02a801b002e0c340874135861a02aa00bc03f1ee6010c7df85331f8e01046a18f9d041e04ac02a805906c625541088fc3085604d443a80170ede15742d98f971ef6149c3f588431bd904d60218fbf1f8610ac020803f1a8625547b985331f8e3e74107812b06c604d49628f970b66271426a84df09b626fc4e48f7d13790846020803f1a863dcc0218fbf0a663f1c7ce80550b6253ec4e2876f002e21c442185271f7a3f2c4af842907ca160c1fc406f88c20972004c06f001242520b1c5a3169104462f784c12ab102463c19720811f0c84396407f897201fa004c1b31bf220b42da911f1d1200242ef84971c0d00262cf85b5012244942d991210012447c21b812d20ba03cc0888e891c124aec04784791c0d023e21b854b119628c445984a52a4e62fc79a806902d6023a004d11f086e04b482e85332236058c79a849702d601b423c808f0fee200475c88bd0a4613842729119094a3d8400483e32f82449a0b1c533223604f482e811101c65ccc7d185df257608442398475014a058c88c42118a66446c29a8437025a04f401b91a5094a199488c85f92406449c01790d107fa0874108910b21d20ca47ba43fd806e04b40178031086e5ea40289327116e22243b984e514520ff22fcc065041210741f190ce8a475b1c3328fa30bbe10f625296de82c7470c3128f808123058c8928dab1f46024488c85b5223e167c293912123ea3cd423c813b0cca446a0b1d1250b6a447c6d585df1f46024488c80370b3e129409e85270a46162c89081631eae49f409684371e6a00b423c813b302e446c104843d24f6470cb7885f92a0221ba0e7c10530a902462da911f11360fcc01b859f027a03dc150874f0b665dac89093f11eae5ef428b812d29ae3cd47d185df0276446c04884a5302a1072048c43100621384c0b88b7116a08244458a3107fa02442e381cf04aa079c868489b88e611dcb8e8f3482c7058c150482d80de42520d6c4b30cc901c61cc8a9c80df01c40378a4680e34494037817302d205c4887905d1e6a5ba407b961f120e3214596406f83363a24b0f92b100de27b479a8171224901be0cd961f1bde4ac4705900b2f4e447c701807d1bfa00dc7af8dfb1d0e3a0c89291fb264a37cc0d68e111e6a20a441684791462226c6cc808f09c21394343807100de619c35897ea9c23085c10890d1228243a26f9d61f033637cc9584e0b9d1200b4703c9ed1e69380e215843122365b1c88c4dfd818a035c05e84b9223d37ee0948df9ac3e402a6f9ce8913d937b67e58fbd1f8610c47a242d58b760b526f1d133226e545c79c49b58a1631244da8c3926ee4de439b8c45126630fa3dec6b30c1a1ef474c4dcf804e4f624edc9db1871370e100837b1f5d230e1ef85e3058d213e3b1884e828b370c27d81450efe16e46e78dc301c6230c09e959097031a6422f86c52676286c5c096189187373c07188c2828b1a6427d88cd126e0ed40a28b89971237620a2c1450b3a118cb8a81450b3a15bc6e183b50e821c6c6794dd7807e4a1a0a2c4fb1b7e1d9c36187051b9e1a646eb87410289375e07288c29b9f13ec2a98e7b093e40e40748dcf240e08fa6e7c4fb311a1a64c1e859c9b8b5f8455c4dc39b86644427d921f093e03942a992070f29370e27d8dbf8aa616e21e4c3c91db136f636887d8995f489c1e883c3195d213e35c81f3109d350e7ce83371ee5) (ReplayFast.packedGroup 6 0xc27f409980060262472c0032171001600180048347000c0d148d1800642aa45ec0031edd22de0018f649167000c5c3489f80062c6204bc003012d226e00197f68eb7000c47246ed8006227a316c003229117960018b648a1b000c74844f98006266a274c00312f1131e0018dd08977000c57a44938006393a233c0031af9119600194408887000cac841f9800607e2215c0031cc502ce00180b2880f000c4994401800647aa1f7c00324910de6001978885df000c25d429180064782113c0032bed084600194148387000ca0941b5800657820d8c003259105e600192e08233000c1f741138006246a083c003036902ae001897280cf000c8cd40598006119a02bc00325050156001927e8083000c911402b800600aa01ec00300cd007600e86c3007a13a427d804106f22a042ca4041803a00f427d8040807b1b0c34c86f3007a014e074976c807b00f400e86c30d321bcc3d28b251b9500f62dc801d007a010698f8dd30081010e98f800c807b1b0c3d28379150229242ca401d803a000c361870526761a6437786f3089a010c3d2803d13464c04a65893d0e3a5564bd380532dda10046e88594807b0c043a787a5007a1f543964053800611341808699065e08acab584f90c8650cc468810703ba00ac5bd8ad504a2119201ec0030d861c1499d80432bc200f2021c0030ece2874af08594803b000c18098950e9e1a6402181450ece18a450e8dd314a6578400e404380060c04c4a86c30d32010cac29417071e0464c1b80d10cf65a84416832f044e0b9c27c960f2ad61bb2021c04300061e9436186992fba2b543a787d516cd010e361893d2996268c38e9301263e0c04c4a87a501064264b0c961706021a64636800301a2101c21184011d3501063d286c30d3219f41288379184a4c04021923118da0102021c6c30e0a4cec85e404184a248c402084fb2179010634c86ed143208bc58f403d8d321e942ca8dd32676131c5248b3304a200f41bc9231260231b201ec7a51492093c0e1817908861b0c585933b0d3200f43b5803f970231b201ec3010e9e1e949af882d01a100763d2876711fe165496f935f098d006e5858dba8033363485740039312010c00c829100aa014c00181b1007a00fc00d8427267e164444d401b8032010c02a801b0faa02ac99f856f12a90066021805512ca014c00181b1003a006401e803f00ae0164055933f124e084428684b714c602741778113008226744d5837b1e290106020803d13e5044e001801d015605244c08a41144e5d644e44043803600640ac80aa8007010cb52805900aa014c02b99b70d4e000c2d8842b007a00fc943933f0a4e5f3a021c42b12ca006c00c803d007e4a1c30991f70e45000e4ee842b12ca010c00d8019007a00fc94393c10006184c0ac818506f637dc0b9901e815710ac4af401d8856006c00c811302b600744598988803b006c08980190926056402985710ade162c00e80ab093e4f1c3d397ef091e1b042f288b7144a1d6c31648b78bca1d74316c01b02260064249815900a615c42b7858b003a02ac24f93c70f4e5fbc24786c10d5617943e4894f120227c445b93f513f102ae4b280ab0b0e006c089801902b2179402a898b198a28143ae86bb0f92252c3f1862d117a255650e810e8c5b259405585870bca044c0a48955137a28343169762917b25f43b6401d8036124c02a801d00b205142a9874127e2043cadd840c892725f40558965092616142c3897a8927124c459897d0daa22f42cd497b9306282a249c4730226179405588b30086259403c888f12fa006c00c815909262654532875b0d6a469c4bd48b3807a00fc6fb45e592fa280a089c97d0156259402a8053007a00fc02b8059116626640898a150b0e0802089c97d1166179451a89cd028a044c52148b3937600f401f85e51312109c1df80ab12ca010c4598079111e28cc948894b0fc62634505897f0b0e53ac4d0498d916625f44c1d2cd0b3522ce4c691c912ca02ac01e803f1312263410085870b16157c21388b300a6010c00c809f198a28144bf88bb0826267c1c989830d22223c59e8a10931b00f401f8989040202ac4b2857f13c525fe4be899707bd17964b2859f00f225f402a8053007a00fc02b80590bca4a1c4cc45e5931e0efc4c68965015616144be803d007e1d6c35a929324c6252c3f18f4129d625fc45981a113520f7c2f2899716b218bc5d9497f932625fc023897a931f00f401f93b4931b25942cf80790086223c4f84983945e4724507497d80aa014c01e803f12fa26240d8928712ca25f402a8053036201e498f8767003600640ac933f070a24924c0c965034227a24bed94f12ca010c00d80190b1a163c0ad897d130226544c7898d13062644209814f20ed2606ca7858d0b1e27624bec58d0b1e653c055829113b225944c08995131e26344be9313132127660298055035e006400d815b116627c44ee841313b126a6020803d007e26a2055c9fd003602ac00c815900a601540d7803d007e4a1c4c44a5f8d8619f2055d5ff015529663578a58949f400487e85332205286ec6a90cc938b46f43e449bf8a5e2cfa4d4cfe31f0a062c822499784820b74363935085230f54148489b807a26244d4889b13b1257e01e8dd692ab010c020861f321d241e14c800885230a4462a8ace91a7457c25391589197)))) (q (q (ReplayFast.packedGroup 6 0x5ba489780f722c210dc8b0819d033e1dbc85693270432083c10e8215050a43dc81f82b321b10a56044992320f907f65578feb02e2409a0b2c1b302ca587c5578b49209607f421389ed1e1605c4838416596922abc14a81b32c3e0594a9a8f1882cb05fc0b28efc853b1c7c1908bc4852b2d240fe89ed2c3e18dc21341fd8f521e9c0fe425784ae0f441e68c2884af2fa41e98c8e83fb2a8470c41e1a1a6342a0cbc30103fe2494bde4161abce091a054d8950d3212ea053c2dd0d361b1c8ef92652c764654226919c80af517455a403b9552115414a803b1572142c55d403b88aa2ae41fd8ab70a9200ec02b81e112961f8c4dc91a280af00ec2a487530e62145422a829507f62aa422986b102c21a1423981e1129e25344a588a3115e238c46b87e3181e25a436e94552346183430d8619059e0e4cc5d8197014e38ac0338057148e052456e896f152602a42a340a794ba097c12b8dcd1479015e28a830100ce4aa45238155061e29bc25484ab081e029c0fe8057005613e41f841978eda28740cb41e18cae2aa201dc549155205840f0873104aa0a743a984530d621a14555937114b2253c4a688a3115e238c46b8c0f095212ac7158969007610bc06586030c364824549836f1546505c52381490a8f24b4bac41e18a922aa435886852e020e4c12a85490ea62aa422986b102c21a1432b8a59129e253416788a3115e238c46b8c0f095212ac71589690076103c21780cb0c0618340f083990aca2b745498c31148e151c18786728acb11cc3a586a12f76372404494992bbe4be469f85fe83c311cc53d8a8306de1d2c35081e12f7629f46e480891eed152614a8aba87f70a541fd8aba8a8b28741ed450b8a162ab21fdc4551572058455483fb0a8a1d4422986b12572253c45784a90ed2278c55545459556142c2a9874126e256bc4a788e312d2180c3c9854515d61e9c492813f063e2f122a2c8e312d2180c3588453115e12a420793ed14de0c3c52345418b02271437c93e487f7166c14ac611052a013c55481610d0a1504a48860330b2245c94288a107f5150614a804f08aa058423986d50a0a1504a57918a8a831d9c26ec7410f1a280420cc7a50a2a1c6a1fdc74108a61634556857b2efa39f42b2429587f625dc4ba845516222aa422986b102c21a1414a8a6f15c6106445588af11524a1445087e311d224549a686d90dba2bbc2c68d090b0216a42d687bb090a38cc2a2854104be19ca20cc6d108a61ac425484ab081e104c583876b1922180443588db11d225040f78a97269a1d94577858d1a12291c2c09383022e16b437f818906850a56571879b08a61ac43428419160e137420984a9115a22a492b891524a20a5436e44198f36114c35886850ed61b2464888db12824d3457785150b1a342452385812706516450b872f0df622ac62291fd06c208f47fd43fb88aa2ae455484530d62058434287310e8a26742c0945527ca37944a08549114622bc4719775095216bc20c889907f51d160b08aa9155e114c35886850b1a1d144a08939115e238c95584a90db2103c301860d31262b7c9a68aea8e8b1cc4c8b8aac8d3b20940cd81948c232ae422ad6db0e8e0d9e22a8aa902c21a74556839306ce2adc22987bf26f6291c55586a5156236242898a610c222acc3b59301077e1d141d6938915391d161c98a7f044a0994389469d82c22aa422a839306ce11cc36a858d0a0a2abc02781b3209d0d9e55b8abb0ea6114c35886850cae29644a782cf06ce228c45788e3052612ac2548e2b3276029c2078ab10c06183430d869d0e8a3724559806b2f6607f4ae981fb0c960954a4f81e488ab1cf422a87be90df24548cf887086cf517453794bb06ce2a7222ac86f08aa166a438d29d15191156438873d0f8621bc2a985b9027a167428a8ebf302a11549ec49fd822e2a32438c86f0d3a1b5423992ff0e7a154c23987c30b3a42b475f965308ab115490b486f88e61b5400589fd009e2cc443788710b7208c497f941e93fb11cc36a8505155e27e6005804f209d27ce7828ef5030a3c8228ec51d005527c63678b0a83f34aa40fc49e98d023f7a4f1caa908262aca4eec2dd048263124eccce319b2163466d49cdb02a53443a3801f0f462f1c09e810f0e3a373a4e4ce55240d26f628c83090e5926eec1b98069353117c13349a1829a5032410c62f104102de22184f5016e28b49108db2933f255403188e4933b1cc42a193e49337167c2ca41838292066c0c093db03063ee4a2584b92139266604191c88f5b15dc3d64997829a15fcb2c48b18da622c24cad2ff0b71264e08b901693233f0ca6f8121274647524c7c1732eb125ce3618972931b1b0c4b6498b874e091a4c4cb9f07f9260e84c992093034baca7e92dc92ff0fbc831497d8ce219a407089b692f7189c3b487f086a7131c1ff8352800747240ab9429000525e63a78e0e92e7505c3a787a50d36007456a87e116cd105e2bb8731082d259623184071bbe3dc4499495f8d3225aa098c1312981040e5a0876f16920c341af834b0b0244ea001c0030205135600184d49003000c400411d8006047208dc0030235090e00182428fc3000c3f0495580064c5a3bdc0030ef524f600191cc8e7f000c39f4933800648ca395c0030e5518c60018630924f000c7db451b8006146a48dc00331e10bae00182ea89ff) (q (ReplayFast.packedGroup 6 0x64acc5093f925ce05941d6904f04de0064a258e47195e2cba05ac26d02ca1d3c3df869732560eb4c509545001202d44fd916b22ce160c8f340b584da1d3c3df866132560eb4c509545016a06cc4e98f23285909be136992b075a06cc6fa89d284db09b4aa298a132560eb43a787bf0cc219a434b8165155e06cc13792e727f2006454785271e9509b6aa298a132560eb43a787bf0cc219a434b8165155e06cc137800900ae0b241368803003109be82792e717aa0b242b141658e9e1efc34b866132560eb4c5087d90ece06cc0b2800d02ba4a7c5578a470b22184c282826f271505963a787bf0d2e1984c50992b036605943ec8767001a291c5578e77055b048ca258c89209d0596c9583ad02ca06cc3a787bf0d2e62844018019215e41d48b38c89211a05a4091826d23f105965458164853b030436289b685230fc401542579692095c01742818e9e267a13cc7a124d109c62cf8bbe84c3197c676425b8786148a106c9cb14d908261e28e5a83eb551453c41e991ba2dda06fc4c501bd07561d8911c81af1d2c06b41bb8e2e0a720d6c735062502e656a80b88357148429441a98a422f0a0d3c67912f9058e3d489bc82a715fc2b540139042004a094c5170fdd03d63cf924c81bf037c25f40f38e4a27aa073c613148d036e2ab85590079035e2048631318d03568b38b732275033e14884930f29032619d8cb8818f3fe41308f0480e70ccc03940b1a262458c3b99168811b102c956869f2c2a1002036c06d1dca27b203ac2bb2ed101ce87b8333204e0cdc897406d9b56274a028c143064e00de72a81ae8063005401880f1229500c6018906d006e031400a80e9001203747d880e31e8600b4028914f086e01b4252805f094e451c20e80292c3e407c0c5805d00e65b14adf829303fe43ca039c015006e038c7a1803120da0314074800901ba3ec40168051229e10dc03684a5094e451c332914308ee017c20e83e3100e222c548406dac3e407c0c580f32dbe201c40697a92daa086c106914722aa48848794051806241b400a803701ba038c0398f431f621324b0f901f0a4e450c7a591532a5605ac25284a71ec2451c1f1970a806300c401bd76d002900c600a915305421d3c02f80c501d2037407180091f623d0c01684792e4e1324b0f901f006e453ca33812d086e04ec8a39309084210742528075302d005603690a50162453c0a085272286454c04685a52296039c00a8435085245545109146802b02c48a7814100da42948a9808d0b4a452c073844b007a082429391430062036cb0f901f025200dc3cc8051100e222400a84732e7a0fe48a383e32ded0056058914f214a454c04685a52296112c06d806d002a587c80f9705217e59047d8843d20d902360468015169102c604690a5002a058c8a9408d80da587c75889ed04b501d610d820d22aa17dc879406da14a00548a9872301925b6c8a98015214a587c7588527228601d42d2914b089601b403f825a80db42948a985a52296112c7a1847b0e46587c80f808d20da03cc03680f50ff61fdc44588152e7a054c8a3855f0aee351c259859306aa013c586408da14a033cb0f901f02525e9c7d881a72e8501d63918aaf002b587c80f90a50252167c03a9153002a3d0c391808d0a4e16c48a1914b08625b84b84408da2a6429403a859f2c3e407c094914f0b72132404697a720da05fc06396830a6611ec8a381ad22850236b0f901f214a04a47578eab1f62096c271806b0352209c4148eb9146202c4ba1808d08a61afc23e82350fe64bec254842d0a663aa200ad0a500ea167cb0f901f0252454c00a914b0b72149c8a1843108ea035c8368fd302fe1c6406a84a507c60f946cf40d7802a452c8a985b90a4e450c23a8551214a01d42cf961f203e04a475889ed04b603541f183e5228e10742c58f5681ab10c41fc8843035500568a990a500ea167cb0f901f02523ac42d8914f01aa031c83689ed00ee42fc12d973108e6450c4498433002a382206ac5b1229e039c8a990a500ea587c80f8129006e14cc8a381ad096610fc8a1841d006210cc01483e326121d3c3a0874b01aa41b485f9211242e11cc27d912b00c2433c32381e921c9035685280750b3e587c80f8129006e05fc0b48db12e565b44415820923ae01042a7834d225503268a785a3155d01d606b914b01aa033c06481bb221e3d0c7d884e700e906ee75880d5019e03248878f431f625c14b4e848d092a0ab206dc0d7019e03248a58f432cb63ec203ad4d504aa01d406d8eb104f209c414090d709625a74224829305ba0ac48aa8c7703ea43cc8a1914703760754a96958285670154c3e429586524f42142c7a90f460ee42084215889a13ac01e420f8d3e1d2c205961526fe117c25092cb039a039c04e844d336e0084322810d30f507f636a8c76806b2d245a3857716a500be0d990af16920594b0f81b3005e00d4634811719cd00d65578b49033a067c46e8efd13da50147ab8ff7044e05cc80c84d716365ba44d5900f043227947b580350ede07f481296110a4e273c186902122e210d491c41fd9ed600d403b9327086e10cc29a9731204102261589798805f0594b0f81b303fa00dc07b88dd16922abc04290af052a022401680f7033e06740b88cbd2f4e535c6fa915d0ade5fec10796110a4e273c196915714e240fc01790d8841f) (ReplayFast.packedGroup 6 0x25041a891ad11de22e48d58ae516122b6c588924716190d4656e8b0115a62bfc8238afc86670fcc4178901235a0ccc56e433ba392118c28a976b00b63dc4ba4430f862607a43a3808327ce005453f85150b1a2abc2c891c902922a7447383bb155608e417a837310fe20bc48083332ed60a84187433387e6101433291ad27ba2b4c57f8ad12bf22bf2189c1e90e8e1cbc04193e7002a29fc8e4814932ca18941f983ff0466131c54e88e705ea0dcc43f92f5105e25148d68247160507a68e481e932ca18941ff84c704fd07a600a808303d24f9c523859123925844b1293f12786199418941e9a7ce1634557859123921b5402793f12786485c150866527ba613c7b88ad12175020e00a8a7f0b1a2abc2c891c90292118c3d395eb0e8225943b3892504760414a4388e702b2020c31281e9009e485c5e3830f9ee24d720f4caff161a2a94346823906d900562c68591239205243d3874f002a0c3caf589650ece24940828ffb205a07a44898afe861f1d3c2c691c9061e4fc41659753083d0c3e00a8527061d0c4e54a8ad715c22bfc9ee9795022e2c1442a9032861f1644332840527ce472494f858d155e291c08581e9152a2b846908aff27ba5e5408b8543160a215481d41e98d321b0c00e81e8802b472494f874f0b1a2abc52385910daa013c9cb93f127860fcc332830f002a2b8c9ee979515b22a5c5838ad1022e40ca00ac10d0b1a1e9caf58767124a08ec0d981bb11e20052187c04f0daa1dbc9ee97950eaa41ac568830f15ba2b4c57e854322f50c3e51d8cbf0a86134c56642f9ac3a057a15dc3b9003a0ef2054c6c301510ac649f88d712861d5c2a18c3101750ab63ae8513280224e43dd86490c9e4f32131d37d041d096e1e88a468477000c492403f8d3200fa105c463126615649cb41d18ece4bda0e5c4a51335057e30097c10bf900e6b3e800b1e6200e40cd815f13a5067e0308063033d05ee3a3800b0f462f1400c8445002d057e239803903365b6c0af800b242e58443a3806300b61efc34b817b1692143c827417b80161d1c3df8697242e11cc01c819b2db6057c9bd819d25fe162c2c7927d2ca63acc5a88b55168e2d145a589ff169d057e0058f3102be00e40d0819b00164dec0bd819d176230f4681808b03a2072c67a857d029a3c94c378f0e83971d1c3df869700164dec1058ebf0a2a055490b8b6d1d8601840cfcea11c25067600f85b882f70e4c01c819f033a0684239800b26f6132412d817b25fa19fc156857d02e22ebc4f08cf71876277c0e8873b056223dc47c88a51096219490d826303960c5c18c865d0476086417c83f509050ac6ab18cfb18764b0c8d68cfd07e63aca156c00b0072007c97e867f0e8e11cc12d84c92c4a4dec136808b17662e6c5d785bb0f3e115c4d088db11b2228c23f83f31d6614b45dc8511146e2e82136cf03030a05fc77997a71e1d05ee5d88cf50d26022c2be8457029a05ec40d848484b70684005825b041620d464492171d7d096e005858b2ac63afc97f921682bf002c1d940398072022c057800b1e623c820a7cb4718ce045c67240af801602960d982a1014900e600580af054202bc01c857d0b0611cc00592172c22016c3a387bf0d2e2ebc5d8858b25a231dc2dc40af801602bc79889d28073432401c80af8366029600596db139a0c8a01cd0c900160a8200cc00b021e009c28c93d88017002c00c874f0f7e1a5c330992b07260eb4c50954526f6333c688803902ca33ea01ccca9176e08e42be8457029e00e46928ca919da057c5a740398b76515c6908c6f19da2d3c39980388017059412d98a132560eb4005801907260ec40528b411936331c662826d19aa163ccaf8cc330961ac4057426d8d5e1d749d240a5803264ac1d6800b0762096c3a798a1003e05743d195450f7e1984052808b1e1e09b42be8ca084db0064c9583ad0762096c0ae87a1047234ec5a38ce504da3b6c680426da6f633dc2dd801932560eb41d8800b003e1d3cc50815d04b6022c3d195450f7e19840528f0d0f8e167c2c789d91216587c2998ef6814b2dec05280e30b71096e00c992b07260eb4c50954517522e945d78b17175a4a5446f92f512922e820b2d92b075a002cbaa98a10e9e4dec00f851527e24f64b2998150b710066c508aa7003264ac3a783672a8a0e4c1d68a61153a08e40b28abb0d5e220c54641658b1e002a00cc74f0f7e1a5c55a400b82ca0064005874f0f7e1a5cc5081b3291243242c18cce82cb00643a783510f7d00660b2801932560eb43a783db009e0c9c024400b82ca1d3c3df869732560eb4c508aaf055a1d9c0058a4704b6013c4fc80492bd209b212dc74f0f7e1a5cc9583ad3142551454a8ac7154a299c87d825b124a2bb2156c74f0f7e1a5c55a992b075a0e4caa28abb14c209be546990715390596c9583ad092e64ac00695450e9e1efc34b992b075a628452381b3155e0ab4136904f059602940b2426d8a0a2f542c884bc82cb06cc557804f09462b1ca448f5a816b0ba402b800880331d3c3df869732560e4c1d698a12a8a059413680b5059e18fc97393f9246a274c0a480191eb63d2c293904f1a0e31a4a1d839b04122f5a00cd5450e9e1efc34b80b50c7e09b491a992b31424fe44e9814902ca0e4c1d6801918f635146a4820919610066aa2874f0f7e1a5c05a863f246a))) (q (ReplayFast.packedGroup 6 0x104c79b8b49008200048189135066e0cd41a043138d7614fc2a98b49099a1502147c71f1e920fcc1478b49000233ca147c4530d1e13342c091bf0625083641a8b53038a05142cd41c58f4e07145a091c914920734c4f83ff041907165a28b550b162d243d584690a2a1e9c3ae828f169a1da444788ff124a106c0e283131272467c3e487cd0d7a0efc5908a77165a32bc12583090056055c1c643138d1e1eac9c1998d0ff21ce45a58b2b008e28744ea428f8d1e2d542c58b490f5611a436287a725ba253c4a589010fc64e0ccc687f90e720e4c5a58b2b0d2a04a4023867d13aa0c04263942084bb23ac2df421da85e2c5a104c209165907d611c823d162e2b04590412f8f8a2d245a887310eae261c4c28853169e501c2d585a9033604bc46b92eb0ef2134421c821d00f2517a097c93f129a500a089c62f0aa603ee000879480a316cc1f995eb16a61e6c0a28b4f0e82102c1478b4b0b761cdc0288a010f2a08fc0fb87510ed2180c5aa8b452c3e2d343568b2d137e0c4a028c40b0b6a044c8fa957900a2388c58b8d1f04b901362c68b4726f22d1201bcd270b0e334200cc019302a5d0417780370542013407d8ed51e7205ac89d40fb9daa4182026d8150366043c0139625054206bc07580dd018a5d04177859f006e601c0268363001229d47f090611e2604ac10c802d0b6641fc83d8479086e04bcc0b973720ed0136026818b2c4a0cac0b58ef4809b5894820816b1e0900660d98037047e06bc06e98152e820bbc01b98072e4e0a84b12810f01f203ec3a0802503ea013460387690406006499083ad07bd07d6012942107b607d488783b103fe48f410182c90ed219e439643b1a2263eac87841f5872e07d45ee43ad876e0ef412280dd202a22c41638e8b268216721cdc66121050dce5708d710afe36021b3ca470b7e00c219dcc731a562d4c67886af2ec50ce65aa8b4b169e219c5a8431d80762a9a157d041219237dc0c3810922cd0a6e3d28a5e83ef5bc43c84199815a2aa2071c0f7280a1dc2039c00119e600043ca86390c76189c317977100820514387876729c21674296813d07d257140d898070ae600a4baa80dd242e06641018b9515f201cc5f24001876a051409f80010b72140c28083ef045229cc14d40019cae1dbc4bd80010e82558c09f8041076a167c0fb87f111ca25c45e3871b0c721dec06280e301ba50d41948327063e145481c8ecb2b2a4d7c8bb859d134606641c788f121aa44348a2914d203a084c09741f7876a05143c0831c808301041578dbe808301040fb85030a02246a157c1f71cae01060fb855312f61d0441a83b5028a167c19c814300820cec30186390c761dec3c082ef20723b2c5e38b5f00a20c7caca935f124a45dc2ce89a303320e3c47882af088e29341b38efb1dde062c784436782d611e483490651faa04ec7bc433b83ee154c1da8145063b0c7437a404183ee0ce40a18553076a051406e844300821bd219cc1f70aa60ed40a285b9063b140c020c50105361d0434a841500810a6e002813f141213fc18e801683ef154c0a28cf3270e08fc00b86390c5e0fa4ae281f709e21b9414d8afb2eaa1672160c70115710a6e9c381f7028a13c42648603047e25ec41a829b06de0b042c38cc517e2335466183cf19990b0655d82c114dd0a6e19c8ce11a3a114467841f786ce25ec9c38cf30c5e05142a980172b8a00a444b80270c720fa40fb83f32c3e180c3a8823f106a36fc765819b027a06bc08780dd1196248c1ef859d2e2a5d540a4922907260a6c2ba80c906750a6e1ef961f05350dbe546858718c10a6e06480091c4a0a6c5f54367a70e0d563758dbf01d204f4221435186f64a1a19dcc9919065d5c5f64339998a34d46ad8c7f18220f3c6aa4333844e2872189d75d11de467c45c83390fe9020e9bf840b0d3e4ab4250844d2ac1005694580b480072984556800301061e9c13780150b3509be5c0989e841b131ca024083955a000ccb283ff0d3200548e485150f4e051427d988f30025d4c7c48801280a131c93c8a808007586c556826f002a07a404183930006083455d8ab515622adc3438332841b29fc10683a31619000e1c9858b03d247242a9828f11e2000c11d84c70ed20e241df8abb156a2ac45598aab13c6540a187c9f304be0022041caad04de020c175c3b90061020e00a833b0062020c175849115761abc18942eba3920e040ab8155000607a43a0855304764f0c17587692dd2067c9c392170c820cb476e40838676162c5708b0f161a1d742e1808284df2ab455a826f006229a419d801527d2000c18789250ea21da455d92b9129e2ae435787372d7e380219dc1e915610cce3a9897931ad0c3e9f48015006208340f48abb0a2a28743a880312572253c55886af1c6e2ada106c01514fe08341d186af162207a4c6b8b031c6e253a137cab5155a00541878aad072600541378aba861f586c55d81e9061e08ec3a88ab10d5e0e4c189c08315710c3e35781e907261a1c557830f0d5e2aac32c98d5129a235c0418d1716210c3e5819701160107a610593e681071a3482840158b1a2abc00a8a7f010607a43a38313061e013c570804f06a22c32187c5910b1a2abc00a8a7f01064f9c0f4872f0e8e0c4c19991c9061e055c19d4351a35624fc46b8d210a8630c4637433387e6101433293dd0666) (q (ReplayFast.packedGroup 6 0x2d4c5a380f516aa07d41568b4483eb291ca2987cb0b7e505c84c8149077e20f207ac01b169e558c00d8b4f00f62d1c5a980f51696101c5a88b45039707d4301841681eb03d4264807b0b3e00d45a9853f168e4d5c30a40f596a6006c5a786c300f62d1c0e58603044a2d2c34487370c2a24fc46b8b4525d657cc5a88b430efe03d2112c1cb0c0601ec5a9801b169e2d1c2038b51082e2d120e5cb4516a6006c5a786c300f607d45a881cb0ece101c5a18b4b0e6e03d20fac07b168e105c9bc8b4126fe2d2c30a8607127e2d3446095113125035e00d8b4f00f62d1c02f80630aa2112c227855701ae2d145a48b51169607d49ef89a5169a2d4c303841683eb01ec2a8859681eb2d1400d8b4f076a15642ab8741023a07d43ad80f516821a644668c6c81eb2d4c03d80f5168d07d65a28b5300362d3c03d8b4726762d0407ac0f528e9047645b97e881eb1f2c523405180362d3c361807b168e1c14afd88b7117a08bc58b8b2105ce163c348823501ca2d0c05986bf169616ec07a401b803601ec028801f009e165a028cb5300f62d1c6498b53003601ec5a380511692154c5a2804f16a24d145aa40518036167c0fa8939233e013c112401b80f62d1c10e8b53168a01445aa86af24e6252c942801b16861a2c523401b80a22d5410e8b5300f62d1c11b8b41168a006c9c88b4b0e6e029e73c8a4680a3047448a801b014e2d4410e8b530d0652442c7860316861ac452886d9168213242dc91f5093610140284233843a04c208ec21d023a04c603d8b4719262d4a08ed19f2556006c03d8b47168a6354422811d16a9006e053821d16a601ec5a38987130a2d2401a81f5128224e44a188af11c64aac8cf87e502622d0c00d82258cea2d52098c68308b21ac447a84d310ea211425584a90b5216b410d80cb085e04c20fac07b006a2d4c341828f0f75006e00d8b4482071cac50e401b80f62d1c10e803516924aac4888655270a2d04b2c86cf014e2d443b3874116a61a0c3c686030db6075498a801a814f08743b781f51692040c4a187e51272029c955894111462d4c398868300f62d1c523800d0ad209dc0188b3b16821f2c4f8859483eb08745a9807b168e291c0818939014e1cc43418b451aee04762c78b42809b01345a0410396a61cc4341807b168e324c3da40a78c162d5203dc12f014e040c3a08767124a01ec598816506fe089203dc12f020601ec5a7804f0b1a2d2428a8767124a1d04053859116862d4c52382091f9216142f4879312562502081c12f0b1a04bc03d8b4f009e2d145a8859116862d243e284d31af22d2c9f38b410a0a343c8c140a780f62d3c09785912e2a47242c690c70c66013c05387c5230d029e097807b169e013c5a2858d169216448e4863316825c5486389f92116225203dc12f0a2a040c59d811d0e821d9c203931f16960efc03d9715239211bc236842b07ae2cac0538395162d01ee097811d263e1d9c3a086c30f4e041403d895f168101ee2b88149025e2df45a9811d080e2d2c39b86890b761d9c49282f1263e0efc0818b3b0b1a2d243cd86c30b222d0c3d384530b0201ec58b869b14ee001c59082330d7e492c96a411d82062cec0978b450b1a2d245be8b530d8616445a18b510f8a26745a091c9023a1a640fa814916961a24714836d169a2cac3b5874f1579040e0978b450b1a2d245be8b530b222d0c081931f16a226745a091c906a61892081c12f0b1a14543ea81030ae60e1452381b3124a01e2081c515025e1f5450e8b2b165a16345be8b5308c615c4081806716a20ddc4924209948e16fc50e9452825f04bc10e8b4f16aa08245a48b53148e16141548b44841309bc12e833716760c4c0a4812f169e08745aa945304110cde097821d16a608345a18b4f16aa14545238b4526e2253c4a588af0fc623845958a1d0ed22d342098c0b1706180c9ca937f168109760978b4f043a2d4c3418b5516a21d4c0188a4728a60d9c3e5830104ba46c419c431384de04bc1068b43169e2d54b8a91c900ce19bc5a08b45099e4dc4ad7894f169a32443b48dc084df0e4c0978b4f043a2d4c341820d16862d543578a47168a1d749b895fd12961cdc3f18b4b0bd24fd42c38b40843b0874b0d8b40843b00e4523420d96aa04bc5a786af0b162d241068741168a63543ae894f11462404137821d167652ec5238b1706262d0426c858301162714240853f25a50c4e9f486a304160df44d493a6843b09bc0978b4f16aa2d14c6a894b236a11a428a8573029208745959545148e2c5cc758b2c843b0bd4b3e821c84df2d140978b4f0b162d245aa8b5304de0aa65a998d512961f8c2f8828fa8362d2c523825d28a508365a8820d16a61cc42c58b49025e2d3c5aa8b450f8a214c9d8858116964f9c5a0420d825e162c5a88b4f16aa4dec3e293b1169504be09781c5aac62d4a097cb55038a2d443a985150e6204bc5a0820d1686195c4a7894d105e240446b93f316961a2414797ef168a0fcc33292530b9a2d3430186c1321e644c1548a80851f2d445aa8b430cae252c3f185150e621d4c4a688d727e62d2ca0d8b4904df1614523420d8f4e09ba097c1c516aa08342c58b490b0204bc5a2420d838a2d443988b5516862d1469798e6838b20d45a981c516861d045aa85150f4e08345a0831327e20a3c29587692c3e2d143328b2d169a) (ReplayFast.packedGroup 6 0x576400b4339803e02942dc42f185e20ce4b0d8cc6867300e455643378d5e346c36c406580ca0174284431b82822652189c58b061f0c7455a430b956e00e466842f18016558cb0d8ebf0b160a8490b92ff03390baeb1290ef242e03dc0ad863f00fa26aa173c1f11aa10b9601d8ac885871ac43578ce2835b235c4309797302606b2154c03f034233d2147d287007d0a269d1806c83ff15fc0a693992cb1009e091812500c2009c01281ff02bd0a1647882ea85031a8485442778c7a1dac8cc426184c20022137d309084109b62bf872683b30c0cbe881d9065e088c6a8425f85f60f0c28989353096144cc6c425d8cca57142fd422f88b2104c72e9608845b100485f42158da24972108ca632f7a17920f5c9c1217d079e02b890523cd072e36386f12f3e20fc1cd41c3828e1e2c90a408f8e9e023a0dfc74f06361cb20d3c3d312b904662658c0481af020c10a92ac81731b4c05c40d192765022048c57f12cd01660868059014203442dc81a280b30c0405080590dea04640488ecb071e48a481c8fdd05361a5406b411980ca01740d340d78e9e0c040f3802123fe218a068c0910142016437a83010e9e3fa40a08521034e017406891fd1011034618080a100b21bd47f48141034e017429380d1249e0462068c3010142016437a8fe90282069c04880ef06020284765838f00ee1ea4025852702821bd481c874f242a03442c597ef01ae4e4c0fa869b281d069e01e84650691035e2f98f1681a31bd42ce927d2af6248a048c0a100b20c0437a87a901221dfc02540918142016404886f30d325fa49c98ecb24520c041c785b90e9e08b43b38863050206d41e580ee8123028402c8ecb18a1016602c80a1021a36fc18081f10e9e024406d88e50ece08b2048c0a1012201646df874f01a2035c3c640d185c20284048870b245201643d4830100961d9c1ef409180b202443d4810b0dce1b8431780d112d648a2068c3010f5208440df8b91065d024605083010f520e3c0e186710e162e442e881bf065d016602c81cb034e050418081f101421d3c3d482cb242a14849379739243e1cb49148109327e1f542cd40598396069c0a0830103e21d3c3d4852700b2008463a98c70aa2034401e4059834e14840d383010f521d3c05081cb00b207c4048832f03b2149cb0c81198e46126c7c84059860202840f8822f24521d3c07b802b03d611b408c805910c616720f5c301014207c411787a90e9e149c0a08c8b318e0344b9c81ea81a30b8417280d0845f0c043d4874f01ee19ec128824f24de1c2c015805f0a2e07d439685f30846162ca9741cb834e0c040f880a10e9e1ea41c5838f0a42012c048832f037e57343ea876c834f028418085b9209e2abc0d39417071e22ec1289618834f028482785b9155e0c040f88723140e3542048c0910e5903ae41c8a60818f34c467840a1814203c418092a9007e57fc07584c90062072c278850309f616d4033809f0ae205543918aa9156e2a9c55d8aab157256bc3988ab331ce1b041b7896d024a045c0d38a610652031a0e5c0a1039608b60d981a281c31ea49ac80e115f60a72078c59709e21672050c0a10faa028400e80f10fc20c043b5871d01d648a4a36867b045a131ccb1858d0b225c8cc7183f100ba11846a840f1814203c407b87d514b503c605083010faa0e2a050c0f10f521d3c180872d0a2e03ac00e81b503860844361822f312a097c4fa825d0142002212fc4af08e102863a7872d0a2e5bd40508a55059e097c3728ca318ba11c212fc2cf007e587c36186ef2e8e1a5452982331f5e097c5d98b9317722ed43038dea84bb02843a78ae90e460b02119c26d1e39079e0f38d50845f0c043a7896d02320764c5a97d0845b0c0407681f124dd03ae08680eb06b2072c31d879481d70fbc180874f0f5203ac01e84ef0b2a06d439687670b3503ae0e583010e9e1ea407584f50b2a06d406b872c843b08c41a441f58216149c37641cb8602050410e81cb03e9087e111821f065d08960a081f4843b07c424941cb843a0c043c1832f0bb61dfc3b381cb32c6178c1ef991305120b1a10ec3010f52012a0e5c3010f52426491497df00961e0c3bf832f0396658a0fac44b0b6215720f8c22d1219072e07695d4834f00c44788bbb0602291c078961f03e2072c91497df034e184a0f8c38f250e092c0d341cb806223c4b0f80f103e20e1c07b980f148e0a14bd3808513ea072a0f8c03111e22eec180832f016a315c523942101e2587cc0797a712ae072e018830f14c107164f6928682630b0c3f48a6e82270fac26f40f5ac5e1da48e040d78ece068a03dc9a1102e4fea01fca470466029c01a801b169e01ec5a380d70e822d143a68b4310260ed45a6803f0d6a121a06bc0a716a208cc00d8b4f00f62d1c5a293450389029e0268b5480a3000411f404d80362d3c0e2804d00f6165400d8b4f00f62d1c5a2805116824de4b108b5102262d2a028c01b169e1b0c01a8e7b00a61c12026cb4500362d3c01a858f169201ec5a3804d168201440e58b5080a31a6436187410ece0c2c409933b03e20a02026c07b168e006c5a7937916a24ddc2038737169500d600d8b4f01ae00d45a495630aa615545a98b4516a2029c5aa813100a20132053c01b169e00d45a4956316a6154c5a88731168a01ec0538b46806b01ec2cf821d006a))))) (q (q (q (ReplayFast.packedGroup 6 0x509a262c393075630e45558f410b0a24fc3be81ad19d112fe2cf87670e3e625425ec00d155512ee30686831d321ef40f9890115e224c42d08774869b0d0c22a8030866f1b1c34d824124ca22744ee40d98e621d7cc70883714460cdc41d834d0266168406c44b981d2556a258c585219112b607885b88957081406444a788122b1c570899d15ad10ce21983fc8947092ca0c44a18b165b3c9c5971489332abc2bb8002892f587c65e41f9860207e224ac7a70a3a2002249c3db0a8a0eac0da41e78d721d8cbf3400b8016079a15dc00b05750b0600582c08413002c10440c78016031a01bc00b006d123600593be86e7002c1b9433b80160cea0f0c00b03c109c60058270890f002c6e244858016177a038c00b00e1120e00591288903002c3e0447f801655c223ec00b210911de0058d56872f002c1cb447380162f9a13ac00b04e911c6005905888af002c535445580162eea228c00b0ba9112e00594ae8893002c9904447801651c218ac00b062911160059880887f002c515443d8016307221cc00b27fd10d60058bda8867002c9b0443180164cf2217c00b1a290ee600583b88853002c6694421801631ca20fc00b185510760058c028837002c6af441780162a6220ac00b15c910460058ab88813002c58643ff801635ca1fdc00b1a390fe60058b1487eb002c64a43eb801636b21f2c00b19590f8e0058c2687b3002c67043cf80162e321e2c00b18350f060058cf0877b002c6b643bb801630b21dbc00b1a550ece0058d228763002c6d243ad80160eea1d0c00b188d0e560058c10871b002c63f437f80161aa21bec00b1605041e72a997b0a0d00ae08398e5124e0e44236846f061200aa15cd52705724be20c2c19b155e0614264909c830b291c1be818503362abc1bf909d0b465e9c7da437f997a5e9c8ae437d955e40942d1902686db002c47843678016342a1a9c00b1a4d0d267e7816b1df10d0e00583bc867b3e4c6a9815d2c3e32f46e1816f1eae3bca19cce1902d238d2198c45928de250449c87070a6d0c3e9ba94df0b710c2e036820085f3236c46f88af104a513c0ca84c9033616e2178d7a72eb616e2173c75307a251dc3e8894d030a363a170c2c7006250dcb0f83cb0c250b5e0058cfe858f3d5c660428b9eae1c8a142c06d06550986782818b1e2507362bf88048177144c2bb87310eae150cc7c88d50176250a0d3c2e7050d04d60d386c704962a0409a81cd04c20f542cc426184961b1c3d489c10d3212ec1c893a904c2002c15d97a705ba4052130c1cd026a1b1c1258a810b25069e36386990932126c379926528d104d63638699268e13ec38287df09320b84c0140af8e9602ba01cc00b0509007e0058c9f073e33c2005c00b0072007c0db81350ece1cf43d18971026a1d9c3d18a09241e470209ac1a704c200e409a815d003e06dc16b837b0959098609a801f0b2d069e00f8ba2833b0ba413040398072002c53f416584820b1c8f7828b283a0cc41014135803e06742cd8135034e00e40ce801f02ca30f401c801f106a002c28289f9188504d60d3819d2ac60c3c00f8134834f007caf581a70e9e5514bd5855f001a000a0d3c01f2bd6069a175cf2b007d069e0db81a685af007c0d38b31036d069e01c8a7e8233069c08c42a7898231ba106cd4107b506762c88039041a002c00f8a7f187a312461c81b7106a310cc6a89510fca649cb0d8c3482f732745f983c118c5032e1e082fb047a1f9c43682a724aa0cf41a180cb04320b5a0a8c881022e052c0d095ac816315dc0a891a1127263e437e86ff2936159a052c613274639da03dc5bd331500e6052801f007201ea02bc2f3151900e600f80b100ae586c0bd8039199105eeb0d801f007e068401c8cd5198a165c75f81491ca502c639e8057061a007c5578abb01624dcc55388351d7e49146ae96db156a4dec33086690cfe1a94906817b06f62aac26c8a61016a1da4b0f8a8d153e00fc2e2980d16b502c600f961b154e2abc02b8abb155a44048e285c50f9d015e02b830d1ab9015e02b80b10ece05ee4928ebf06fe5b6a058c01f014a01ee18680b080af007c052830d00ae20d405840578f8e007c05380a500ae348455a8d0719f6580c5db83a100f6586c66740578f8e007c05380a50f46015c6848aaf19ce33d439e87672c064c540a68b5d095a2ec48b582e918d20e8408b9005286e3f4202bc01f014a0c3402b80b1836e2ada02bc7c7014e1d9cb0180570342005202bd3152c061d9c3e3801f014e0294058817b00ae15e40a698cb0cbe0efcb2c88df104a064c08b961b174231841d0807a82f7580c98a83fc8163007c0d987c7014e1e8c67e985f0e7a1d9cb01931516ba0ba4cad814f1fc902be8d9985b05f1029600f80a5015e2aba052c76f061a0d7c058819d014a013c0bd80af2c3e2aac2a189fd20250676ab180af156905ee0578a46814b5c3c01f876f061a02940bd894d29522a320bdc0b10e6a21843a387c30726531c54640b186962a34057c76f061a02960db801f815e586c052858f033a007cab1831b02f50296052800b067102963a3801f0f7e1a943e198b926e6029400582f126f605ec2da806125fe04fcc2797ff09725894352855f061600fc147943705d628e405883d907a6559a052c00b26f6007cab180a50b7205ec07ac13f01ea384a1a0ca010f2a) (q (ReplayFast.packedGroup 6 0x3245578a6f0d861e940658ab70a8600e434d85910102613455440b181622abc5238a8d022e1634b0f81d4816310445238a9d0162061453f84872e9e24e495591db0a9a2ab42c8825f063906163a781850ece291c3d28a8d0202045c1bc859103ab05740ea8fe086f302c42cf831d0b2a097e2af8378830b02c45238411153a1e8455b80390e621d5c546825f155a1644560831c8163291c0278a9d14de0f1c0588ab70a860f5c8b140b188222a745238a6f138629fc0588aad078e167c0d9804f0f4a1d9c5c783d7151a164408b831d1fd606148e443799582000a1b5c73104bd0d960138f7286a702047b9434bb0922ac217ccabb06da2a74546991b14c1032e01c80cb05f2287a065c69b04aa2a7417c8a6f047a1dbc36a83c908222a3455d875f25321af4328894f12a62144065925903e62aca17cc3b50d8e00e434d82dd24ca29dc19b91df0bb64654b679918858b045c735409b813600f2152c74b08161874274852c84a307bc389414b956e09a401f8c01029631c41e6825106a60a94b03894b0fc62384c3a8c44854b094469442899fde406c0b9903684a30d4c0a581ef04d209143d482cf04a21d3ca0b83ab119e28740a481051a2614440fc815b0e6e33f403b89ef1c463342128c03f188a238449c92ab036e163c66f809123b9052e600803f04d20944655814b07ea21e464b414b829608f435982a5125e4bd41f58945073e270c2f4932b188a161c6d191b91ab10946600835319561a0c01f82511a1203261eb80c884d31b543f64251a5da12220c6c3d5011505b6182830306f20f9c316408b81921e940b68d4d1b7a022c01c416d819236f4045961f02da31bc260936d205505b60648dbd0e1e163c98087a52c3e1c7436897c7009e14b401f82f905e239dc2da813d01ba62fc9a9824d0cfa173cc038ccb1d26063470240c98b1e03244d1803f05f204849d194df1ced032612880c92602163c2c6816d18dd094606493010b1e157c1288289058a0ef41348ad6858b02b416283b1160a15fc1a542898abe0eec53782698afe05341448e5f20fe04dc13442c58abe02b4162837315c20d2e1448fca858b075c637425181924c042c78b27079e2e145b48b6f148e15fc14491671f960a7c4e38844840f15fc63c41bf878e32a20b6c2c516e9050e5238ad7160a2b840eb8a6e8193032401f40d5949605b40b990548193013c2c6858f061e4c043d280d501ce4a7c72f82f90fb219c41a597f9305e081c00487e9026211cc06483451392050c84c9229037e06bc00582512a4a65fc38a434b809e163c187936701a90be606a858d01160572166caed081215ec56342c9822e0d2c80b42c59ae2307c6b081d71b1509be056851308b20be42b6424787b2031cadb841c840b0dec02c921683df1f54045419186be31bc808899281cf1e3c089408b81ce010c2c7808b0ed61d9c10286d1049600fc2c68191058a0b240f797a727160bc402e804f1afe346466e85eb19f50816123834501ce010c2c7876b253e4e8c01f86130b1a397cba0820501921084546857f18cd091e07380430b1e1d9c1238251a53e4e8c01f86131b5204d2123c0e70086163c3b386d104964a7c01f819105925d6c9c595012262088680b818721350646021858d04961b442c7876b271a0b3411097f9040504d68988fa90322405a073c0430b1e1c7c3e3905f0576029c06ac11301a35384776404380862d2402187670faa091c3b580431a0a31a4045871f312a0e24a3184a317f1010e06a808b0ece010c2a18c70808703540218a8d01a206cc86240d183422cb2021c0d10ece0b2c9a5804f01aa512c63786c312da1c7c3ea942700865b3c07340d181aa2e843b3808b096a2cb46388a8d0b0a0344a7540d58ece094400687d5096a1dac38f838b20be06cc137804f06ca50e4165922f0192080c01080d50aee04d41b580e6826b112c24c8aed026a2c7cb1d438b8faa12d43b5871f07160e44015824530c2587c25e98ee87171d9c128800d0faa1dac0d9826f06ca50e491784aa84df1f54827961f2f4e039a128c7d50ed61d9c38f870f312a0e24b0b838b253e081c12880c906ca0d7ca80950504de06cc07b862d209e016428744bd8b0a126624c844a896b022c3b384b5036610c41a98543218a013c1d944b58ece06cc03c84108947618494d41ad8d262042045c08b19ce06b43b387a509460f542c7858d078233bc5d6803f19ae33943988d4d19da09b455544a38faa06b438f858f09460aec25a8b99163a4fdc5e644b58ece42641af87eb2261128e5a28bf5079a319215dc4a327460e42134c2e1022506b63b38255035a0674361876b18ca33ac5fa8235057600fc1e6826885771dac67581ad17ea08d41e086910f36022c6738c65003a00fc66298f330b909a66778c650fd630e4179891f03ce28fc30182cf2e1a33a2123c00d155d06b638f905f029262541c9825501161d9c67383c119de1cc42c6858f19ca335c25a8cc515560aec2bf872119d9022e3b3871f01162fd4c4a859f0979022e1e084bf175a1a443b38cef0e621dac6758c650e1e0a4c11a819d098a0e4c1238941127e212448089472f8a180c67486952a7a06b40e48c3904d20074662808b1555131625f83c1175a00c41d38aaa897f0f043b38cef0ed633ac63287510e3e1c3c25f8bf5097633b434d84c50faa) (ReplayFast.packedGroup 6 0x22c3b398cb009e02fc04187d90ce236f498f93010f4a510c1c4822716ba497c637929b04110486090808b0ece632c3ec866f2ff62492090c035263e1d9c3ec86cf010602fc0279301088206fc1659158817f4c0498f8347005300a405f40e381c63e5a05fc76714021d0409080830fb21b3c6de931f2602022c3d2833f02720d2c05f8009052e293a05fc7410f1a58ac25c904e8053020c3b387d90d9e36f498f9301017e1094211955900521e54c0895490fd104863b387d90d9e4c040bd808b2602051c98f8d95009e1d9c7bf8083037a022c980931f028e365402787670fb21b3c6b380831b7a2d2405681c322c63ee429981212055070e1e68c8c837b1d9c3ec86cf0cc21e948ac81bd21fa0a5c14f80090e223efa0ded18126021d9c6de98da828f1d9c3ec86cf2602051c0bdd55903a1051e3b3808b028e05ecc6587670e8210643c6417b8ece28020a3c14701061d9c3ec86cf1b7a4c7c980808b009e35a4209915923021e140e1844f23820bf4c6d90fc828f020c3b387d90d9e4c7c980808b0c0605ec20981d122b20be45e0804f0f4a1d9c367860303a219843c4814726720bf487e8e9f037a14942f090df0b9645b217ec297053e00245c58fbe85f3180c3b382fe83a34ce4211417b8c0635a4027860503a23592041c2f9009e1d9c045817b1b7a1f64330866f07c64c0461186cf182a0bf4afc88fd11da104c48192fb17063034355868324ae246436c84c90626308498f808286271cdcc0f975c85fb180c30281d1184105ee17c804f0ece1f643558dbd26020bf45f7817b06ae0dac7bf831286d7134c20f8be307323dfc69e435782f61d9c6de82f9009e4c043a7878d0c062ff4189c4d3196634e4afc417b8ece36f417e8bef05f2013c3ec86cf0d564c043d28c1906262f843a785b70f2205ec09c834ba7364562189c04f06261d842de83c50d061d9c3d2974f1dbe250448085e70e822d7429742fd8ece022c17e98ca8627180c30281d1182d0bfe3a0878c85fb0be43b387d90d9e36f498082ff087a0f142698a6f05fa160c11d839485ff0be43b387d90d9e36f404582ff062608ec57b431385f21d9c02787d90d9e19bc98f93010116462c7b897232c4e43b217fc58504a10bf68bf972323150be63b38dbd263e2ffa06fc0df0e21047e07e811f1ee2413a16fc613245e044a165cced0826337214acdd508f611d478041c19d025e9c0e0422984520a52156c2df117a0fbc2a885b88547145450e823b036d0a7630f882d2a725e32124c249049a125213cc7690475097e7c58f6928c108de11b83b8847b237c4a287ac846f28741a142178afe29820eac32b29be2cda0e9c343006101462a98050830b16cc02c40e39f8e169c7e140cb808e2aaa064c6830d020df2058c7330c0e2602023c0b1153a104455d80c914de011c7c68a60808f03245378a9d082202c455d875d13ee252c8da888d14fe1f8c4a688d70792032c55680e328362ac49048603030a2abc0e9885325d62ad40238ab683a748243018411153a1bfc3988357156e1ebc023820b25e22ad452b8da0830b02c455d875d019229bc54e89f712961f8c20880e328362ac40658aad236a223453f81850e622adc39f80470625061620880b115761d740648a6f153a27dc4a587e301c646d44468a7f28362ac49c091b9154d038e0658aad019229bc54e841101622aec3ae89f7129646d44468a7f0d7a0f240c280e30b7616f437d87090ca62ac455992d5072648240f192f10292180c4688ab7068a1dda0c2c0cb155a03245378a9d082202c455d8aaf0b02145455391c702925d2c54640e381962ab40588abb0eba03245378a9d13ee253c35e823d0822038c5538a3d0b162aa2071c0cb155a03245378a9d01622aec3ae846301c60dc40a4971481c71a9c0648a6f153a02c455d875d13ee253c42883c9047a0e4c2c58aa92392291c15182cf01c5032e0648a6f153a10440588abb0eba27dc4a591b5111a29fc3f19285129e20bc4a682550d7a08f44b089630f42144c9a68aa723722ac42dd86890e6e18544798e1f23e62abc22e845b15520bfc17e87db2b6a20c41f985cd0ba6085c0e940c981622aec2088a9d01922ab428980cb156a635411b894d12962a9c3f1974f14fe06148dc8ab10b761cdc13c8a8c830b02c406580c9155a2aec55a98d512961f8c8da894f0d5e104454e836d077229841568eab0ac2371a065c0b105f20b740658aaf016203245568abb082207540c282ac83ab10440588abb01922ab416e80cb155e144c3ae8a9d0726121cc6f8ab10e6e502c0c2c0410c95032e05880c9155a2aec2088a9d04e21bdc156873703a9032605880c9155e061417c825f01962ada0c2c0b1157610440648aaf0f4e2ad40c2803931aa1b4c23489d11f76252c5538ab10fc61fe2064c0c90b16061655a80b10abe2aec2088a9d15520c749b8894b0fc65d3c53f800326e2253c48099391566302c938834a8193032c32580b1830a02c42c68aae8163061406480b1156a032c55b803904bf10445798241154e2de44ce8aa8830b061455641d595620e4cc6f8486830b02c455a8411148e2a743d080cb151a2adc3b2836a819329bc0c281d501922aba0eacaad148e2a741e384110c9a2a320c2c0b1156a291c3d280c903660614065803905961a6c14e83d701cd061652380b1156a))) (q (ReplayFast.packedGroup 6 0x30e46bb8c36824353841af858d065615fc246814f202d04562c682e1069d03e62c7800f009e0c3ca64982f0b1a048c170928681b70534137407380e616e206bc36f084102ce2c798ca816307bc4b940218f0e008204dc09b089102be1d581f8814f1adc117409d87aa085204dc725037502361e9860e808726d41d040218f021c6a00ac0433155003e55a8015011a00fc00783b30afe053465491e90e5100560108d25002a341c01f800f156a05341d98015013202340d0823d103e05da04cc5772099005601f8c6f03de1ea4007855f0766163c0c680990afe0b341b9801515ae050c53786a7022e1b2401380ad06a5026601f800f0abe0234018808b286e31bc0c6858f0132050c0a6907e813307bc01f86c9004e0752046c00f076602342bf8ab4811b2ad41d983a7074a00fc007814d004202346928c43176e07bc4678a1d1a221444920408d8cd60eca010cab5007e31bc3af83d1001e0ecc2bf946a802f0e9c537400f8042005c5a48021002e35d467d809923921454007929f011a064404d81ef143902366378cfb0132472494f8021002e35d408b8149011a003c69083b31b2e4104557898f1679026e00b808d00420ecc0078d210e6231bc04e8cba802f02341d9800f1a421cc4637803f002e026c65b809d85f60f0c9f180ca8137005c6378cfb0132472401f929f0766045c82085850195005e04c801719f600840078d210136000c57f8ae1048a1a9c04e859b161e50c40588d18813b026467d8515239200fc04d8ae1253e003c0f78a1d0321026e01f8cfb0132008405381ef0545026604c809b013a00fc053c00f0766023469087310b0a1ed44a187e51272467c63794a92812360a04ec09b013202341d9800f1a421cc46378b0f158e160412d94f08137003c1d9809919f602346908591007e026c00784a71a41026e39885850e1a1614a048d2d261502660108d06811b023462c83b2811b0ecc34480171a21008667d803f156a00842c685150766003c690873118de34941e894a9129a252c90c87e31316376c5db8ced199e2d8c5318c43143a426454483de80431634046400f99f6008404d809d0056019c1bb89250ed25c54236866f0cce02642c683df2392154c856858b0686029c00794ff270e02bc6d5976d05b60592057c31b0b7246540d840a787d2594cc0a8dbe813b33ec04d858b0132485c150831b19f602640109217002e067c11d409b8e8233ec28a803f00421e9c637809b0ece08ec0b18925020206cc04e8b6d0b2214146768ab522f2045c144409d860e227a04dccfb0a2a026c0a48890813700fc04d8c6e813333ec28a803f004231bc50e81ef01322e8c0a4809b9a4a33b455a8e731a0d026667d87410a2a008450e87690b163c5c637803f2c3e33b408b903505963462010cca919da02343e380a70766023467d8c6f0b1a0a9c0108d06811b33ec0978ced18de0f6c046866d19f6045c162902b01ce162c30b408d8cda33ec1ed812f1a0e31bc6768063822e0b1481590af253e166c0c190748043032c0a889ac802f46cc9bf822b002e008413182e301b60a92010c01726fe46cc11580210c8a1b2c22f805500c60ecc0f687a9011a0eb4018406380aa005c9bf91b30456008432286cb27222c2c04e4021802e4e4402a840b26fe46cc34f8063089a18d43119899041e043c90b80f90131005e9bf80170042113c1524099850609cc1c7809c804346cc00b81db26fe08ac205874b004213a42968141013602ca010d37f236608ac06b8645002e076c9f380550e96008408a80990bde179404ec1b7019500869bf91b3045619149f3876b0b25005e06b93e700aa46cc9bf822b002e008432285930ed61b240574021a3664dfc115805523c9005e8d9937f0456015406b91e523664dfc115840b0c8a008400b8141118d00868d9937f04560794010840b015e09f46f884fd0139035e9bf937d2ab2082c02a874b01ae1cfc04c81150ece164a08ad32d12e102668d981db0816026484782b281af01541d980d7086a364a06bd37f04164df430183b301ae2f4c5ec8bcf17a2085c43b40d780aa4dfc105937d0c060ecc06b8c4d189e314c62588770afe29fa06bc3b30d22035c8d9937f045601540f28025255e082c0e4874b0e7204540908345222e0c62090c5930f5207bc0258048822b0ecc39c937d00aa4dfc301811511fa252c907823f0242360c96e8d7a82430ecc0908d6f064a35aa090d5f926e2369a08ac7392bc5035e9be805526fe180c1d9808d01ae329c6198cb7174e32d4afc873902c1035e105937d00aa4dfc30191b303920ecc3cd80d70d2208e40908c4d189e314c62585bd0d6e57e422c811482431a448d981c90e720bd489640d787662e745ec8bcf17a21ce417a8317265257e2046d0a707320e745ce4055a36607749bf822b0e96042c0868055011a035a08fc1ef2515044e20a8117082d042646e961101ee16e437486e312d502fe4058f10806b0c041974029a02e426cc31817f0212418200dc0290ece1f64367931f19ae006c0278cec803700a498f8ced00521d9c6de8bf500521d9c3ec86cf1b7a4c7c0458ce709a6006c01a8083815a264201ac08b0fb21b3c7b88dbd00364dd49b580a5023e044a014c02926021d9c02780bf010636f498f87a5024200c409c80710e9e00d45ae8a53253631ba09cc1210062) (q (ReplayFast.packedGroup 6 0xfc0d98ff301fe0092034c1b3010607bc2c8850500d20ccc22280ff22f20baa034c01507aa020c007850515ee06ccb0f91d5007d013604580118b1e004200bc01701260134008c58d002a0f5453780690021013600b809306f60f540418015001e141457b809d009a024204ec1b314de427c218803f21422fe2026c01701260f540418015001e2bdc28281b314de0dec0f7804d02aa055c2ee80a3015e078423e9318812700541ea8a6f06f6163c0d98092812329bc048804c812716441454017802e022c00a8093001a0942049c083007e005c00a800f0e82022c0f787a916da041411394d7013a29bc048cbf917ee38345f84083823e005453781ef01060a8c2c68083802a107404180110d9e2c2c00a803f17ee00545378b9329d624e4955899717e9004600a8a6f03de1ea400780910d060044049803f029a029446d88d911be471445788c1104a250c9e58bf917e62f7c04586b108b21d3c50e83bf17ca14440278bf502020c3c08b82f7032612a4053819b081e2ff4bda97bd0401029600a8a6f12ce265c6094093802a2fda008c01517ee003c00a8bf308b2134c008803e8123005420e40838106047c00a81ef14de16341514083802a009c0c6825100d32fdc2bf841c802f005c84c801503de1f64368803114de10741d28bde802f047c00a8b93083a005c018402784ea09c455740258206111200ac015004a163c149800f009e0c3c0f787a9004e318c2c6858f19ae1d9401f8117001e0f643418aa9009e006c1df8cd90a2615fc4cb814d02a6236446f8c370a7620943a781ff03262d743c68791033605bc118835b0b7208041168232804f005400d803f004a163c149800f009e0c3c1df81ef015a16343eb8083004e02445b08068812300fc1e08aab19ca15fc0a68091067a1a7446f4083815a003c027801b077e0a4c19f808318ca0f046758aab19ca07cc2bf8f9a8107003c027806903ae2acc06d8cf880d3003c0278a8d01b6319a012c069002a0a4c0f787a9001e00fc012808305d2262400482d10cbe2e8408b874116ba3f840a680b48107009400a801b0fae1654585844b001e013c01f806903de2804a0b8e552bd247c459b4025802a006c01280690fae003c359829303de16440278093010602cc53180a507b2330c2c080090e062322059c29307f9020e01f8293001e020c6cd84d3015a264411d81071401020e01f8293001e298c28288590166020c63140b3801e2164282803f0526029466b81171cde4bcc4c840a5801e2164282803f0526020a012c069002a006c3eb8293001e2d24012916b014a16445318cdb10b2141404140a598d2505c61e82f306ce1a0c5a48cf501660c1c18485e5014a3322059c367282e30f439c8245071e2abc1c981ff19cd00960348293004a30f4a0b83fc812707bc28a8a1c804b0a4c1fe80150036009403487d7012502961b3801b077e013c67385c1269a0d1443488d881270d9c39c830d001e1a0c5a481b3155e049467381e103fe33d42c88a630a0a216415a9008804b003c00a83670d062d2403481ef061200941229417071e30f455783930e72339c0ff892519e9009600a801b0fae07bc0078bb1004a30f43a78162804b08d40128c6906ce006c1df829305e60e8c02780931a0a0294301862104ca340a052c795329a606a049c84f117e079a034c01503de01a43a7800f143a013c3c6860300920d642b7801b06ea14443d4810502921f5c149803f12d6535cbde81970cfe02941b38c69155e339c67a8275132e045c3b2809311b25ed446094ec814b06cc01f800f04e202942b388db11c61acc36d86d91a9e132414c80e2814b2ab40a782a91fe9024e6348ce719ea3414c16965880d3005490881ef005306ac5004015816600a4049801500d2003c0278293007e165405d85710366413c2828f710d4e589c59a80a48177003c0db804f0f5202ec0d9800f014a4a1c33187d701824dd404082810a3d02ee1af812329c23dc424e40b3802a01a40dc402981260054034800f009e0a4c0f785910d9e2c2c05981b7077e0d7c05d8009299248d4aa481232aca03e45a4923b005103e61af849c81770d7c0278293029600fc05d83670906256c1e040bb88961cc4c7c80bb127e339c6348c3d24322d8a05dc73131f224fc49c92ab017603e44ed40bb98ca02ec63340f991ae1cc43ac84bb1b0e317a049c015052604842194015801e024c0f78a1d00d2013c149837504d2067400a803f00120b448b588731741024e18081ef0e9e01a400782930f520eac467941703b24a7c082990d009a02bc2ca86cf1616112c04995052a025f248f893bb308e3eb2049c00f03de0c041d581d9321a233c235919904ee0d72034c00f009e0a4c0f787a906d2163c187803f022a0c343a78a1d0602040407c80b5007609541d5941703b200c4082990d015e056c47d8069075222143fe809313e63ca477a982f120d03e63d481ef022a1d3c080803f0b1e003c0278293061e03e4004814b048e1cc409c826d015a3dcc2c6814e8273003c180829319ae366c63183ab03b2045cc868ff0822b00fc2c7800f009e0a4c187835f022a120c7d480ad07b104561af803f0b1e003c0278293061e0454097d3c503323ea2090c9b903a50456149800f009e163c01f811501f200240a587310d060c3c045812106f600c41d2858d1876) (ReplayFast.packedGroup 6 0x1ee2048c09100a60eac018824524520244ba081b3302a0efc18088cf0b6a03240088093291e47d471194b502ea028c069c58b0581032605d82a881230eac02c8011048a48a418094170f520f7c04882d9056e354413d80f70109024612283ab2452016400883df077e0c0446794170f5202444f682bd01a6069c06481df098607e4bd9876d00950246a0b929f007e0eac02c80310022233c122922901b202443b68f9509260b1c56840d9a82e4a7c1d5805900120914914801107be00fc18088cf0d9a481410f80d903f23e5436b822505d903661d5805906c6002401f80310022091491483bf0602233ca0b830d0f520da412a81a30b7207ac1468e230e4627cc06497250752162c28684ed09663e54442927d024e103410d81a510f9034e4f697a70e4616e48278aae8193388c39180a3807603241728ac3118a2b2a04acf33012a27ca04bcd37006714542a885530aaa00cc17a80a3012e04740ff80470332036433881110456190cab595ab03b6242204bc03305ea15c403b852727a500ce2d985550aa6154401f858d0b16167c3d3855f04aa05e42b8922f02de4b5c04b872301a612849d1938d25ca0ae414981151f7600241438abf03921244172803b006628a456140d385da27cc6fb84790b12034a0bcc5b3007e0bac2d985530aa21554b8a866f023a274c237858d0b16095425092db00ba203c0bc820f02a65c842e381e3039a378a0bcc5b3007e512c28f416f814616cc2aa85530aa200fc2c6858b0f4e15c49178097013e12849d1938d25ca0454a4794b51c0a2afc0c3817105c6332a08ac05d022a18ac107409f813e00fa04bc11d017605bc0ff80470ce24e8c04b40a38b6600fc2c6858b2a4e0bd404fd22f0ced01de2c59527007e16cc16f82f5245e0bb403b85710aa61634051809f01ca002436b8f95041e06fc35087a71a6617b40bc83da85eb162ca9385b3007e0baea25928685d322cc0a342e386f6032a170c77f16e101c61918071006108fe3b3804f140100968649041030e459a00bc015068a08fa00ac1cd05b600542c693ae802b073416d8017006200549de8025064507369e281b7090626bc76a93c5039a4ebc28a80430b163e7c3f59371129625443f188231bb64ef48e381e902921394995941b074a05cc8dd8c2e85bb321c3ee42db836e4f12007d91f001d004636a801080ab1b5402a41098212003a168c355001d0ab6156800e853b0a7400742cd895a003a165c337001d0b1626d800e840b081400742b5931a003a0c2c185001d0ace36a843280cb1b5403240f58daa03d20e5c1cb001d0aa6a24800e80171b5400540418082003a050c0a1001d0146028800e854f1894007429b8536003a152c8c3001d0006000800e80e701cc007405980b2003a07dc0fb001d03c6078800e81c3038400740a98152003a08ec11d001d067e36a819e8547623c00740b58daa02d214fc6d530110a66c62800e816302c400740b7816e003a14bc97f001d0a2e36a8832803b007400742898bf2003a141c6d514350a06416800e828b0514007427d9246003a08dc11b001d09de36a92fe84e71204007426f9a9a003a136d2b5001d09a66ff800e84cb49940074263893e003a12dc43b001d091e404800e847b2e54007423b9946003a11cc6d50fa508d6645800e8467418c00740138026003a118c84d001d01e603c800e845f3b2c007422db202003a094c129001d089e8b9800e842f146c0074215a072003a107c6d52151082e5bc800e841322f400741ff916e003a0fcc6d5295907ce36a8bfa83db1b54bff41e79646003a0f2c539001d0766509800e83af176c00741d38c52003a0e8cdb9001d070e2f1800e837f1b546c841bd8daa3ab20ddcb29001d06e6221800e8363223c007419d8e0a003a0ccd2b3001d065e203800e8327196c007419195f6003a0c1cdd9001d05eec4f800e82df29dc007416594ca003a0b0ca49001d054e36a953682a327d4007414dac1a003a0a5c6d52991051e36a955a828736140074139a47e003a092c9a3001d048e912800e822b1b5432241078c3e003a081c6e5001d03e636f800e81c71b1c00740db8d86003a06cc6c1001d02ee34d800e81671a6400740af8d2a003a056c639001d029e36a863e814b0b74007409d89f6003a049c6d50c8d024636a863c810713c400740698a06003a026c6d506fd011e37a800e80871cc49b440259daa120c04186c3011606342c78699205e1d247cf80ad1f9615fc9e2401789061fac00b8c45185e3b54012923b0aee150c6f093c4804b0e4c24187eb004a005c622873100864ef4023808301521d2434c86c303de30bc76a811701165edc2c7902f0c063e7c70d80ad06ca3102023c4830fd6005c6178ed5022e0094622873100861d5c4d989b10f52144c2af89af30da52a43d9894d1182514429e8773081e167476a83d1277a120c25280d91712003a021d3770905005e24183a52789005624180170022163c7cf87eb002a4ddc1888042804b120c242839918b5005e3f5804706460e5c018401589061a3c2bd87bb12724aac42287ea8023005c00a811f010600940088091001d009608f801701060054007808b17f22fc45fb803f1c1a29ba00bc11f0b1a01a400b94c903de15bc50e9216802f013400b8083002a003c034802507aa0242012c083009a005c034844b03de)))) (q (q (ReplayFast.packedGroup 6 0x16c4019802b011700c402c8454805716cc01f87a700560deca25971501be02aa015c5b10b6600fc2c5802b05be4e340528046800f14540378075007e162c003819b0b6a01cc64380430f9a2544411976d00ba03a40798215008e1d3c2b993f1029219942308195015a0dec04588d3083502b61808d50800f16e403484a12c3e00fc6fb92870c26010400380b681570d4416f408b807e162c3d393f12c3e0434332834b06f65c54333866f01be4a1cc03812280df162c009806f0b6616c42a985550116011c15680aa811701d40378553190e15442d880330aaa16cc29f803f0b16180c04580a505be0efc3e6894d11ae1dd401b8ab6814b15442d880330aaa154c2d985150f4e037c25093c9015a5c5402e80e3046603cc05b8a1d0bea2a12045c6031b6a1e7401f8ee11b6e022c6778cd119be2ee4a9393c926e2114c35d8f5d0012252c12c836080df00fc2c5806f01f6010403981030b6a587c0708df680df01d46438043018e1aecc61894b0fc602940218db50a2a62ec55b8a6101e65c043a7839327e20164050805300de011a063c0430a2a162c6618bab155262ec71340a5814a0e9c5dc8ddd175102966da8bc9010f5c0401b4075810e00fc2c58075014a16e401580692716039a052c0c72e3a162c04385b500e6029400980f30e9e4fc409e8665300e08bc0238abb01a2010c2308bbd32ae338c0be8f5081a35d5401c96870531031e052807501a200fa052c0dd094101d603a8013135d01d6043803f0b161e9c07d804100e616d408180752c3e37da043c5530b6216cc01f858b0f4e004c05280e304ca021c16f9527005615bc9c5938d00be0174117804704da08cc2fa80c72662023c39140c781960fe4199812080571e9c01580170195021e2d880a504ca16cc3d3808701be5c5405bc0f30072111c02c40878b62029413285b3007e004c0798087007102962d885b3007e162c00980ab042a02b405282de815b162c9d19714814b16c400985b3007e029407940ab807e4a8407982df014b0f74043d44b00b2021c943408b9bee4c346a94087888e0dec13283dc80a3098477a400f8176090416580a504ca09bc03a800f07b6075c0214023816e02b41044017ac3e07144e94013ac3e005c009808700a2008c1474017802601440438023008600fc0458081286e4a7c02c8455002d004e02880870086063404085b5302a5d044dd824700265ef493e891c8027036c043818d00a2010c4dd819d29c2163c04080130582075401f401380a2021c02180db031a26ec0ce94e3302a5d042da8013045e091ca7081ef0b1e00fc04080ab046e0fb412e82850186031c14a8428818715fc2c38cc681831144103838c8157010c1c7803106021152043c08b0102036c3d287d5010e16d41eb82650071021e0ae80cb010e16c4038874f0202032c01f811d117627b41eb814104be064c1b640878b7201a404e81bb13a5008e2c7818d01b603049508e670186017c02e805b0046021c14b4017802e0d7c7d240878ed6057a040c0810faa02040f780cb01161d9c16240818a2a036c3d2858d01de065c05780870b2206cc01f807901962874055804306be0b6c22a8081046e518c7d240878f4a1454077874b0e5a02bc0cb80db020e01c42158303060a0a6c04384d5022a2004129840305560fc42c8825a822b03bc05785150f4a036c0cb810700e210ac14d824d07ad041e28a874b0e5a02bc50e804302c60c1c1c1811b08de19f2077c0ef00e206ac26e80f3825e01c206fc66701be0452077c51508565c5407980ef0a2a04f4b93976a81df041c3d285150e9e1cb4182842b143a04342c687a50196217c63e827f00f22f040dc8235047603ba083c7a50a2a1d3c18f872c81e7145421597150a2a1e943a7872d01e6287475e87a50a2a1d3c39680f3143a16340838023081a032c953933900f1041e28a87a50e9e1cb41828a1d02b103ce0b68999054d021e28a876b01b61e9414080af020e0a74116874b04d21cb42018071241203cc400842b04922b5415f8086825f010c1a6411d877209941eb4115a6b20852088c245012302ec11840438122010c0888114808b123c022411581220d7c00a8043007e1ea40db9625022a618c90b80f700b6044a08ac03f1a9627b478341138942535a022d2cb2f9e1672021c045022a02441af80150f5244ec08e8a6f00862a1c0694043808a024400a835f007e04d40218157253e044c7d4812f30c5044eb94803305e1010e0228091002a0d7c08a8135023a29bc01f806720c20e4c021909b030205fc7d48617202d010e00a835f007e29fc2da94e104ca405c089804305ba2c4c54d82c915cd04d608a859c825f0a84830818b2c4a405a08fcfa9226204d40c7818920c204dc84d411581221ea400880db031a163c05d8081007e29bc1af812e808b02441228115008a00444f8820b002a0d7c08f40458f52045408e8a6f150e024453f8245002a0d7c08f84690416430c02289ae823f112c89d411d81220a4c00a8a4507be260a08ac09106be00545578a7f0f5200fc0d9909b0862010c5468115156e047455d801101b6047c12880bb01024f8208ec03f1f9a17142d185a729e2193c17341159552068466d4007817609141bd8007217e0a22088c13d003101162088ab7008a2ac206cc1e1155d028e2088ab7155a2aac13880430562) (q (ReplayFast.packedGroup 6 0x156065801b0f8e00ec5628ac32e2a04a405784c70461000e01382550abe032c01d8003000d009e0138a61019600ec02181450065009e065801b0f8e00ec0888a60803b006c3af8a8c8037032c00e8a7f003600ec55d8081155a004c0138aab00aa2a9c059805706862984054893714de060c1988aa880af004c6e982b480ab00ec55d8081155a004c557801d14fe1ce400d8ab300ae01ea00ecabb00362acc01d8081155a004c557801d154e2aac0588a61035a094200dc03b1576004c0408055003a2a9c3a7802703de2abc3d29101238a250ca2a8ab7003606c45ae803f036602c402c85950986111c1004055957600ec0098aaf010229fc39c8055008611540514055955600ec0408aad00262abc0cb81d3151a2ac455382f305a900ee20880cb00222aec555803b0d0663544a587e300c20194031839321ea4cac3dd8a7f1562015404a4065807e03fc54685c530d5018e0659427275202d2030caab007e63544a587e300760efc030809500ca0e4c0314065a1ea4cac0328a7e80c700fc01d8aab077e018401887b1151a0254c6a894d2432253c417868300c629fc079812105e6154c39f94b315620d141a04063955600fc546803b077e018404a875d31aa1abc065801106020154a108ab1029200144f49763156e066c6df4061b1aa252c3f1894d118248644a788e30eba1abc2cf8683142e1ed49b286fd0dfe2a3408b8c09296614f421684e1258100ee555803f0076587c5468117208100ee557803b01960044013858101322a9c23180030b361a9c106403b8196004455d8aaf007e032c0088a8d07a2018a015c03f000a16e4065804300560184004803b0b16055c96d82df016e03cc03a831c807700142dc80cb008600ac004803f007602dc16f97990aaa0ab201dc0f3000a16e40658043245e00ac00482af2f3601841e582ed13e611e403a8aa680570b3c01d80cb000a16e410a803f00861ea405b82df13da098c01583ca807700142dc8061007603cc04a80758a7e2adc55d93b100cb01545584061809e004a01dc005059e00ec30185b90a7e2adc2088abb0ea61dd439889288077523c023400580760b3c00597a70b6216d446e80cb00ea001400982cd008203ec2b88155020603e4056819112d6093c537822715f10016005803f2f4e16d4030961f1bee034c002406189ce587c002c00b019600442da800500ea16c43ca8603007e5e9c2648e471552104455d92a524d625a2002c07500c213f427b80052421018600597a7007601841678065027e020a032d0bf044601944d381310b1650da041c50d0639018600580750b62018406580110992020c3ca860308222aec437896881070d3404a835b06b2100203ac00b0196020c03a8043012a025c2af8002812f002c06580750106004404a84e70b390256069831c8107002c0658043007e5e9c2da80b701cd01d600580cb00860186c07803f00760b3c00597a70b6a125c17180ea807700fc01d97a70b6a4a7c6fb403b801203b403080410016032c46e85b100ea091401d84b709da12bc1748fa101e900ee00580cb048a095407680410ede0da446e803f2f4e16c42da859f0076025c1718031028e0b6415b81eb0106628c04a87fb0ffe475c44383a9061a029c09382772666122c76690b4814f4ecc067408381fa4c34108827680eb01040de84670f29018646e80f72c3e0214030952f00ea054400440758016032c021803f2f4e16d4309800905c60e140f681f101e5018600580cb008613242c6849100c2115c52c8aba80c30274003400b812e01d42d885b500c2002c7098795242e0d6420090bf0e45002e2d888dd00c2025c07b8085014e02b422680bd070a0044005821d07be00840ad859d017213cc286846512aa067c2eb80348043087407b808511ba162c2b792a90042287401a87690846358c0ee85d90521002e2da809700c216c446e80f7010a029c05692170016020c856805b0b164e5c0fe40bd9242025a056c23b01f5029e1c3827e80c316d40188cc100c242fa052c0e7007d025e01f97a70b6a039a03ad43706f6243a037c06f00ea237401f961f0e4650147ab8385036a025c79f407591ba27b4391406f91ba03dc030806f00fa27b4a6b88b516fe162c10780bc80c313f4030406f801201bcb0f803f1e7a3e52037c0f711ba01bc0ae97bd1eae0e14008889b0936167434f8de9047214aa037c01500c31c8c024d40500865d4a00ac1e9041d002e7ab807100de00442ce800b09ce0e1493e97bd0f52555424d80f70a561014a6b893d2de203ca005c07508aa0124038806f002216741bd97bd007e5fb478a9625242203dcb089217010a535c0308fa51f5e002c133839b002a01349408202809301d4037807106f60a7c024407580e20decbde8f57014a01d401840a580e20dec7bb8061242d025e4e785b880eb1154038804300de01d4350808381ea485a03ac07100de00442ce87a901ee485c0ad80b9029501be009859d0542020cb0885b880935e6c024806f014e0422024c1b7242258443a080490b2d01be90b88ba806700cc2d9800700e25d543a793f10072605409e91f50216103405d81ff04864742019c5150056001c01f87a70196005c01990bf012e62ea019c03f00261c8cb0f861304e60f72015c0070f4e037c6fa9714800f01bc03a803f005611fc003402b8b66) (ReplayFast.packedGroup 6 0x4884152400780220014b0f803f001216d410a9715000e3c140b58fe08013587c01f800500110046002961f007e014c1858009801200cc003400d81860b5c2be842880130d240b481711ded001e0608117198a15f42c383fe800b001400680070b72005c94f88dd007e005400494051eae27b4072807705be02ac0374009800a003400385b9002e58442938dbf00224a7c01f8cc10e463d2c24d8009263a00e41bd8025006e035c4d78b3d08510056002800d000e16e400b85512c2214840a085271b7e03dc008929f11ba00fc024803d0e463d2c24d8327011e1db400a811301550056660929f029200fc42f8c9b0a9611dc05289f31bee21ec1f08171190207ec7884009813e0eac6fa4007800a005c008813d000a06bc06291f5300e002400b82a11b560d8c2d9929f001a167c003942b07be0a4c00a90412316464441c8f5d025a10dc01680190c1244ea00cc0c506525404871876f2311005600b8005000e50ac018813d035e03148fa980700120a846d583630b664a7c006859f02ea3d647aa8f05086e04b400a8f3906525404793876f231d0056006800523ea005c003942b006205d47aa85b31eb210dc94f8f05027a601ca268b5700120a843a7830d033605242cf834504320cbc19d92c10afe1dbc00d814e800f47d409e81af300e005c15080f71b564a7c01f800d1cbe0064a80811f000e00c452d8175289a00547828f47066a035a003c005027a601c0048dab007e06bc00c9501023e086400b929f1cbe03148fa82a106c616cc006832d003e458c8af8f471f72436c21b8133005a01ac23c8006803f0e4c6d5803f027a006400b929f1cbe47d4c03819b02920034401811907022f2c92e833b135e0b0caaa8683010d00660028017253e00fc6d58e5f302a5d0415085b30336052400c8803003e0c9c67987950ed2358c19d95250b0e331466a975901ad007e00b82a1060200148fa9815027a601c07b800d0062296c010944c8033001400b929f007e36ac72f91f5302a0a843a785b3001a167c8b1915f20563d1c7dc817508f204ec0189159064e4c240fb4017800a00fc00680171b5600fc00b94e1050a16cc1b18a75003e3f8483d8f83025a10dc066813d23ea601c00c8f13001200b40ba806b08f200c419690570426001a00fc03f02d647d402840118b1a00440ae400d800a16d401f80050016005a002c1b30009001e732826a800b001400f8722800b0014006802f11ba27b401f80050062001c16380432fda587c024979b301e118c6fb805f00ba4ab40b98093157d00be00f80d50061007e0068005807e00140d98016800b007c025837b0f52587c026800521320a8404d803f00b603d430996cf21864e2a002c01f009600441bd804f000a16141db803f08fe10e2002c04f003e5ba401d804b00220d34196830d0f2a587c1bd876f1692279401781b30c260884002859b03e65b64bd384c312b20704cae904313ce05c46d79238809f007cb74803b00965dc411b87692c3e0dec1c9804f169206cc012404f8022013c2f483b707820524141894b103210c40bb404f8292250c40e8177034200fa026c01f2dd200ec02580110f2a180cb0f837b009a0eac14586af0566007c1c982570b0a1e5c2f8865e809b0a8404d803f00b61d0a025c01f00e20c843a7804b0f4a1d9c396856f02b900ee00f9611065a155cb93922f0a4e013c01f942b11ba00ec309909905c20e044f6807f0b36210424d804d1671007e0d98055003e00443a080570f06068a02bc1a90345007e018805500e20c7c3a081b3003e059c0b9804b0f4a1d9c4928723039e41fa025c1b30075007e1b6805500e20c7c3a082290366421c02587670ed21e0c3c0843f2c3e007c862920921963fd42988057073e329202bc3e508420bec1fd8f1f0b9210ba025ce45009614ac9f882752191015611f961f006206cc3b7803f007601547fa909b00ae01847888117066a42bc1ef82bd1bee16141e040618962108202bc47101b2095484c846b061a0f7c634829321363fd409580bf1e22002415e916f05a5015601f8431034205cc23880d91a1a31a4467928910ad00ee01f880307b644fc017402b84c600ca013c06d1e35005e1d78016803b0bbc05d822f23a2032200dc15327e1001ea028722800b2e841e88bd68007104400d87c70006165c01d80cb000a010c05d800702720b440a140058036000c06587a90f8e00ec002824b004e196442d801d24ce2a9c0b0859c804f000c556803b00820514530801b15561d742898aa7269a23648e288c112862544a37941b14fe2ac43a781e703ca17144234005807629bc0028145003a2aac01f801b011a252c942934d154d00760018aac800f006c00187c70b39001600d803f07a62984348800301961f1c55b90910582167401d81d08007009c065800307260074557806702ae00142c5803b13720614039800705465c6c01540278196000c1c9801d155e019c0aa80050b1600ec02180730ab60614087401d8036167c06587c70076044406580030b3e06cc1c9803b00b226e2001c00300361f1c2cd801b00062abc0138691019600ec02a801d10b625344a588c10fc61edccc7872f0dfa1cc402b81e503a22b2202bc0cb19de09e4662405580360154453885a80ab11a40018aaf004e095401d894f129624043f1998f2656015405989370305))) (q (ReplayFast.packedGroup 4 0x240058078801300140044011802a0f6c00a800701ee217c13f94052c3e002c00280910021005600388dd000a005c00a8005000e005c1bd808a802f002c00b8007000a58442cd8597034605941a14017800e001402c8381060200fc00b857102ae039c0038005001608c4330859b00f22374bd384c3021a5ba4196801905c207d40238089038d006600580050f2a413c0118256802f165c005c00701ee005c005885f0149004601f880307722172005c017000e03dc00c807d02b6162c00582f11b7e0044b084019807e039c00bc3db000e00141028141001616e200ac00f07bd0046003800b00fa0c04002815b010a162c199938d05761db402385f5047900260098078800f00248fa80068013001c0028009002600fcb0f830b0082004400a96d9084e005c3d481c307be092c00c8fc50019006600980b30089005eb0f803f000e002418580152db2109c002801307b500560028041007e004c02183db1006109c19c89ec802300fc0028013013a01a407897af07ee463402180bb042e0f82004cba3000e1e9401f961f0389001e002800702f60024002801305461672004c0050b3602042ca4007800a001c004831501022e8a004c0072c3e00fc0d9830a800f587c0088007000a004c01f830b004e01b42da8047045e0854b8a859d04fa) (q (ReplayFast.packedGroup 3 0x1c3a08105241e00a2006c0010022002c0f78001000e001402c837b0249000600587a9000e0014006837b070a0e1c0d9800100260f7c029800f069a1d3c05080351b56072c15289d70a560762007c00b001a00140d9801307be1ea40074001ae4e00140d99741000250fa006c00701ee04f4002808528f206ccbb68013029a0034019859c801b00fc0d98007026e162c0068e5e8017006c00b801b00320054003800500160574b44858b0b6601ca00dc007000a02040ae4019821a01c200bc1b3002100560038015000a03dc00b808523ea00ac0ae4017802a04f40388005254e511475a9235003a00e200ac0050013) (ReplayFast.packedGroup 0 0xc003800500020022003c00b0002003400881ef0f52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38051 : (runProg 6 (evenMask 217) (s38051,get4 s38051 0) p38051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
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
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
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
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h74 h78 h79 h91 h96 h106 h107 h110 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s38051 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,(R (R Z7226 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z966,(R (R Z4467 u32 32) u96 96),Z966,Z966⟩,⟨Z1744,(R (R Z5244 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2665,Z6214,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z214 65),Z3595,(R (R Z7397 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1118,(R Z4787 u78 78),Z1118,Z1118⟩,⟨Z1946,(R Z5453 u91 91),Z1946,Z1946⟩,⟨(R u53 Z2754 53),Z6486,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3789,(R Z7623 u110 110),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R Z4891 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2073,(R (R Z5631 u32 32) u96 96),Z2073,Z2073⟩,⟨(R u57 Z2920 57),Z6758,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z707,(R (R Z4064 u79 79) u91 91),(R (R Z7832 u64 64) u128 128),Z707⟩,⟨Z1481,(R Z5044 u79 79),Z1481,Z1481⟩,⟨Z2362,(R Z5812 u107 107),Z2362,Z2362⟩,⟨Z3087,(R Z6928 u110 110),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,Z7257,(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z4596 u107 107),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1815 u107 107),Z5292,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2694,(R Z6278 u110 110),Z2694,Z2694⟩⟩,⟨⟨(R Z277 u66 66),Z3672,(R Z7449 u110 110),(R Z277 u66 66)⟩,⟨Z1151,(R Z4819 u78 78),Z1151,Z1151⟩,⟨(R Z1975 u110 110),(R (R Z5513 u32 32) u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2786 117),Z6546,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z3835,(R (R Z7681 u64 64) u128 128),(R (R Z541 u79 79) u107 107)⟩,⟨(R u74 Z1320 74),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u106 (R u74 Z2166 74) 106),(R (R Z5647 u32 32) u96 96),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u121 Z2939 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z762,Z4164,Z762,Z762⟩,⟨Z1517,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1517,Z1517⟩,⟨Z2465,Z5860,Z2465,Z2465⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6978 u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3505,(R (R (R Z7289 u64 64) u110 110) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),Z4720,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),(R (R Z5347 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2715,Z6342,Z2715,Z2715⟩⟩,⟨⟨(R Z332 u79 79),Z3719,(R (R Z7478 u64 64) u128 128),(R Z332 u79 79)⟩,⟨Z1175,(R Z4842 u78 78),Z1175,Z1175⟩,⟨(R u111 Z2020 111),Z5583,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2833 117),Z6630,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u74 (R u68 Z587 68) 74),Z3877,(R Z7744 u110 110),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1366,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1366,Z1366⟩,⟨Z2247,Z5687,Z2247,Z2247⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6846,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4336 u91 91) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1564,(R Z5129 u107 107),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5994,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3206 u128 128),(R Z7023 u110 110),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3566,(R (R Z7352 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1093,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1093,Z1093⟩,⟨(R u117 Z1903 117),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2737 117),Z6412,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3746,(R (R Z7556 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1218,(R (R Z4872 u78 78) u107 107),Z1218,Z1218⟩,⟨Z2052,(R (R Z5606 u32 32) u96 96),Z2052,Z2052⟩,⟨Z2892,(R (R (R Z6697 u64 64) u110 110) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7787 u110 110),(R Z650 u78 78)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z4998 u79 79),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2304,Z5728,Z2304,Z2304⟩,⟨(R u57 Z3013 57),Z6901,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z903,(R (R Z4439 u32 32) u96 96),Z903,Z903⟩,⟨(R (R Z1605 u79 79) u91 91),Z5197,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2611,Z6062,Z2611,Z2611⟩,⟨Z3327,(R (R Z7187 u64 64) u128 128),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3388,Z7232,(R u1 Z8 1)⟩,⟨Z970,Z4487,Z970,Z970⟩,⟨(R u106 Z1752 106),(R Z5249 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2669,(R (R Z6232 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨Z228,Z3613,(R (R Z7422 u64 64) u128 128),Z228⟩,⟨Z1124,(R Z4798 u78 78),Z1124,Z1124⟩,⟨Z1950,(R (R Z5479 u91 91) u107 107),Z1950,Z1950⟩,⟨(R u53 Z2758 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z3801,(R Z7639 u110 110),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u121 Z1280 121),(R Z4896 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2079,(R (R Z5635 u32 32) u96 96),Z2079,Z2079⟩,⟨(R u57 Z2927 57),Z6769,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z713,(R (R (R Z4072 u32 32) u79 79) u96 96),(R Z7838 u110 110),Z713⟩,⟨Z1495,(R Z5049 u79 79),Z1495,Z1495⟩,⟨(R Z2370 u42 42),Z5826,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3094,Z6935,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3470,Z7263,(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z4616 u107 107),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),Z5297,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2698,Z6294,Z2698,Z2698⟩⟩,⟨⟨Z290,Z3680,Z7456,Z290⟩,⟨Z1156,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1156,Z1156⟩,⟨(R Z1998 u47 47),(R (R Z5517 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2805,Z6564,Z2805,Z2805⟩⟩,⟨⟨(R u4 Z551 4),Z3858,Z7688,(R u4 Z551 4)⟩,⟨(R u74 Z1328 74),(R Z4935 u79 79),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u106 (R u74 Z2178 74) 106),(R (R Z5651 u32 32) u96 96),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u121 Z2943 121),(R (R Z6817 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z780,(R (R Z4204 u32 32) u96 96),Z780,Z780⟩,⟨(R Z1521 u32 32),(R (R Z5115 u32 32) u96 96),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R (R Z2475 u47 47) u64 64),Z5866,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6991 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3531,Z7297,(R u4 Z151 4)⟩,⟨(R u117 Z1062 117),(R (R Z4739 u78 78) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1860 68),(R (R Z5351 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),Z6354,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3725,(R (R (R Z7485 u64 64) u110 110) u128 128),(R u4 Z339 4)⟩,⟨Z1179,(R Z4846 u78 78),Z1179,Z1179⟩,⟨Z2030,(R (R Z5591 u32 32) u96 96),Z2030,Z2030⟩,⟨(R u117 Z2843 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z599,Z3881,(R Z7755 u110 110),Z599⟩,⟨Z1397,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1397,Z1397⟩,⟨Z2259,Z5692,Z2259,Z2259⟩,⟨(R u121 Z2979 121),(R Z6859 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z864,(R Z4356 u91 91),Z864,Z864⟩,⟨Z1568,Z5135,Z1568,Z1568⟩,⟨Z2575,(R Z6014 u110 110),Z2575,Z2575⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7032 u110 110),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨Z175,Z3575,Z7357,Z175⟩,⟨Z1101,(R Z4765 u78 78),Z1101,Z1101⟩,⟨(R u117 Z1911 117),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2741 117),Z6426,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3761,(R (R Z7577 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R Z1230 u96 96),(R Z4876 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2059,(R (R (R Z5619 u32 32) u96 96) u107 107),Z2059,Z2059⟩,⟨Z2901,(R (R Z6712 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z656,(R Z4008 u78 78),(R (R Z7796 u64 64) u128 128),Z656⟩,⟨Z1447,(R Z5008 u79 79),Z1447,Z1447⟩,⟨(R Z2319 u47 47),Z5734,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 Z3027 121),Z6907,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z914 u66 66),(R (R Z4444 u32 32) u96 96),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u65 Z1692 65),(R Z5215 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z6086 u110 110),Z2635,Z2635⟩,⟨Z3341,Z7192,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3428,Z7242,(R u1 Z14 1)⟩,⟨(R u4 Z980 4),Z4504,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1777,Z5256,Z1777,Z1777⟩,⟨Z2677,Z6246,Z2677,Z2677⟩⟩,⟨⟨Z251,Z3635,Z7428,Z251⟩,⟨Z1128,(R (R Z4806 u78 78) u91 91),Z1128,Z1128⟩,⟨Z1962,(R Z5494 u91 91),Z1962,Z1962⟩,⟨(R u53 Z2762 53),Z6514,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z493,Z3809,(R Z7656 u110 110),Z493⟩,⟨Z1301,(R Z4901 u78 78),Z1301,Z1301⟩,⟨Z2083,(R (R Z5639 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u121 Z2931 121),Z6777,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z722,(R Z4092 u79 79),(R (R (R Z7845 u64 64) u110 110) u128 128),Z722⟩,⟨Z1499,(R Z5056 u79 79),Z1499,Z1499⟩,⟨(R u111 Z2441 111),Z5841,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R Z3101 u128 128),Z6940,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3488,(R Z7274 u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),Z4652,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),(R (R Z5327 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2704,Z6310,Z2704,Z2704⟩⟩,⟨⟨Z303,Z3686,Z7461,Z303⟩,⟨Z1161,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1161,Z1161⟩,⟨Z2007,Z5525,Z2007,Z2007⟩,⟨(R u53 Z2809 53),(R (R Z6568 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3862,(R (R Z7704 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1344,(R (R Z4955 u79 79) u91 91),Z1344,Z1344⟩,⟨Z2193,Z5657,Z2193,Z2193⟩,⟨(R u57 Z2947 57),Z6823,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4261 u32 32) u96 96),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1544,(R (R Z5120 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u111 Z2485 111),Z5962,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3177,(R (R Z7000 u64 64) u128 128),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3540,(R Z7303 u110 110),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R (R Z4744 u78 78) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,Z5407,Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z6378,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3730,(R (R Z7511 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1186,(R Z4852 u78 78),Z1186,Z1186⟩,⟨Z2034,(R (R Z5595 u32 32) u96 96),Z2034,Z2034⟩,⟨(R u117 Z2847 117),Z6666,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z615,Z3885,(R Z7764 u110 110),Z615⟩,⟨(R Z1415 u32 32),(R (R (R Z4988 u32 32) u79 79) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2279 106),Z5698,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2999,(R (R Z6868 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z882,(R (R Z4372 u32 32) u96 96),Z882,Z882⟩,⟨Z1572,(R Z5161 u107 107),Z1572,Z1572⟩,⟨Z2583,(R (R Z6028 u64 64) u128 128),Z2583,Z2583⟩,⟨(R Z3237 u47 47),Z7176,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3582,(R Z7366 u110 110),(R u1 Z182 1)⟩,⟨Z1105,(R Z4773 u78 78),Z1105,Z1105⟩,⟨Z1919,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1919,Z1919⟩,⟨(R u117 Z2745 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,Z3776,Z7588,Z387⟩,⟨Z1235,(R Z4881 u78 78),Z1235,Z1235⟩,⟨Z2064,(R (R (R Z5623 u32 32) u96 96) u107 107),Z2064,Z2064⟩,⟨Z2908,Z6725,Z2908,Z2908⟩⟩,⟨⟨Z667,(R Z4028 u78 78),(R (R Z7807 u64 64) u128 128),Z667⟩,⟨Z1471,(R (R Z5027 u79 79) u107 107),Z1471,Z1471⟩,⟨(R u111 Z2336 111),(R Z5792 u107 107),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3068,(R Z6913 u110 110),Z3068,Z3068⟩⟩,⟨⟨Z926,(R (R Z4452 u32 32) u96 96),Z926,Z926⟩,⟨Z1706,(R (R Z5235 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2646,Z6170,Z2646,Z2646⟩,⟨Z3355,(R Z7198 u110 110),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,Z7248,(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z4528,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1789,Z5263,Z1789,Z1789⟩,⟨Z2683,Z6260,Z2683,Z2683⟩⟩,⟨⟨Z264,Z3644,(R Z7440 u110 110),Z264⟩,⟨Z1135,(R (R Z4811 u78 78) u91 91),Z1135,Z1135⟩,⟨(R Z1971 u110 110),(R Z5508 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2782 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z514,Z3828,(R (R Z7666 u64 64) u128 128),Z514⟩,⟨(R Z1314 u10 10),(R Z4909 u79 79),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5643 u32 32) u96 96),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2935 121),Z6784,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z731 u47 47),(R Z4120 u79 79),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1507,(R Z5064 u107 107),Z1507,Z1507⟩,⟨(R u111 (R Z2451 u79 79) 111),Z5854,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,⟨Z3105,(R (R Z6958 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3498,(R (R Z7282 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),Z4683,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1837 4),(R (R (R Z5343 u32 32) u96 96) u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2709,Z6322,Z2709,Z2709⟩⟩,⟨⟨Z323,Z3692,(R Z7470 u110 110),Z323⟩,⟨Z1165,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1165,Z1165⟩,⟨(R u111 Z2012 111),Z5559,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2819 53),(R (R Z6600 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3873,(R (R Z7726 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1352,(R (R Z4964 u79 79) u91 91),Z1352,Z1352⟩,⟨(R Z2210 u47 47),(R Z5676 u107 107),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2953 57),(R (R Z6838 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4316 u91 91),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5124 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5978,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨(R Z3181 u64 64),(R (R Z7008 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3547,Z7334,(R u68 Z163 68)⟩,⟨Z1079,(R (R Z4749 u78 78) u79 79),Z1079,Z1079⟩,⟨(R u53 Z1885 53),Z5417,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2731 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3737,(R Z7535 u110 110),(R u4 Z353 4)⟩,⟨Z1209,(R Z4856 u78 78),Z1209,Z1209⟩,⟨Z2044,(R (R Z5600 u32 32) u96 96),Z2044,Z2044⟩,⟨(R Z2880 u64 64),Z6682,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3950,(R (R Z7781 u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨Z1435,(R Z4994 u79 79),Z1435,Z1435⟩,⟨(R u106 Z2284 106),Z5706,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z3003 57),(R (R Z6877 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z895,(R (R Z4428 u32 32) u96 96),Z895,Z895⟩,⟨(R (R Z1601 u91 91) u96 96),Z5183,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2602,Z6046,Z2602,Z2602⟩,⟨(R Z3259 u128 128),Z7181,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3589,(R (R Z7387 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1114,(R Z4780 u78 78),Z1114,Z1114⟩,⟨Z1939,(R Z5446 u91 91),Z1939,Z1939⟩,⟨(R u117 Z2750 117),Z6466,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3783,(R (R Z7604 u64 64) u128 128),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u57 Z1245 57),(R Z4886 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2068,(R (R Z5627 u32 32) u96 96),Z2068,Z2068⟩,⟨(R u57 Z2914 57),Z6749,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z676,(R Z4044 u78 78),(R Z7823 u110 110),Z676⟩,⟨Z1475,(R Z5038 u79 79),Z1475,Z1475⟩,⟨Z2352,(R Z5804 u107 107),Z2352,Z2352⟩,⟨(R Z3075 u64 64),Z6922,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z941,(R (R Z4460 u32 32) u96 96),Z941,Z941⟩,⟨(R Z1734 u42 42),(R (R Z5240 u32 32) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2659,Z6190,Z2659,Z2659⟩,⟨Z3373,(R (R Z7214 u64 64) u128 128),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,Z7227,(R u1 Z5 1)⟩,⟨(R Z967 u91 91),(R (R Z4468 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u106 Z1746 106),(R (R Z5245 u32 32) u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2666,(R Z6218 u110 110),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z218 65),Z3596,Z7399,(R u65 Z218 65)⟩,⟨Z1119,(R Z4793 u78 78),Z1119,Z1119⟩,⟨Z1947,(R Z5462 u91 91),Z1947,Z1947⟩,⟨(R u53 Z2755 53),(R (R Z6489 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3791,(R (R Z7626 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z4892 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2076,(R (R Z5632 u32 32) u96 96),Z2076,Z2076⟩,⟨(R u57 Z2921 57),(R Z6760 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z708,(R Z4068 u79 79),(R Z7833 u110 110),Z708⟩,⟨Z1484,(R Z5045 u79 79),Z1484,Z1484⟩,⟨Z2363,(R Z5813 u107 107),Z2363,Z2363⟩,⟨Z3088,(R (R Z6931 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,Z7259,(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z4600 u107 107),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1816 u107 107),Z5293,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2695,Z6286,Z2695,Z2695⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z3675,Z7451,(R (R Z279 u66 66) u78 78)⟩,⟨Z1153,(R Z4820 u78 78),Z1153,Z1153⟩,⟨(R Z1976 u110 110),(R (R Z5514 u32 32) u96 96),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2787 117),Z6550,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),Z3837,(R Z7683 u110 110),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨(R u74 Z1322 74),(R Z4925 u79 79),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R (R Z5648 u32 32) u96 96),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u121 Z2940 121),Z6798,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z771,(R Z4196 u91 91),Z771,Z771⟩,⟨Z1518,(R Z5090 u91 91),Z1518,Z1518⟩,⟨Z2467,Z5861,Z2467,Z2467⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6981 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3524,(R (R Z7292 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),Z4728,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),(R (R Z5348 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2716,(R (R Z6346 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R Z333 u79 79),Z3721,Z7481,(R Z333 u79 79)⟩,⟨Z1176,(R Z4843 u78 78),Z1176,Z1176⟩,⟨(R u111 Z2021 111),(R (R Z5587 u32 32) u96 96),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2834 117),Z6634,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3878,(R (R Z7747 u64 64) u128 128),(R u68 Z589 68)⟩,⟨Z1367,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1367,Z1367⟩,⟨Z2248,Z5688,Z2248,Z2248⟩,⟨(R u121 Z2976 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4340 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1565,Z5130,Z1565,Z1565⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6002,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7026 u64 64) u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3568,Z7353,(R u68 Z172 68)⟩,⟨Z1097,(R Z4756 u78 78),Z1097,Z1097⟩,⟨(R u117 Z1905 117),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2738 117),Z6414,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3756,(R (R (R Z7563 u64 64) u110 110) u128 128),(R u68 Z371 68)⟩,⟨Z1221,(R (R Z4873 u78 78) u107 107),Z1221,Z1221⟩,⟨Z2055,(R (R Z5607 u32 32) u96 96),Z2055,Z2055⟩,⟨Z2895,(R (R (R Z6698 u64 64) u110 110) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z3999 u32 32) u78 78) u96 96),(R (R Z7790 u64 64) u128 128),(R Z651 u79 79)⟩,⟨(R Z1444 u91 91),(R Z4999 u79 79),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2313,Z5730,Z2313,Z2313⟩,⟨(R u57 Z3014 57),Z6902,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z908,(R (R Z4440 u32 32) u96 96),Z908,Z908⟩,⟨Z1659,Z5203,Z1659,Z1659⟩,⟨Z2613,Z6074,Z2613,Z2613⟩,⟨Z3331,Z7189,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3422,(R (R Z7237 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),Z4488,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z1755 106),Z5250,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2670,Z6234,Z2670,Z2670⟩⟩,⟨⟨Z248,Z3620,Z7423,Z248⟩,⟨Z1125,(R (R Z4799 u78 78) u91 91),Z1125,Z1125⟩,⟨Z1951,(R Z5486 u91 91),Z1951,Z1951⟩,⟨(R u53 Z2759 53),Z6494,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z3803,(R (R Z7642 u64 64) u128 128),(R u106 (R u74 Z476 74) 106)⟩,⟨(R Z1282 u91 91),(R Z4898 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2080,(R (R Z5636 u32 32) u96 96),Z2080,Z2080⟩,⟨(R u57 Z2928 57),Z6770,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z716,(R Z4076 u79 79),(R (R (R Z7839 u64 64) u110 110) u128 128),Z716⟩,⟨Z1496,(R Z5050 u79 79),Z1496,Z1496⟩,⟨(R u111 Z2429 111),Z5828,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3098,Z6936,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3471,(R (R Z7264 u64 64) u128 128),(R (R u65 Z34 65) u66 66)⟩,⟨(R u68 Z1012 68),(R Z4620 u107 107),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),Z5305,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2699,Z6298,Z2699,Z2699⟩⟩,⟨⟨Z291,Z3682,(R Z7457 u110 110),Z291⟩,⟨Z1157,(R (R (R (R Z4829 u32 32) u78 78) u96 96) u107 107),Z1157,Z1157⟩,⟨(R Z2001 u47 47),(R (R Z5518 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2806,(R (R Z6565 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z554 4),Z3859,(R (R Z7696 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1329,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1329,Z1329⟩,⟨(R u106 (R u74 Z2182 74) 106),(R (R Z5652 u32 32) u96 96),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u121 Z2944 121),Z6819,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z783 u32 32),(R Z4220 u107 107),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1531,(R (R Z5116 u32 32) u96 96),Z1531,Z1531⟩,⟨(R (R Z2477 u47 47) u64 64),Z5867,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3158,Z6992,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3534,Z7298,(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),(R (R Z4740 u78 78) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1862 68),Z5369,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2722 53),Z6358,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3726,(R (R Z7488 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1180,(R Z4848 u78 78),Z1180,Z1180⟩,⟨Z2031,(R (R Z5592 u32 32) u96 96),Z2031,Z2031⟩,⟨(R u117 Z2844 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z602,Z3882,(R (R Z7758 u64 64) u128 128),Z602⟩,⟨Z1398,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1398,Z1398⟩,⟨(R Z2264 u42 42),Z5693,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z6862 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z869,(R Z4364 u91 91),Z869,Z869⟩,⟨Z1569,Z5136,Z1569,Z1569⟩,⟨Z2576,Z6022,Z2576,Z2576⟩,⟨(R Z3233 u64 64),(R (R (R Z7033 u64 64) u110 110) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3577,(R Z7358 u110 110),(R u1 Z176 1)⟩,⟨Z1102,(R Z4766 u78 78),Z1102,Z1102⟩,⟨(R u117 Z1913 117),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2742 117),Z6430,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3762,Z7582,(R u68 Z378 68)⟩,⟨(R Z1232 u96 96),(R Z4878 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2060,(R (R (R Z5620 u32 32) u96 96) u107 107),Z2060,Z2060⟩,⟨Z2904,Z6716,Z2904,Z2904⟩⟩,⟨⟨Z661,(R (R Z4016 u78 78) u107 107),(R Z7799 u110 110),Z661⟩,⟨Z1450,(R Z5010 u79 79),Z1450,Z1450⟩,⟨Z2320,Z5743,Z2320,Z2320⟩,⟨(R u121 Z3036 121),Z6908,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z915 u66 66),(R (R Z4445 u32 32) u96 96),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u65 Z1698 65),(R Z5216 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z6094,Z2639,Z2639⟩,⟨Z3351,Z7193,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3430,Z7243,(R u1 Z15 1)⟩,⟨(R u4 Z982 4),Z4508,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1782,(R Z5259 u107 107),Z1782,Z1782⟩,⟨Z2679,Z6250,Z2679,Z2679⟩⟩,⟨⟨Z253,Z3637,(R Z7430 u110 110),Z253⟩,⟨Z1129,(R (R Z4807 u78 78) u91 91),Z1129,Z1129⟩,⟨Z1963,(R Z5500 u91 91),Z1963,Z1963⟩,⟨(R u53 Z2763 53),(R Z6517 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z500,Z3823,(R (R Z7659 u64 64) u128 128),Z500⟩,⟨Z1310,(R Z4902 u78 78),Z1310,Z1310⟩,⟨(R u57 Z2095 57),(R (R Z5640 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),(R (R Z6778 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z728 u47 47),(R Z4100 u79 79),(R (R (R Z7851 u64 64) u110 110) u128 128),(R Z728 u47 47)⟩,⟨Z1500,(R (R Z5060 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u111 (R Z2448 u107 107) 111),Z5842,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3102,(R Z6942 u110 110),Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z88,Z3489,Z7276,Z88⟩,⟨Z1023,Z4656,Z1023,Z1023⟩,⟨(R u4 Z1833 4),Z5336,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2705,Z6314,Z2705,Z2705⟩⟩,⟨⟨Z304,Z3689,Z7462,Z304⟩,⟨Z1162,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1162,Z1162⟩,⟨(R u111 Z2008 111),Z5530,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2810 53),Z6578,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3864,(R (R Z7711 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1346,(R (R (R Z4957 u79 79) u91 91) u107 107),Z1346,Z1346⟩,⟨Z2198,Z5660,Z2198,Z2198⟩,⟨(R u57 Z2948 57),(R Z6825 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4263 u32 32) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5121 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 Z2487 111),Z5966,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3178,Z7003,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3543,Z7305,(R u68 Z160 68)⟩,⟨Z1070,(R (R Z4745 u78 78) u79 79),Z1070,Z1070⟩,⟨(R u53 Z1874 53),Z5408,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2726 53),Z6382,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3732,(R Z7518 u110 110),(R u4 Z347 4)⟩,⟨(R Z1203 u32 32),(R Z4853 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2038,(R (R Z5596 u32 32) u96 96),Z2038,Z2038⟩,⟨(R u117 Z2848 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z621,Z3886,(R (R (R Z7765 u64 64) u110 110) u128 128),Z621⟩,⟨Z1418,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1418,Z1418⟩,⟨(R u106 Z2280 106),Z5699,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z3000 57),(R Z6870 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z885,(R (R Z4421 u32 32) u96 96),Z885,Z885⟩,⟨Z1573,Z5168,Z1573,Z1573⟩,⟨Z2585,Z6034,Z2585,Z2585⟩,⟨(R u111 Z3254 111),Z7177,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3583,Z7368,(R u1 Z186 1)⟩,⟨Z1108,(R Z4777 u78 78),Z1108,Z1108⟩,⟨Z1924,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1924,Z1924⟩,⟨(R u117 Z2747 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3778,(R (R Z7596 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z4883 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2065,(R (R (R Z5624 u32 32) u96 96) u107 107),Z2065,Z2065⟩,⟨(R Z2909 u128 128),(R Z6727 u110 110),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z668,(R Z4032 u78 78),(R (R (R Z7814 u64 64) u110 110) u128 128),Z668⟩,⟨Z1472,(R Z5029 u79 79),Z1472,Z1472⟩,⟨(R Z2346 u110 110),(R Z5794 u107 107),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3072,(R (R Z6916 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z935,(R (R Z4453 u32 32) u96 96),Z935,Z935⟩,⟨Z1712,(R (R Z5236 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2647,Z6174,Z2647,Z2647⟩,⟨Z3357,Z7200,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,Z7251,(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z4532,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1803,Z5266,Z1803,Z1803⟩,⟨Z2684,Z6266,Z2684,Z2684⟩⟩,⟨⟨Z270,Z3647,(R (R Z7443 u64 64) u128 128),Z270⟩,⟨Z1137,(R (R Z4812 u78 78) u91 91),Z1137,Z1137⟩,⟨(R Z1972 u110 110),(R (R Z5509 u32 32) u96 96),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2783 117),Z6534,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z515,Z3829,(R (R Z7672 u64 64) u128 128),Z515⟩,⟨Z1315,(R Z4910 u79 79),Z1315,Z1315⟩,⟨(R u121 Z2126 121),(R (R Z5644 u32 32) u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2936 121),Z6787,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z758,(R (R Z4137 u32 32) u96 96),Z758,Z758⟩,⟨Z1508,(R (R Z5075 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u111 (R (R Z2452 u79 79) u107 107) 111),Z5855,(R u111 (R (R Z2452 u79 79) u107 107) 111),(R u111 (R (R Z2452 u79 79) u107 107) 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6967 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3500,Z7285,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1033 53),Z4688,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1838 4),(R (R Z5344 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2710,Z6326,Z2710,Z2710⟩⟩,⟨⟨(R Z328 u79 79),Z3694,(R (R Z7473 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1169,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1169,Z1169⟩,⟨Z2013,Z5568,Z2013,Z2013⟩,⟨(R u53 Z2820 53),Z6606,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3874,(R (R (R Z7729 u64 64) u110 110) u128 128),(R u68 Z581 68)⟩,⟨Z1358,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1358,Z1358⟩,⟨(R Z2212 u47 47),Z5680,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2955 57),Z6839,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1551 u78 78),(R (R Z5125 u32 32) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5982,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3182 u64 64),(R Z7012 u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3548,Z7337,(R u68 Z168 68)⟩,⟨Z1087,(R (R Z4750 u78 78) u79 79),Z1087,Z1087⟩,⟨(R u53 Z1888 53),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2732 53),Z6402,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3738,(R (R Z7538 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1211,(R Z4857 u78 78),Z1211,Z1211⟩,⟨Z2045,(R (R Z5601 u32 32) u96 96),Z2045,Z2045⟩,⟨(R Z2881 u64 64),(R (R Z6686 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3954,Z7782,(R (R Z647 u78 78) u79 79)⟩,⟨Z1436,(R Z4995 u79 79),Z1436,Z1436⟩,⟨Z2287,Z5707,Z2287,Z2287⟩,⟨(R u57 Z3010 57),(R Z6879 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z897,(R (R (R Z4433 u32 32) u96 96) u107 107),Z897,Z897⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5188,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2607,Z6050,Z2607,Z2607⟩,⟨Z3317,Z7182,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3591,(R (R Z7391 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1115,(R (R Z4784 u78 78) u91 91),Z1115,Z1115⟩,⟨Z1942,(R Z5447 u91 91),Z1942,Z1942⟩,⟨(R u117 Z2751 117),Z6470,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3784,(R Z7608 u110 110),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u57 Z1248 57),(R Z4887 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2070,(R (R Z5628 u32 32) u96 96),Z2070,Z2070⟩,⟨(R u57 Z2916 57),Z6754,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z677 u10 10),(R Z4052 u79 79),Z7825,(R Z677 u10 10)⟩,⟨Z1476,(R Z5040 u79 79),Z1476,Z1476⟩,⟨Z2356,(R Z5807 u107 107),Z2356,Z2356⟩,⟨Z3076,Z6923,Z3076,Z3076⟩⟩,⟨⟨Z950,(R (R Z4461 u32 32) u96 96),Z950,Z950⟩,⟨(R Z1736 u42 42),(R (R Z5241 u32 32) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2660,Z6194,Z2660,Z2660⟩,⟨Z3375,Z7218,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3384,Z7228,(R u1 Z6 1)⟩,⟨(R Z968 u91 91),Z4472,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u106 Z1749 106),(R (R Z5246 u32 32) u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2667,Z6226,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z219 65),Z3602,Z7400,(R u65 Z219 65)⟩,⟨Z1122,(R Z4794 u78 78),Z1122,Z1122⟩,⟨Z1948,(R (R Z5476 u91 91) u107 107),Z1948,Z1948⟩,⟨(R u53 Z2756 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3792,(R Z7628 u110 110),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z4894 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2077,(R (R Z5633 u32 32) u96 96),Z2077,Z2077⟩,⟨(R u57 Z2922 57),(R (R Z6763 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z710,(R (R (R Z4069 u32 32) u79 79) u96 96),Z7835,Z710⟩,⟨Z1485,(R Z5047 u79 79),Z1485,Z1485⟩,⟨Z2364,Z5817,Z2364,Z2364⟩,⟨Z3092,Z6933,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,Z7260,(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z4604 u107 107),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1817 u107 107),Z5294,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2696,(R (R Z6290 u64 64) u128 128),Z2696,Z2696⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),Z3677,(R (R Z7452 u64 64) u128 128),(R (R Z280 u66 66) u78 78)⟩,⟨Z1154,(R Z4822 u78 78),Z1154,Z1154⟩,⟨Z1977,(R (R Z5515 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2788 117),(R Z6554 u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),Z3840,(R (R (R Z7684 u64 64) u110 110) u128 128),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨Z1325,(R Z4930 u79 79),Z1325,Z1325⟩,⟨(R u106 Z2176 106),(R (R Z5649 u32 32) u96 96),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2941 121),(R Z6802 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z773,(R (R Z4201 u32 32) u96 96),Z773,Z773⟩,⟨Z1519,(R (R Z5102 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2469,Z5864,Z2469,Z2469⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6982,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3527,Z7294,(R u4 Z144 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z4736 u78 78) u79 79) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1857 68),(R (R Z5349 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2717,(R (R Z6348 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨Z334,Z3722,(R (R Z7482 u64 64) u128 128),Z334⟩,⟨Z1177,(R Z4844 u78 78),Z1177,Z1177⟩,⟨(R u111 Z2023 111),(R (R (R Z5589 u32 32) u96 96) u107 107),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2835 117),(R Z6638 u110 110),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3879,(R Z7750 u110 110),(R u68 Z590 68)⟩,⟨Z1394,(R (R (R (R Z4982 u32 32) u79 79) u96 96) u107 107),Z1394,Z1394⟩,⟨Z2249,Z5689,Z2249,Z2249⟩,⟨(R u121 Z2977 121),(R Z6852 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4344 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1566,Z5131,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6006,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7027 u110 110),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3570,Z7355,(R u68 Z173 68)⟩,⟨Z1098,(R Z4763 u78 78),Z1098,Z1098⟩,⟨(R u117 Z1907 117),(R (R (R (R Z5434 u32 32) u91 91) u96 96) u107 107),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2739 117),Z6416,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3758,(R (R Z7566 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1224,(R (R Z4874 u78 78) u107 107),Z1224,Z1224⟩,⟨Z2056,(R (R (R Z5617 u32 32) u96 96) u107 107),Z2056,Z2056⟩,⟨Z2897,(R (R (R Z6700 u64 64) u110 110) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z654,(R (R (R Z4000 u32 32) u78 78) u96 96),(R Z7792 u110 110),Z654⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5000 u79 79),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R Z2316 u47 47),Z5732,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u57 Z3015 57),Z6905,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z911 u66 66),(R (R Z4441 u32 32) u96 96),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u1 Z1663 1),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6078,Z2623,Z2623⟩,⟨Z3337,Z7190,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3425,Z7238,(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z4492,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1761 u66 66),Z5251,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2671,Z6238,Z2671,Z2671⟩⟩,⟨⟨Z249,Z3632,Z7424,Z249⟩,⟨Z1126,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z1126,Z1126⟩,⟨Z1954,(R Z5489 u91 91),Z1954,Z1954⟩,⟨(R u53 Z2760 53),Z6496,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z3806,(R Z7648 u110 110),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1288,(R Z4899 u78 78),Z1288,Z1288⟩,⟨Z2081,(R (R Z5637 u32 32) u96 96),Z2081,Z2081⟩,⟨(R u57 Z2929 57),Z6774,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z717,(R Z4080 u79 79),(R (R Z7842 u64 64) u128 128),Z717⟩,⟨Z1497,(R Z5052 u79 79),Z1497,Z1497⟩,⟨(R u111 Z2430 111),Z5838,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R Z3099 u128 128),Z6937,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3472,Z7266,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z4628,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),Z5308,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2701,Z6302,Z2701,Z2701⟩⟩,⟨⟨Z301,Z3683,Z7459,Z301⟩,⟨Z1158,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1158,Z1158⟩,⟨(R Z2003 u47 47),(R (R Z5519 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2807 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3860,Z7699,(R u4 Z555 4)⟩,⟨(R u74 Z1331 74),(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z5654 u107 107),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2945 121),Z6820,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4228,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1533,(R (R (R Z5118 u32 32) u96 96) u107 107),Z1533,Z1533⟩,⟨(R (R Z2478 u47 47) u64 64),Z5872,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3175,Z6995,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3536,Z7300,(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4742 u78 78) u79 79) u107 107),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1863 68),(R Z5386 u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2723 53),Z6362,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3727,(R Z7497 u110 110),(R u4 Z341 4)⟩,⟨Z1181,(R (R Z4850 u78 78) u107 107),Z1181,Z1181⟩,⟨Z2032,(R (R Z5593 u32 32) u96 96),Z2032,Z2032⟩,⟨(R u117 Z2845 117),Z6654,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z603,Z3883,(R Z7759 u110 110),Z603⟩,⟨Z1403,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1403,Z1403⟩,⟨(R Z2266 u42 42),Z5694,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2981 121),Z6864,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z871,(R Z4368 u91 91),Z871,Z871⟩,⟨Z1570,(R Z5139 u107 107),Z1570,Z1570⟩,⟨Z2581,(R (R Z6025 u64 64) u128 128),Z2581,Z2581⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7036 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3579,(R (R Z7361 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1103,(R Z4767 u78 78),Z1103,Z1103⟩,⟨(R u117 Z1914 117),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2743 117),(R Z6434 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3763,(R Z7584 u110 110),(R u68 Z379 68)⟩,⟨(R Z1233 u96 96),(R Z4879 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2061,(R (R (R Z5621 u32 32) u96 96) u107 107),Z2061,Z2061⟩,⟨(R Z2906 u128 128),Z6719,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z662,(R Z4024 u78 78),(R (R Z7802 u64 64) u128 128),Z662⟩,⟨Z1469,(R Z5011 u79 79),Z1469,Z1469⟩,⟨(R Z2321 u47 47),Z5748,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3050 u91 91) u107 107),Z6910,(R (R Z3050 u91 91) u107 107),(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨(R Z916 u66 66),(R (R Z4448 u32 32) u96 96),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u65 Z1700 65),(R Z5220 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2644,(R (R Z6098 u64 64) u128 128),Z2644,Z2644⟩,⟨Z3352,Z7195,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3441,(R Z7244 u110 110),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),Z4512,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1787,Z5261,Z1787,Z1787⟩,⟨Z2680,Z6254,Z2680,Z2680⟩⟩,⟨⟨Z254,Z3639,(R (R Z7433 u64 64) u128 128),Z254⟩,⟨Z1130,(R (R Z4809 u78 78) u91 91),Z1130,Z1130⟩,⟨Z1966,(R Z5506 u91 91),Z1966,Z1966⟩,⟨(R u117 Z2780 117),(R Z6518 u110 110),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z506,Z3826,Z7661,Z506⟩,⟨(R Z1311 u10 10),(R Z4903 u78 78),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5641 u32 32) u96 96),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2933 121),Z6781,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z729 u47 47),(R Z4104 u79 79),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1505,Z5061,Z1505,Z1505⟩,⟨(R u111 (R (R Z2449 u79 79) u107 107) 111),Z5843,(R u111 (R (R Z2449 u79 79) u107 107) 111),(R u111 (R (R Z2449 u79 79) u107 107) 111)⟩,⟨(R Z3103 u128 128),Z6944,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3495,(R (R Z7277 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),Z4672,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),(R (R Z5340 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2706,Z6316,Z2706,Z2706⟩⟩,⟨⟨Z310,Z3690,(R (R Z7467 u64 64) u128 128),Z310⟩,⟨Z1163,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1163,Z1163⟩,⟨Z2010,Z5538,Z2010,Z2010⟩,⟨(R u53 Z2817 53),Z6594,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),Z3866,(R Z7714 u110 110),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1347,(R (R Z4959 u79 79) u91 91),Z1347,Z1347⟩,⟨Z2199,Z5661,Z2199,Z2199⟩,⟨(R u57 Z2950 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4264 u32 32) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R Z1548 u96 96),(R (R Z5122 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 Z2489 111),Z5970,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨(R Z3179 u64 64),Z7004,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3545,(R (R Z7306 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1076,(R (R Z4746 u78 78) u79 79),Z1076,Z1076⟩,⟨(R u53 Z1877 53),Z5411,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2728 53),(R Z6386 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3733,(R Z7527 u110 110),(R u4 Z351 4)⟩,⟨(R Z1207 u32 32),(R Z4854 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2039,(R (R Z5597 u32 32) u96 96),Z2039,Z2039⟩,⟨Z2859,(R (R Z6672 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z644,(R Z3914 u91 91),(R (R Z7768 u64 64) u128 128),Z644⟩,⟨(R Z1419 u32 32),(R (R (R Z4990 u32 32) u79 79) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2281 106),Z5700,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z3001 57),(R (R Z6873 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z887,(R (R Z4424 u32 32) u96 96),Z887,Z887⟩,⟨Z1594,Z5170,Z1594,Z1594⟩,⟨Z2598,Z6038,Z2598,Z2598⟩,⟨(R u111 Z3256 111),Z7178,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3585,(R (R Z7369 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1110,(R Z4778 u78 78),Z1110,Z1110⟩,⟨Z1935,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1935,Z1935⟩,⟨(R u117 Z2748 117),Z6450,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3780,Z7599,(R u74 (R u65 Z415 65) 74)⟩,⟨(R u57 Z1242 57),(R Z4884 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2066,(R (R Z5625 u32 32) u96 96),Z2066,Z2066⟩,⟨(R Z2910 u128 128),(R (R Z6730 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z672,(R Z4037 u78 78),(R Z7819 u110 110),Z672⟩,⟨Z1473,(R Z5032 u79 79),Z1473,Z1473⟩,⟨Z2350,(R Z5798 u107 107),Z2350,Z2350⟩,⟨(R Z3073 u64 64),Z6917,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z938,(R (R Z4456 u32 32) u96 96),Z938,Z938⟩,⟨Z1718,(R (R (R Z5238 u32 32) u96 96) u107 107),Z1718,Z1718⟩,⟨Z2648,Z6178,Z2648,Z2648⟩,⟨Z3359,(R (R Z7201 u64 64) u128 128),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R Z7253 u110 110),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),Z4552,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1813 u107 107),(R Z5283 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2690,Z6270,Z2690,Z2690⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z3651,Z7444,(R (R Z275 u66 66) u78 78)⟩,⟨Z1143,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1143,Z1143⟩,⟨Z1973,(R (R Z5510 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u117 Z2784 117),Z6538,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z517,Z3830,(R Z7674 u110 110),Z517⟩,⟨Z1316,(R (R Z4912 u79 79) u107 107),Z1316,Z1316⟩,⟨(R u121 Z2128 121),(R (R Z5645 u32 32) u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2937 121),(R Z6789 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z759,(R (R Z4140 u32 32) u96 96),Z759,Z759⟩,⟨Z1509,Z5084,Z1509,Z1509⟩,⟨(R u111 (R (R Z2453 u79 79) u107 107) 111),Z5856,(R u111 (R (R Z2453 u79 79) u107 107) 111),(R u111 (R (R Z2453 u79 79) u107 107) 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6970 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3501,(R (R Z7286 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),Z4704,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),(R (R Z5345 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2713,Z6330,Z2713,Z2713⟩⟩,⟨⟨(R Z329 u79 79),Z3696,(R Z7475 u110 110),(R Z329 u79 79)⟩,⟨Z1172,(R Z4838 u78 78),Z1172,Z1172⟩,⟨(R u111 Z2014 111),Z5571,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2821 53),Z6622,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z3875,(R Z7737 u110 110),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1363,(R Z4972 u79 79),Z1363,Z1363⟩,⟨(R Z2215 u47 47),Z5681,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2973 121),Z6842,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4324 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5126 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5986,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3183,(R (R Z7015 u64 64) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3550,(R (R Z7342 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1088,(R (R Z4753 u78 78) u91 91),Z1088,Z1088⟩,⟨(R u53 Z1891 53),(R Z5424 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2735 53),Z6406,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3739,(R Z7548 u110 110),(R u68 Z365 68)⟩,⟨Z1212,(R (R Z4870 u78 78) u107 107),Z1212,Z1212⟩,⟨Z2046,(R (R Z5604 u32 32) u96 96),Z2046,Z2046⟩,⟨(R Z2883 u64 64),(R (R Z6688 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3958,(R Z7783 u110 110),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z4996 u79 79),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2293 u107 107),(R Z5721 u107 107),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨(R u57 Z3011 57),(R (R (R Z6880 u64 64) u110 110) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z899,(R (R (R Z4436 u32 32) u96 96) u107 107),Z899,Z899⟩,⟨(R (R Z1603 u79 79) u96 96),Z5192,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2608,Z6054,Z2608,Z2608⟩,⟨Z3319,(R Z7184 u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3593,(R Z7393 u110 110),(R u65 Z212 65)⟩,⟨Z1116,(R Z4785 u78 78),Z1116,Z1116⟩,⟨Z1944,(R Z5449 u91 91),Z1944,Z1944⟩,⟨(R u117 Z2752 117),Z6474,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3786,(R (R Z7617 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u57 Z1253 57),(R Z4889 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2071,(R (R Z5629 u32 32) u96 96),Z2071,Z2071⟩,⟨(R u57 Z2917 57),Z6755,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z678 u10 10),(R Z4056 u79 79),(R (R Z7826 u64 64) u128 128),(R Z678 u10 10)⟩,⟨Z1478,(R Z5041 u79 79),Z1478,Z1478⟩,⟨Z2357,(R Z5808 u107 107),Z2357,Z2357⟩,⟨(R Z3077 u64 64),Z6925,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z956,(R (R Z4464 u32 32) u96 96),Z956,Z956⟩,⟨(R Z1738 u42 42),(R (R Z5242 u32 32) u96 96),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2661,Z6206,Z2661,Z2661⟩,⟨Z3376,Z7221,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3385,Z7229,(R u1 Z7 1)⟩,⟨(R Z969 u91 91),(R Z4480 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1750,Z5247,Z1750,Z1750⟩,⟨Z2668,(R (R Z6230 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z225,Z3603,(R (R Z7410 u64 64) u128 128),Z225⟩,⟨Z1123,(R Z4795 u78 78),Z1123,Z1123⟩,⟨Z1949,(R (R Z5478 u91 91) u107 107),Z1949,Z1949⟩,⟨(R u53 Z2757 53),(R (R Z6491 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u74 Z469 74),Z3799,(R (R (R Z7629 u64 64) u110 110) u128 128),(R u74 Z469 74)⟩,⟨(R u121 Z1279 121),(R Z4895 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,(R (R Z5634 u32 32) u96 96),Z2078,Z2078⟩,⟨(R u57 Z2926 57),Z6768,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z711,(R (R (R Z4071 u32 32) u79 79) u96 96),(R (R Z7836 u64 64) u128 128),Z711⟩,⟨Z1487,(R Z5048 u79 79),Z1487,Z1487⟩,⟨Z2368,Z5821,Z2368,Z2368⟩,⟨Z3093,Z6934,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3469,(R Z7261 u110 110),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z4608 u107 107),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,Z5296,Z1818,Z1818⟩,⟨Z2697,(R (R Z6292 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨Z281,Z3679,Z7455,Z281⟩,⟨Z1155,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1155,Z1155⟩,⟨Z1984,(R (R Z5516 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u117 Z2789 117),Z6562,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z546,Z3854,(R (R Z7687 u64 64) u128 128),Z546⟩,⟨(R u74 Z1326 74),(R Z4933 u79 79),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u106 (R u74 Z2177 74) 106),(R (R Z5650 u32 32) u96 96),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u121 Z2942 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4203 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1520,Z5111,Z1520,Z1520⟩,⟨Z2472,Z5865,Z2472,Z2472⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6988 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3530,Z7296,(R u4 Z149 4)⟩,⟨(R u117 Z1059 117),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),(R (R Z5350 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2718,Z6350,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z335 4),Z3724,(R Z7484 u110 110),(R u4 Z335 4)⟩,⟨Z1178,(R Z4845 u78 78),Z1178,Z1178⟩,⟨Z2026,(R (R Z5590 u32 32) u96 96),Z2026,Z2026⟩,⟨(R u117 Z2836 117),Z6646,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3880,(R (R Z7753 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1396,(R (R (R Z4983 u32 32) u79 79) u96 96),Z1396,Z1396⟩,⟨Z2252,Z5691,Z2252,Z2252⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z6855 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z859,(R Z4352 u91 91),Z859,Z859⟩,⟨Z1567,Z5133,Z1567,Z1567⟩,⟨Z2560,Z6010,Z2560,Z2560⟩,⟨Z3211,(R (R Z7030 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3574,Z7356,(R u68 (R Z174 u66 66) 68)⟩,⟨Z1100,(R Z4764 u78 78),Z1100,Z1100⟩,⟨(R u117 Z1909 117),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2740 117),Z6422,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3759,(R Z7574 u110 110),(R u68 Z373 68)⟩,⟨(R Z1229 u96 96),(R (R Z4875 u78 78) u107 107),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2058,(R (R (R Z5618 u32 32) u96 96) u107 107),Z2058,Z2058⟩,⟨Z2898,(R (R Z6710 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z655,(R Z4004 u78 78),(R (R (R Z7793 u64 64) u110 110) u128 128),Z655⟩,⟨(R Z1446 u96 96),(R Z5001 u79 79),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2318 u47 47),Z5733,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u121 Z3026 121),Z6906,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z913 u66 66),(R (R Z4443 u32 32) u96 96),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u65 Z1689 65),(R Z5214 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6082,Z2634,Z2634⟩,⟨Z3339,Z7191,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3427,Z7239,(R u1 Z13 1)⟩,⟨(R u4 Z978 4),Z4496,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,Z5253,Z1765,Z1765⟩,⟨Z2675,Z6242,Z2675,Z2675⟩⟩,⟨⟨Z250,Z3633,Z7425,Z250⟩,⟨Z1127,(R (R Z4801 u78 78) u91 91),Z1127,Z1127⟩,⟨Z1957,(R Z5493 u91 91),Z1957,Z1957⟩,⟨(R u53 Z2761 53),Z6510,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),Z3808,(R (R Z7651 u64 64) u128 128),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨Z1299,(R Z4900 u78 78),Z1299,Z1299⟩,⟨Z2082,(R (R Z5638 u32 32) u96 96),Z2082,Z2082⟩,⟨(R u121 Z2930 121),(R Z6775 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z719,(R (R Z4088 u79 79) u107 107),(R Z7844 u110 110),Z719⟩,⟨Z1498,(R Z5053 u79 79),Z1498,Z1498⟩,⟨(R u111 Z2435 111),Z5839,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R Z3100 u128 128),Z6939,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3475,(R (R Z7271 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),Z4632,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2703,Z6306,Z2703,Z2703⟩⟩,⟨⟨Z302,Z3684,(R (R Z7460 u64 64) u128 128),Z302⟩,⟨Z1160,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1160,Z1160⟩,⟨(R u111 Z2005 111),(R (R Z5520 u32 32) u96 96),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2808 53),(R (R Z6567 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3861,(R Z7701 u110 110),(R u4 Z563 4)⟩,⟨Z1336,(R (R Z4954 u79 79) u91 91),Z1336,Z1336⟩,⟨Z2191,Z5655,Z2191,Z2191⟩,⟨Z2946,Z6821,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4252,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1535,(R (R Z5119 u32 32) u96 96),Z1535,Z1535⟩,⟨(R (R Z2479 u47 47) u64 64),Z5954,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3176,(R Z6997 u110 110),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3539,Z7301,(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R (R Z4743 u78 78) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),Z5393,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z6374,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3729,(R Z7508 u110 110),(R u4 Z345 4)⟩,⟨Z1182,(R Z4851 u78 78),Z1182,Z1182⟩,⟨Z2033,(R (R Z5594 u32 32) u96 96),Z2033,Z2033⟩,⟨(R u117 Z2846 117),(R Z6658 u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z609,Z3884,(R (R Z7762 u64 64) u128 128),Z609⟩,⟨Z1404,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1404,Z1404⟩,⟨(R Z2268 u42 42),Z5695,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6865 u110 110),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z877,(R (R Z4369 u32 32) u96 96),Z877,Z877⟩,⟨Z1571,Z5144,Z1571,Z1571⟩,⟨Z2582,(R (R Z6026 u64 64) u128 128),Z2582,Z2582⟩,⟨(R (R Z3235 u47 47) u64 64),Z7173,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3581,Z7364,(R u1 Z181 1)⟩,⟨Z1104,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1104,Z1104⟩,⟨(R u117 Z1917 117),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2744 117),Z6442,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z384,Z3775,(R (R Z7587 u64 64) u128 128),Z384⟩,⟨(R Z1234 u96 96),(R Z4880 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2062,(R (R (R Z5622 u32 32) u96 96) u107 107),Z2062,Z2062⟩,⟨(R Z2907 u128 128),Z6721,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z666,(R Z4027 u78 78),(R Z7804 u110 110),Z666⟩,⟨Z1470,(R (R Z5025 u79 79) u107 107),Z1470,Z1470⟩,⟨(R u111 Z2334 111),Z5749,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3052,Z6911,Z3052,Z3052⟩⟩,⟨⟨Z917,(R (R Z4449 u32 32) u96 96),Z917,Z917⟩,⟨(R u65 Z1703 65),(R (R Z5222 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,(R (R Z6100 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3353,Z7196,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R (R Z7247 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z4520 u107 107),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1788,Z5262,Z1788,Z1788⟩,⟨Z2681,Z6258,Z2681,Z2681⟩⟩,⟨⟨Z258,Z3641,Z7434,Z258⟩,⟨Z1134,(R (R Z4810 u78 78) u91 91),Z1134,Z1134⟩,⟨Z1969,(R Z5507 u91 91),Z1969,Z1969⟩,⟨(R u117 Z2781 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z512,Z3827,(R Z7663 u110 110),Z512⟩,⟨(R Z1313 u10 10),(R (R (R Z4908 u32 32) u79 79) u96 96),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5642 u32 32) u96 96),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2934 121),Z6782,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z730 u47 47),(R Z4108 u79 79),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1506,Z5062,Z1506,Z1506⟩,⟨(R u111 (R (R Z2450 u79 79) u107 107) 111),Z5849,(R u111 (R (R Z2450 u79 79) u107 107) 111),(R u111 (R (R Z2450 u79 79) u107 107) 111)⟩,⟨(R Z3104 u128 128),(R (R Z6945 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3496,(R Z7279 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1030 53),Z4676,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1836 4),(R (R Z5341 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2707,Z6318,Z2707,Z2707⟩⟩,⟨⟨Z317,Z3691,Z7468,Z317⟩,⟨Z1164,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1164,Z1164⟩,⟨(R u111 Z2011 111),(R Z5555 u107 107),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2818 53),(R (R Z6598 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3868,(R (R Z7722 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1349,(R (R Z4961 u79 79) u91 91),Z1349,Z1349⟩,⟨Z2204,(R Z5675 u107 107),Z2204,Z2204⟩,⟨(R u57 Z2951 57),(R Z6835 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4309,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5123 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2498,Z5974,Z2498,Z2498⟩,⟨(R Z3180 u64 64),(R Z7005 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3546,(R (R Z7319 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1078,(R (R Z4748 u78 78) u79 79),Z1078,Z1078⟩,⟨(R u53 Z1879 53),Z5413,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),Z6394,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3735,(R (R Z7530 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R Z1208 u32 32),(R Z4855 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2042,(R (R (R Z5599 u32 32) u96 96) u107 107),Z2042,Z2042⟩,⟨Z2878,(R Z6674 u110 110),Z2878,Z2878⟩⟩,⟨⟨Z645,Z3930,(R Z7772 u110 110),Z645⟩,⟨(R Z1420 u32 32),(R Z4991 u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2282 106),Z5705,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3002 57),(R Z6874 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z888,(R (R Z4425 u32 32) u96 96),Z888,Z888⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5177,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2599,Z6042,Z2599,Z2599⟩,⟨(R u111 Z3257 111),Z7179,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3586,(R (R Z7382 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1113,(R Z4779 u78 78),Z1113,Z1113⟩,⟨Z1937,(R Z5443 u91 91),Z1937,Z1937⟩,⟨(R u117 Z2749 117),Z6454,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3782,(R Z7601 u110 110),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u57 Z1244 57),(R Z4885 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2067,(R (R Z5626 u32 32) u96 96),Z2067,Z2067⟩,⟨(R Z2911 u128 128),Z6748,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z675 u10 10),(R Z4039 u78 78),(R (R Z7822 u64 64) u128 128),(R Z675 u10 10)⟩,⟨Z1474,(R Z5034 u79 79),Z1474,Z1474⟩,⟨Z2351,(R Z5802 u107 107),Z2351,Z2351⟩,⟨(R Z3074 u64 64),Z6921,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z940,(R (R Z4457 u32 32) u96 96),Z940,Z940⟩,⟨Z1724,(R (R Z5239 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2649,Z6182,Z2649,Z2649⟩,⟨Z3372,Z7206,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,(R (R Z7256 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z4592 u107 107),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1814,Z5288,Z1814,Z1814⟩,⟨Z2693,Z6274,Z2693,Z2693⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z3671,Z7447,(R (R Z276 u66 66) u78 78)⟩,⟨Z1146,(R Z4814 u78 78),Z1146,Z1146⟩,⟨(R Z1974 u110 110),(R (R (R Z5512 u32 32) u96 96) u107 107),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2785 117),Z6544,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3833,(R (R Z7677 u64 64) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨(R u74 Z1317 74),(R Z4916 u79 79),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u106 Z2164 106),(R (R Z5646 u32 32) u96 96),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2938 121),Z6791,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z760,Z4144,Z760,Z760⟩,⟨Z1510,Z5087,Z1510,Z1510⟩,⟨Z2454,Z5859,Z2454,Z2454⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6973,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3503,(R Z7288 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1044,Z4708,Z1044,Z1044⟩,⟨(R u68 Z1851 68),(R (R Z5346 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2714,(R Z6334 u110 110),Z2714,Z2714⟩⟩,⟨⟨Z330,Z3718,Z7477,Z330⟩,⟨Z1174,(R Z4841 u78 78),Z1174,Z1174⟩,⟨(R u111 Z2018 111),Z5575,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2822 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),Z3876,(R (R Z7740 u64 64) u128 128),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1364,(R Z4975 u79 79),Z1364,Z1364⟩,⟨Z2242,Z5685,Z2242,Z2242⟩,⟨(R u121 Z2974 121),(R Z6844 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4328 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1553,Z5127,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5990,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7021 u64 64) u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3563,(R Z7349 u110 110),(R u68 Z170 68)⟩,⟨Z1090,(R Z4754 u78 78),Z1090,Z1090⟩,⟨(R u117 Z1900 117),(R Z5429 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2736 53),Z6410,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3741,(R (R Z7551 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1215,(R (R Z4871 u78 78) u107 107),Z1215,Z1215⟩,⟨Z2050,(R (R Z5605 u32 32) u96 96),Z2050,Z2050⟩,⟨Z2891,(R Z6694 u110 110),Z2891,Z2891⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z3992 u78 78) u91 91),(R (R Z7786 u64 64) u128 128),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z4997 u79 79),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2295,(R Z5723 u107 107),Z2295,Z2295⟩,⟨(R u57 Z3012 57),(R (R Z6883 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z901,(R (R Z4437 u32 32) u96 96),Z901,Z901⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z5195 u32 32) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2610,Z6058,Z2610,Z2610⟩,⟨Z3321,Z7186,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3594,(R (R (R Z7394 u64 64) u110 110) u128 128),(R u65 Z213 65)⟩,⟨Z1117,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1117,Z1117⟩,⟨Z1945,(R Z5452 u91 91),Z1945,Z1945⟩,⟨Z2753,(R Z6478 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z427 65),Z3787,(R (R Z7622 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u57 Z1254 57),(R Z4890 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2072,(R (R Z5630 u32 32) u96 96),Z2072,Z2072⟩,⟨(R u57 Z2918 57),Z6756,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z706,(R Z4060 u79 79),(R (R (R Z7829 u64 64) u110 110) u128 128),Z706⟩,⟨Z1479,(R Z5042 u79 79),Z1479,Z1479⟩,⟨Z2358,(R Z5811 u107 107),Z2358,Z2358⟩,⟨Z3086,Z6926,Z3086,Z3086⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4465 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u106 Z1743 106),(R (R Z5243 u32 32) u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2662,Z6210,Z2662,Z2662⟩,⟨Z3378,(R Z7223 u110 110),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38051 ok38051)
