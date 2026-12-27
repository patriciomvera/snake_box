import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s40145 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3440987) (lf 7969786154746709934100) (lf 548875)) (node (lf 12550758563) (lf 17046945918) (lf 12550758563) (lf 12550758563)) (node (lf 12249124496039062568972) (lf 119853210615862) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389500973) (lf 1144040757645852768) (lf 8389500973) (lf 8389500973))) (node (node (lf 1216014783430647818) (lf 1294469) (lf 6936768493214165762080) (lf 1216014783430647818)) (node (lf 97318323159184) (lf 117659287601196) (lf 97318323159184) (lf 97318323159184)) (node (lf 14295802005) (lf 119860458373196) (lf 14295802005) (lf 14295802005)) (node (lf 8389566565) (lf 1022424877619511318) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671579283) (lf 12483338298) (lf 8191246178216592326704) (lf 10671579283)) (node (lf 12416614568) (lf 7822338317239982850094) (lf 12416614568) (lf 12416614568)) (node (lf 1794261) (lf 8043708269816829296716) (lf 1794261) (lf 1794261)) (node (lf 2089211) (lf 1022424880169648188) (lf 2089211) (lf 2089211))) (node (node (lf 87650737709102135901454371) (lf 1026937272199315540) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161633475) (lf 9150539922645040398388) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 9298185947122674466894) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195163) (lf 7010609501709550452748) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3408231) (lf 1153040261795479572) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 1135023664934125652) (lf 97318390243469) (lf 97318390243469)) (node (lf 999912930287337614) (lf 1144052852273938486) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449927727) (lf 1022405085738827788) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715087) (lf 94566926385196) (lf 8560145022098342395936) (lf 10805715087)) (node (lf 31339638579237) (lf 9298077842039919706156) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610110882003) (lf 138552290541646) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023543) (lf 1130500274231050272) (lf 2023543) (lf 2023543))) (node (node (lf 1319067) (lf 14362386518) (lf 1153049060304551992) (lf 1319067)) (node (lf 105015911276699) (lf 9150566940944269787182) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909938767) (lf 963882477960216652) (lf 52232909938767) (lf 52232909938767)) (node (lf 69826975227999) (lf 140752723673156) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 125905692565667) (lf 119855693824090) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 9150611980239078457396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608659657) (lf 1117009263874277460) (lf 128108608659657) (lf 128108608659657)) (node (lf 3440943) (lf 1153002877996924942) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646737) (lf 3482023) (lf 6936804516513626652694) (lf 1646737)) (node (lf 34637770711055) (lf 1035953269224816740) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430150867) (lf 918836586081779770) (lf 14430150867) (lf 14430150867)) (node (lf 958563) (lf 1022424877082640398) (lf 958563) (lf 958563))) (node (node (lf 14161240211) (lf 1035923580867362862) (lf 7969840206738331500580) (lf 14161240211)) (node (lf 99517816152213) (lf 94565516967980) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 136353804124246) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 1022421580024102948) (lf 16577781975) (lf 16577781975))) (node (node (lf 1548429) (lf 17046741118) (lf 1153040265150922822) (lf 1548429)) (node (lf 12685107381) (lf 8043618184630142189620) (lf 12685107381) (lf 12685107381)) (node (lf 1144036915530088606) (lf 8486529206778466173004) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445881521099197104318) (lf 5682263784414951669772) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 96218610196643) (lf 126452897808486) (lf 96218610196643) (lf 96218610196643)) (node (lf 127008023109831) (lf 14630469686) (lf 127008023109831) (lf 127008023109831)) (node (lf 909411) (lf 9371927891819419615318) (lf 909411) (lf 909411)) (node (lf 3440955) (lf 7305766415188206534670) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7453250302387237781643) (lf 3375485) (lf 8560117997202043240474) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 7600869300864496861228) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544182333624451366932) (lf 8412697184591615311930) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056439) (lf 1022421578950361108) (lf 2056439) (lf 2056439))) (node (node (lf 963857191810515078) (lf 1144013270325116980) (lf 1153040263003439142) (lf 963857191810515078)) (node (lf 34638441930791) (lf 95665028251694) (lf 34638441930791) (lf 34638441930791)) (node (lf 1794139) (lf 126459138850916) (lf 1794139) (lf 1794139)) (node (lf 136905641107641) (lf 1022435874480783408) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 122608365592731) (lf 1144026464598868044) (lf 122608365592731) (lf 122608365592731)) (node (lf 105015911243935) (lf 7896125296833490157620) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731139018789) (lf 9298113889528636407886) (lf 57731139018789) (lf 57731139018789)) (node (lf 3383707) (lf 6789122472035066576908) (lf 3383707) (lf 3383707))) (node (node (lf 12416589993) (lf 112160789856310) (lf 12416589993) (lf 12416589993)) (node (lf 6107521091) (lf 963883575726948406) (lf 6107521091) (lf 6107521091)) (node (lf 1958059) (lf 1135026961187078234) (lf 1958059) (lf 1958059)) (node (lf 3457357) (lf 6789122476433113088020) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 8560117993903508357140) (lf 1335429)) (node (lf 33538393350187) (lf 1026932875830526028) (lf 33538393350187) (lf 33538393350187)) (node (lf 1062962225558880396) (lf 1135026961187029046) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676909) (lf 1135043453861691488) (lf 15906676909) (lf 15906676909))) (node (node (lf 113810124972175) (lf 113260301967438) (lf 8560081971703559094304) (lf 113810124972175)) (node (lf 3557187619) (lf 126455380754476) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 13691125836) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 1044959918186889238) (lf 7852564533) (lf 7852564533))) (node (node (lf 12550627475) (lf 963872583764852794) (lf 1153043562209460272) (lf 12550627475)) (node (lf 136351858458792) (lf 8043708253324154880046) (lf 136351858458792) (lf 136351858458792)) (node (lf 16980287693) (lf 927853680941187148) (lf 16980287693) (lf 16980287693)) (node (lf 1711436586065756268) (lf 140750105632828) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11476983971) (lf 116557293158484) (lf 11476983971) (lf 11476983971)) (node (lf 1459212463857246274) (lf 963869283820683316) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 131407143297191) (lf 1117005965339525198) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359011) (lf 1153024868095590412) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1613957) (lf 3539303) (lf 6493974572352735019030) (lf 1613957)) (node (lf 130304007577741) (lf 117658348290134) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092016033906830) (lf 117660227125306) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 1022421578413490188) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 95666437537838) (lf 1153043561135718432) (lf 11879587985)) (node (lf 29140480991253) (lf 9371873825534146887724) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653084887) (lf 14227865684) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147447) (lf 1022421579755667488) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684845197) (lf 1089632) (lf 1153040264479834172) (lf 12684845197)) (node (lf 9224227824150619963546) (lf 95665028595758) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245099727) (lf 981896875395989580) (lf 122610245099727) (lf 122610245099727)) (node (lf 14093884496544365527102) (lf 140750776721478) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125906229469349) (lf 125353251864672) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 1116991671688364084) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 9150611997831264501844) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309873) (lf 7305631307199385174030) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1006739467) (lf 3473779) (lf 1153024868766679062) (lf 1006739467)) (node (lf 105015240155307) (lf 136350046027888) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698602707) (lf 927843784262795322) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 140747018625038) (lf 974947) (lf 974947))) (node (node (lf 1243039680132456466) (lf 98964972421172) (lf 1153049058962374692) (lf 1243039680132456466)) (node (lf 134702591025317) (lf 9371972904725949218860) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288983) (lf 125358956118106) (lf 6510288983) (lf 6510288983)) (node (lf 13872496543863466164280) (lf 1022439172210409508) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122606352326811) (lf 954875280248963148) (lf 1153049062452035672) (lf 122606352326811)) (node (lf 16980091067) (lf 116560312827956) (lf 16980091067) (lf 16980091067)) (node (lf 6510338081) (lf 9371972922318135263308) (lf 6510338081) (lf 6510338081)) (node (lf 141304291885304) (lf 7969660049559096819724) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 783718705347707014) (lf 138547525812336) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466157489772093574) (lf 917558) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811083) (lf 1117010363385905238) (lf 811083) (lf 811083)) (node (lf 3277117) (lf 1153030365788028942) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1207006484530044938) (lf 3473789) (lf 1153029267081691162) (lf 1207006484530044938)) (node (lf 8781505959783715618958) (lf 9150395803058917769260) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564368595) (lf 9371927876426256826426) (lf 14564368595) (lf 14564368595)) (node (lf 2056419) (lf 1022439171136667668) (lf 2056419) (lf 2056419))) (node (node (lf 729111) (lf 1105974) (lf 7231952435987167510576) (lf 729111)) (node (lf 34638307680295) (lf 113261375242286) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765696389844703002698) (lf 139653278580836) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 136904835801273) (lf 1022420481854636088) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 122608365592719) (lf 113258623926350) (lf 122608365592719) (lf 122608365592719)) (node (lf 105015844126878) (lf 918833287546896436) (lf 105015844126878) (lf 105015844126878)) (node (lf 130307766132933) (lf 9150548944137946316878) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260685) (lf 7010501415318493364236) (lf 3260685) (lf 3260685))) (node (node (lf 1400875) (lf 102265185501242) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 1035941170838618166) (lf 14698520779) (lf 14698520779)) (node (lf 2056363) (lf 9371972930014716657754) (lf 2056363) (lf 2056363)) (node (lf 3342673) (lf 8560009907512451268628) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 8560136008302017871892) (lf 1335431)) (node (lf 33538124849165) (lf 981897979068366926) (lf 33538124849165) (lf 33538124849165)) (node (lf 6375989263) (lf 136347495694390) (lf 6375989263) (lf 6375989263)) (node (lf 1135037413527748780) (lf 9372081021903331885156) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 113811198697611) (lf 10604290160) (lf 7969822190140798730272) (lf 113811198697611)) (node (lf 12550840499) (lf 139649520484396) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 116562057658446) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114389) (lf 1022435873004388378) (lf 16712114389) (lf 16712114389))) (node (node (lf 102815008776339) (lf 1116994971095728186) (lf 8560136028093227171896) (lf 102815008776339)) (node (lf 33539064422427) (lf 927837188266770478) (lf 33539064422427) (lf 33539064422427)) (node (lf 138553096569036) (lf 8043735291414593568844) (lf 138553096569036) (lf 138553096569036)) (node (lf 14020088513050675347516) (lf 1022435875420307518) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351717) (lf 1026938371845161046) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 9150566944242804670516) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076843046387410583718) (lf 9372081009808703979598) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227943) (lf 5682263785514463297550) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1630343) (lf 3457387) (lf 1153009475603660822) (lf 1630343)) (node (lf 8707655931444491223180) (lf 1035947771666677850) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7584096333) (lf 126456320278586) (lf 7584096333) (lf 7584096333)) (node (lf 17114718383) (lf 1044959917515800588) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 918829990555516974) (lf 7969786163542802956324) (lf 10134659219)) (node (lf 33538661720085) (lf 8043744281021662281772) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 136353669906516) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 1022439171941974048) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684894357) (lf 15436128358) (lf 1153030369009254462) (lf 12684894357)) (node (lf 33539064504365) (lf 12080037940) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245034143) (lf 9150566957436944203852) (lf 122610245034143) (lf 122610245034143)) (node (lf 141304358887647) (lf 140751984681048) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8412526037914533249156) (lf 8926396512) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1468229559387799623) (lf 12482723894) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1049465172316979368) (lf 1117009263874408532) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473717) (lf 6936768483318561112078) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10403029131) (lf 3375481) (lf 8560262110191096102934) (lf 10403029131)) (node (lf 131403519221927) (lf 783720896786710572) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698569875) (lf 954865383100809274) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 1022401787740766228) (lf 811059) (lf 811059))) (node (node (lf 14295670933) (lf 918833288956182580) (lf 1153018272770555942) (lf 14295670933)) (node (lf 9002857885867424759972) (lf 9372080991117006307372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043093) (lf 138553095848026) (lf 136903762043093) (lf 136903762043093)) (node (lf 141303956299961) (lf 1022420480646676518) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 105014166282383) (lf 112159246516300) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980091053) (lf 125356405981236) (lf 16980091053) (lf 16980091053)) (node (lf 843875) (lf 1117004865827897420) (lf 843875) (lf 843875)) (node (lf 17249042680) (lf 6493929530858903093260) (lf 17249042680) (lf 17249042680))) (node (node (lf 1035923583015338118) (lf 1144052852877934716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012103) (lf 927853678659469366) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 1035945569556414550) (lf 1958125) (lf 1958125)) (node (lf 3547567) (lf 6493929535256949604372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11610988683) (lf 3383707) (lf 6789140497428692369440) (lf 11610988683)) (node (lf 167133284016174) (lf 94564442882092) (lf 167133284016174) (lf 167133284016174)) (node (lf 14295916693) (lf 1026922977138868282) (lf 14295916693) (lf 14295916693)) (node (lf 1859763) (lf 140754333892628) (lf 1859763) (lf 1859763))) (node (node (lf 466977) (lf 116557158711350) (lf 7231970450385677025328) (lf 466977)) (node (lf 93696104730989123407855638) (lf 11677728814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967070931) (lf 139653412798566) (lf 14967070931) (lf 14967070931)) (node (lf 9187586568371679461560) (lf 1022424879901212728) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8191210140627843104910) (lf 113258624057422) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139650795946142) (lf 927840485727911988) (lf 139650795946142) (lf 139650795946142)) (node (lf 9003074085041039229124) (lf 9371927887421373104206) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211535) (lf 6936768482219049484300) (lf 3211535) (lf 3211535))) (node (node (lf 3959808043) (lf 14362591318) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 116555749425206) (lf 13893197963) (lf 13893197963)) (node (lf 7584194661) (lf 9372081016405773746266) (lf 7584194661) (lf 7584194661)) (node (lf 3473749) (lf 6494001592850987663380) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597579) (lf 3424613) (lf 1153029266679037972) (lf 1597579)) (node (lf 103915728511147) (lf 963886879093735508) (lf 103915728511147) (lf 103915728511147)) (node (lf 122609439694991) (lf 136347495825462) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584211023) (lf 1144050653250650224) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 11543830572) (lf 7010609512704666730528) (lf 7600842263877932630150)) (node (lf 12550824083) (lf 8412634126500250615852) (lf 12550824083) (lf 12550824083)) (node (lf 103366625961301253300994070) (lf 125358150811726) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549813) (lf 1022408385615937568) (lf 16980549813) (lf 16980549813))) (node (node (lf 120409073901723) (lf 13825515598) (lf 1153030368606601272) (lf 120409073901723)) (node (lf 105016045559987) (lf 963865985285799982) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825498701915) (lf 9298113888429124780108) (lf 69825498701915) (lf 69825498701915)) (node (lf 16980549821) (lf 1022435875822960708) (lf 16980549821) (lf 16980549821))) (node (node (lf 1315106069726666786) (lf 1135024762768031830) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 125907840344261) (lf 1135006070466150452) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 9371909876321398472788) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457325) (lf 7231790287708884205582) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187973) (lf 3375473) (lf 6936768487716607623190) (lf 1187973)) (node (lf 1433647) (lf 126454441230432) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 139650460008506) (lf 1728595) (lf 1728595)) (node (lf 7584210993) (lf 1022401787338113038) (lf 7584210993) (lf 7584210993))) (node (node (lf 10403111059) (lf 981880385338818606) (lf 7231952429390097743908) (lf 10403111059)) (node (lf 103916265447603) (lf 981879284283686956) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061571222) (lf 14362083414) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 1022408385884373028) (lf 16712130791) (lf 16712130791))) (node (node (lf 1548449) (lf 16644087928) (lf 1153043563148984382) (lf 1548449)) (node (lf 1423171021246464044) (lf 98963563135028) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 140202699579551) (lf 112157703012428) (lf 140202699579551) (lf 140202699579551)) (node (lf 140203773386943) (lf 140752723886174) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 56628003266595) (lf 138547525812320) (lf 56628003266595) (lf 56628003266595)) (node (lf 127008023060679) (lf 13690830902) (lf 127008023060679) (lf 127008023060679)) (node (lf 909421) (lf 8486484176279750525014) (lf 909421) (lf 909421)) (node (lf 3473719) (lf 8191183109130111352846) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11476787339) (lf 3473785) (lf 6493974574551758274586) (lf 11476787339)) (node (lf 96218744414351) (lf 9297942734051098345516) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369429) (lf 8412679170193105797178) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056437) (lf 1022413882368851988) (lf 2056437) (lf 2056437))) (node (node (lf 118208171532435) (lf 1026919680147488820) (lf 1153024869840420902) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 810743597954924590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136354006221012) (lf 917600) (lf 136354006221012) (lf 136354006221012)) (node (lf 141303956283609) (lf 1022418282294476848) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 105014032031895) (lf 1117004866700378188) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216705591) (lf 138550545711156) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 954876377143345230) (lf 1892579) (lf 1892579)) (node (lf 3293443) (lf 7231817308207136849932) (lf 3293443) (lf 3293443))) (node (node (lf 15637749927) (lf 981880386882322478) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 1026932871938015286) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 9298276023513268551766) (lf 1941675) (lf 1941675)) (node (lf 3342661) (lf 1153003977911222292) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7527046280383705464964) (lf 3506559) (lf 1153011675298037792) (lf 7527046280383705464964)) (node (lf 797232803100295312) (lf 9371783753541599313964) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564368533) (lf 9298276008120105762874) (lf 14564368533) (lf 14564368533)) (node (lf 8389599349) (lf 1022418280549646358) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738707987) (lf 125353251864630) (lf 8560136023695180660784) (lf 50031738707987)) (node (lf 3825655861) (lf 136351119769646) (lf 3825655861) (lf 3825655861)) (node (lf 122610245066907) (lf 138555109113976) (lf 122610245066907) (lf 122610245066907)) (node (lf 1040507) (lf 1130531062167699512) (lf 1040507) (lf 1040507))) (node (node (lf 19328139297) (lf 1135020364855738446) (lf 19328139297) (lf 19328139297)) (node (lf 13624713411) (lf 8043735278220454035508) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 1117005965339394126) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178773) (lf 1153018271025725452) (lf 3178773) (lf 3178773))) (node (node (lf 11611234443) (lf 15436333158) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 1026938369496236086) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 1144039658134208608) (lf 8389501029) (lf 8389501029)) (node (lf 3424599) (lf 6789194534027151147028) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548883) (lf 3473755) (lf 1153018271562596372) (lf 548883)) (node (lf 12550758539) (lf 927853684028194892) (lf 12550758539) (lf 12550758539)) (node (lf 13758980237) (lf 1026940568519524406) (lf 13758980237) (lf 13758980237)) (node (lf 7315497005) (lf 136347495825504) (lf 7315497005) (lf 7315497005))) (node (node (lf 87420906365067) (lf 1294471) (lf 7231916398394055458848) (lf 87420906365067)) (node (lf 1466419) (lf 119858310889516) (lf 1466419) (lf 1466419)) (node (lf 16443416725) (lf 13690994764) (lf 16443416725) (lf 16443416725)) (node (lf 8389566549) (lf 1022425977131155478) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671579275) (lf 12483354682) (lf 1153030368069730352) (lf 10671579275)) (node (lf 16644513972) (lf 918829987938271278) (lf 16644513972) (lf 16644513972)) (node (lf 16980336845) (lf 927853679867445324) (lf 16980336845) (lf 16980336845)) (node (lf 2056411) (lf 1022435875286089788) (lf 2056411) (lf 2056411))) (node (node (lf 11208532131) (lf 1035944471454072916) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 9371900851529957670964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 9371972923417646891086) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277083) (lf 7231970430594467725324) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1155205) (lf 3424615) (lf 1153043560330412052) (lf 1155205)) (node (lf 130304007577765) (lf 981902377114878038) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071970524325265550) (lf 112162668904506) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523735119) (lf 1022407284762116108) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456911) (lf 94567060602924) (lf 1153025968949411872) (lf 11879456911)) (node (lf 31339638579221) (lf 9371864818334892130348) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748167) (lf 139651802185806) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523817079) (lf 828750299010629664) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094669) (lf 14362402902) (lf 7231979464182001549372) (lf 10403094669)) (node (lf 105015911211163) (lf 9298140893534214635566) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451415) (lf 9150548943038434689100) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902529118) (lf 1022435875957178438) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125906229436579) (lf 119855828041818) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670170696942895236) (lf 9371972909123995729972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608659625) (lf 1135023662652194900) (lf 128108608659625) (lf 128108608659625)) (node (lf 3457327) (lf 7231799294908138962958) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646761) (lf 3359091) (lf 8560117995003019984918) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 125354929684580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698586323) (lf 9150503897146556252218) (lf 14698586323) (lf 14698586323)) (node (lf 958547) (lf 1022425976594284558) (lf 958547) (lf 958547))) (node (node (lf 7748434236364146507923) (lf 95666572230702) (lf 8191201135623248773156) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 1135001672419639340) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348821) (lf 138552827412566) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 1022424878559035428) (lf 2039929) (lf 2039929))) (node (node (lf 846764701211852940) (lf 17046757502) (lf 1153043563685855302) (lf 846764701211852940)) (node (lf 139100906021045) (lf 837768494254080052) (lf 139100906021045) (lf 139100906021045)) (node (lf 1144036915530023070) (lf 1026932872743518284) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 9408965512754617893054) (lf 6493920523659648335884) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127004935774371) (lf 1117019160351539302) (lf 127004935774371) (lf 127004935774371)) (node (lf 7896134315035445444742) (lf 786486) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007727) (lf 1026938369496318038) (lf 1007727) (lf 1007727)) (node (lf 3473723) (lf 8191210130727875624974) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1155085) (lf 3391869) (lf 1153024869035114522) (lf 1155085)) (node (lf 8781505959783715651750) (lf 7822230229749414133804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308436063486623764) (lf 981886980865081402) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023651) (lf 1022424877485293588) (lf 2023651) (lf 2023651))) (node (node (lf 188437) (lf 1144013270459334708) (lf 1153043561538371622) (lf 188437)) (node (lf 34638441930775) (lf 102266258800686) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232909905947) (lf 15301738596) (lf 52232909905947) (lf 52232909905947)) (node (lf 141303956185305) (lf 1044959919931719728) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 105014031999119) (lf 963883578881130574) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866543) (lf 918833286473154612) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280644) (lf 8043744299713359953998) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178765) (lf 6936696424625011425292) (lf 3178765) (lf 3178765))) (node (node (lf 15637815465) (lf 119857371365430) (lf 15637815465) (lf 15637815465)) (node (lf 6107521035) (lf 981897974504865846) (lf 6107521035) (lf 6107521035)) (node (lf 1859787) (lf 1144034160576036954) (lf 1859787) (lf 1859787)) (node (lf 3490125) (lf 6936696429023057936404) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1153022669609173012) (lf 1597573)) (node (lf 33538393350181) (lf 1035940075085283404) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 125351037239350) (lf 1695823) (lf 1695823)) (node (lf 16980484301) (lf 1035953266137808996) (lf 16980484301) (lf 16980484301))) (node (node (lf 113811198713999) (lf 119857371717722) (lf 1153018272367902752) (lf 113811198713999)) (node (lf 3557187603) (lf 11543642156) (lf 3557187603) (lf 3557187603)) (node (lf 48934106587207) (lf 136353133035596) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852433461) (lf 140754333909014) (lf 7852433461) (lf 7852433461))) (node (node (lf 12550627467) (lf 102263507648570) (lf 1153049059767681072) (lf 12550627467)) (node (lf 1531963) (lf 927837187193028654) (lf 1531963) (lf 1531963)) (node (lf 1745101) (lf 9150512914241415659596) (lf 1745101) (lf 1745101)) (node (lf 14020088513050675347516) (lf 140752723607612) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013854883) (lf 981902375437156438) (lf 12013854883) (lf 12013854883)) (node (lf 1459221259950268482) (lf 9371909858729212428340) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 135805189808295) (lf 1135020364117442638) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522851) (lf 7231979437793722482700) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1171591) (lf 3359083) (lf 6789122477532624715798) (lf 1171591)) (node (lf 130303739076749) (lf 1117010365936238678) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510207053) (lf 119859250413626) (lf 6510207053) (lf 6510207053)) (node (lf 16040911055) (lf 1022424876948422668) (lf 16040911055) (lf 16040911055))) (node (node (lf 792721505079378060) (lf 11678031918) (lf 1153049058693939232) (lf 792721505079378060)) (node (lf 33538930286629) (lf 954857686519414828) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881943) (lf 125358553464916) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 1022424878290599968) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269901) (lf 1106016) (lf 1153043563014766652) (lf 1269901)) (node (lf 9224218816401005428890) (lf 1135002771931267118) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699612375) (lf 8412697194487219961932) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457101795695841518534718) (lf 999917871176597592) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125906229502117) (lf 125353386082400) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 1135006070466281524) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899561) (lf 1035944470044786772) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375413) (lf 1153009475066789902) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1812045835) (lf 3506547) (lf 1153025968278323222) (lf 1812045835)) (node (lf 97318524510351) (lf 138549069316208) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134467) (lf 8412643141396086767674) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 140752723230734) (lf 974931) (lf 974931))) (node (node (lf 12147925139) (lf 98965106638900) (lf 6936768496512700645414) (lf 12147925139)) (node (lf 134702591025301) (lf 1035922479812231212) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769429) (lf 126458467762266) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466033208) (lf 1044959919126413348) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88521357582479) (lf 963882479369502796) (lf 1153049062854688862) (lf 88521357582479)) (node (lf 12685058221) (lf 117659824472116) (lf 12685058221) (lf 12685058221)) (node (lf 6510288929) (lf 1035940071998275660) (lf 6510288929) (lf 6510288929)) (node (lf 141304291885304) (lf 8191020978444014092300) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 8486285992611741450374) (lf 139646903238768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 16643981366) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811051) (lf 1135024762163822678) (lf 811051) (lf 811051)) (node (lf 3309885) (lf 1153043559927758862) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1207006484530044938) (lf 3506557) (lf 1153043560733065242) (lf 1207006484530044938)) (node (lf 8781505959233624260750) (lf 837764092583657516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530437) (lf 102262098362426) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056403) (lf 1044959918052671508) (lf 2056403) (lf 2056403))) (node (node (lf 270357) (lf 112159112134710) (lf 8560118009296671146032) (lf 270357)) (node (lf 34638307680279) (lf 116559910174766) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765696389844703002650) (lf 15435956326) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445854497302812360920) (lf 855785090914435128) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7010483411371519295630) (lf 113258758144078) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139650796044462) (lf 9150503893848021368884) (lf 139650796044462) (lf 139650796044462)) (node (lf 130307766132901) (lf 9371909873022863589454) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293453) (lf 7969732107153134878732) (lf 3293453) (lf 3293453))) (node (node (lf 3154485291) (lf 13691502668) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 113257214492726) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 1135026961187209306) (lf 1663147) (lf 1663147)) (node (lf 3375445) (lf 1153009475469443092) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1153024868632461332) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 113260301647950) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232104501263) (lf 138546787385398) (lf 52232104501263) (lf 52232104501263)) (node (lf 1957999) (lf 1135033558256975974) (lf 1957999) (lf 1957999))) (node (node (lf 113811198828687) (lf 10604306544) (lf 8191183119025716002848) (lf 113811198828687)) (node (lf 12148170915) (lf 7600977387255553949740) (lf 12148170915) (lf 12148170915)) (node (lf 47834326425623) (lf 117661569302606) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114357) (lf 1044959918455324698) (lf 16712114357) (lf 16712114357))) (node (node (lf 120407194820755) (lf 1144016568994218042) (lf 1153024871048380472) (lf 120407194820755)) (node (lf 94905178124558541550665770) (lf 9298086850338686091310) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 954875277631717452) (lf 1826911) (lf 1826911)) (node (lf 17249050869) (lf 1044959920871243838) (lf 17249050869) (lf 17249050869))) (node (node (lf 55528894275619) (lf 117656670568534) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 9371927873127721943092) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 8043744303011894837332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326247) (lf 6493920524759159963662) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1187975) (lf 3506539) (lf 8560027923010472411158) (lf 1187975)) (node (lf 8707709976289488486540) (lf 119857371545690) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 184724396556364) (lf 12483166266) (lf 184724396556364) (lf 184724396556364)) (node (lf 16040714415) (lf 140752723214348) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403094675) (lf 927837189810274350) (lf 8191147092427720228900) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 963864884700430380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 138552693194836) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 1044959918857977888) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319061) (lf 15436144742) (lf 8191327250706466537534) (lf 1319061)) (node (lf 68723570860085) (lf 981883680853508148) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612319) (lf 9371927886321861476428) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358887615) (lf 140752723837016) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8412526040113556504708) (lf 9060614240) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 113812943986883) (lf 102261024309302) (lf 113812943986883) (lf 113812943986883)) (node (lf 9150634525732254580904) (lf 1144030862041284692) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359031) (lf 7305703364793423233038) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11476770955) (lf 3408249) (lf 1153040261929697302) (lf 11476770955)) (node (lf 105015240155279) (lf 6862972516317008347180) (lf 105015240155279) (lf 105015240155279)) (node (lf 8043744303020015894674) (lf 9371900854828492554298) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 679987) (lf 1022405086275698708) (lf 679987) (lf 679987))) (node (node (lf 954862087049461892) (lf 918833289090400308) (lf 6936804525309719674918) (lf 954862087049461892)) (node (lf 9002857885867424759956) (lf 98967723868206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136903762043081) (lf 139652607492186) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456473) (lf 1022421580158320678) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 122606352326799) (lf 1026932874152804428) (lf 122606352326799) (lf 122606352326799)) (node (lf 1135011022429913260) (lf 126455917625396) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 811075) (lf 1135019264605814860) (lf 811075) (lf 811075)) (node (lf 3162371) (lf 7969669056758351577100) (lf 3162371) (lf 3162371))) (node (node (lf 11342766245) (lf 11544018988) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 963882476215304246) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 1117010363386036310) (lf 1941731) (lf 1941731)) (node (lf 3195205) (lf 6789077440436839301140) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13758472331) (lf 3408255) (lf 6936714450018637217824) (lf 13758472331)) (node (lf 167133284016172) (lf 1144008871808253996) (lf 167133284016172) (lf 167133284016172)) (node (lf 117112149942421) (lf 9371972912422530613306) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 1022405086409916438) (lf 1728691) (lf 1728691))) (node (node (lf 729121) (lf 117656670355510) (lf 7305757426680649449520) (lf 729121)) (node (lf 93696104703966975552176150) (lf 125356003328046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14967070923) (lf 16643981424) (lf 14967070923) (lf 14967070923)) (node (lf 9445854497302006923448) (lf 972878681226281016) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8191210140627843072142) (lf 113258758275150) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1597507) (lf 8486430114392524308532) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 1026933971449806926) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244303) (lf 7010555458514021908492) (lf 3244303) (lf 3244303))) (node (node (lf 11745468587) (lf 14631026778) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 1117009263874179126) (lf 14698504387) (lf 14698504387)) (node (lf 8389533805) (lf 1035953265466703968) (lf 8389533805) (lf 8389533805)) (node (lf 3490133) (lf 6936723450620822208532) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335443) (lf 3457381) (lf 8191246162823429537812) (lf 1335443)) (node (lf 97318390292621) (lf 116558836531284) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609439662223) (lf 138546787516470) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584210991) (lf 1144052852273938544) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842271574581174406) (lf 918828890909671468) (lf 8560136014899087638560) (lf 7600842271574581174406)) (node (lf 837768498751226002) (lf 8486421102795223040044) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103367511432038939215151126) (lf 126457662455886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547861) (lf 792721501991600160) (lf 16443547861) (lf 16443547861))) (node (node (lf 8043618172539877081226) (lf 13825531982) (lf 8191327247407931654200) (lf 8043618172539877081226)) (node (lf 105016045559979) (lf 9298122879135705120814) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690001999) (lf 8043744298613848326220) (lf 53332690001999) (lf 53332690001999)) (node (lf 16980484285) (lf 1022439174357893188) (lf 16980484285) (lf 16980484285))) (node (node (lf 1315106070263537698) (lf 119855693693018) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 125908377215173) (lf 1144013269855109172) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642343) (lf 981901273442500692) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522861) (lf 7305577264003856629774) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384581) (lf 3408241) (lf 7231916392896497319958) (lf 1384581)) (node (lf 34637904994343) (lf 10604118112) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839167571) (lf 7600977394952135344186) (lf 5839167571) (lf 5839167571)) (node (lf 7584161841) (lf 1022405085873045518) (lf 7584161841) (lf 7584161841))) (node (node (lf 12013723795) (lf 95666437881902) (lf 7969822192339821985828) (lf 12013723795)) (node (lf 101716973740197) (lf 9298140892434703007788) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 125358687682646) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130775) (lf 1022413883442593828) (lf 16712130775) (lf 16712130775))) (node (node (lf 12684796045) (lf 16644104312) (lf 1153049060707205182) (lf 12684796045)) (node (lf 11658900734477227950124) (lf 102266661453876) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 140202699514015) (lf 1117004865827766348) (lf 140202699514015) (lf 140202699514015)) (node (lf 9445881521099734106334) (lf 140754334498910) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 56628540203047) (lf 139647037456480) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211393151171) (lf 13825065014) (lf 118211393151171) (lf 118211393151171)) (node (lf 893027) (lf 981902374027870294) (lf 893027) (lf 893027)) (node (lf 3522871) (lf 8560117990604973473806) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13624270987) (lf 3506553) (lf 1153009475872096282) (lf 13624270987)) (node (lf 105015105904783) (lf 9371729710346070769708) (lf 105015105904783) (lf 105015105904783)) (node (lf 46734814781461) (lf 963872582355566650) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007267) (lf 1022418280415428628) (lf 2007267) (lf 2007267))) (node (node (lf 86871553228934) (lf 1035926879402246196) (lf 8191210143922015158310) (lf 86871553228934)) (node (lf 34638441930803) (lf 11677384750) (lf 34638441930803) (lf 34638441930803)) (node (lf 1117012018962530504) (lf 16643981408) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 141303956283577) (lf 1022420481317765168) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 122606218076311) (lf 1117004866834595916) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823216705583) (lf 139650057355316) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 8486457150283939741774) (lf 1859779) (lf 1859779)) (node (lf 3416479) (lf 1153006176397639692) (lf 3416479) (lf 3416479))) (node (node (lf 11879653541) (lf 95668115734574) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 1117004865827602486) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 1026940568519573594) (lf 1958115) (lf 1958115)) (node (lf 3211591) (lf 1153006176934510612) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1171471) (lf 3539327) (lf 6789149504627947126816) (lf 1171471)) (node (lf 97318457409704) (lf 112161729380396) (lf 97318457409704) (lf 97318457409704)) (node (lf 134704738771141) (lf 113263388508236) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121131109) (lf 1022420479572934678) (lf 8121131109) (lf 8121131109))) (node (node (lf 50031738707979) (lf 8926396470) (lf 1153024870511509552) (lf 50031738707979)) (node (lf 66524279136309) (lf 138550143057966) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 139654620758136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007707) (lf 140752723574840) (lf 1007707) (lf 1007707))) (node (node (lf 10805829777) (lf 963886877416013908) (lf 10805829777) (lf 10805829777)) (node (lf 14161584323) (lf 954862083492184116) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1135020364117311566) (lf 1892455) (lf 1892455)) (node (lf 3227925) (lf 7231952416195958210572) (lf 3227925) (lf 3227925))) (node (node (lf 11745452195) (lf 1294448) (lf 11745452195) (lf 11745452195)) (node (lf 5167996997) (lf 1035945568885194806) (lf 5167996997) (lf 5167996997)) (node (lf 7315693645) (lf 126451354222688) (lf 7315693645) (lf 7315693645)) (node (lf 3490135) (lf 6936768486617095995412) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 1161964990027153418) (lf 3490139) (lf 6936804515414115024916) (lf 1161964990027153418)) (node (lf 6862972516324592599178) (lf 954875281792467020) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758931085) (lf 1035947767908483126) (lf 13758931085) (lf 13758931085)) (node (lf 16980484325) (lf 138546787516512) (lf 16980484325) (lf 16980484325))) (node (node (lf 96216999387275) (lf 112160790323276) (lf 7969786161343779700768) (lf 96216999387275)) (node (lf 3691421747) (lf 11543511084) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 125358016593996) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566517) (lf 1022435872735952918) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550660251) (lf 918836587491065914) (lf 8191327243009885143088) (lf 12550660251)) (node (lf 136351858458792) (lf 9371864819434403758126) (lf 136351858458792) (lf 136351858458792)) (node (lf 1794253) (lf 8412643151291691417676) (lf 1794253) (lf 1794253)) (node (lf 2056379) (lf 1022439173821022268) (lf 2056379) (lf 2056379))) (node (node (lf 11476967587) (lf 1035944471588290644) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 8043744285419708792884) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 1035941171509903438) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211553) (lf 7969840193544191967244) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1220741) (lf 3457383) (lf 1153049057888632852) (lf 1220741)) (node (lf 103915728511117) (lf 117658348159062) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071978770998050958) (lf 113262180548666) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8523735087) (lf 1022413881831981068) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715085) (lf 1144008872278605868) (lf 1153029267484344352) (lf 10805715085)) (node (lf 33538661834789) (lf 927836087681400876) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748119) (lf 117661971955796) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 1022418281220735008) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684845205) (lf 14630821978) (lf 1153029269363392572) (lf 12684845205)) (node (lf 9224227824150620029098) (lf 1026916379263762478) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451407) (lf 9298122895628379537484) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902529086) (lf 1022439174492110918) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99517413531813) (lf 1117012563281772634) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 1035926877858742324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915977) (lf 1144030862041153620) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522863) (lf 1153003977508569102) (lf 3522863) (lf 3522863)))) (node (node (node (lf 900812294115606660) (lf 3391859) (lf 1153022669743390742) (lf 900812294115606660)) (node (lf 91277957943850287122169870) (lf 1117018062517633124) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916739) (lf 9371864826031473524794) (lf 14295916739) (lf 14295916739)) (node (lf 958515) (lf 1022435872199081998) (lf 958515) (lf 958515))) (node (node (lf 1220629) (lf 1116988374025961518) (lf 8560136017098110894116) (lf 1220629)) (node (lf 103916265447573) (lf 1144008871808598060) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426882133) (lf 139652339056726) (lf 66526426882133) (lf 66526426882133)) (node (lf 66527500640313) (lf 1022425978070679588) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88521357615255) (lf 927853682350473292) (lf 1153049061244076102) (lf 88521357615255)) (node (lf 12685107373) (lf 112162266251316) (lf 12685107373) (lf 12685107373)) (node (lf 6510338137) (lf 9150611993433217990732) (lf 6510338137) (lf 6510338137)) (node (lf 141304359002361) (lf 6936642381429482881036) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 127005338443943) (lf 1135033558995271782) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486430125394151096454) (lf 15301640246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 1035945568885276758) (lf 909387) (lf 909387)) (node (lf 3506491) (lf 1153025967741452302) (lf 3506491) (lf 3506491)))) (node (node (node (lf 147337511018506) (lf 3416479) (lf 7231979445490303877146) (lf 147337511018506)) (node (lf 8781442908838841073806) (lf 810742497369554988) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308434414017740820) (lf 9150566947541339553850) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023635) (lf 1022425976996937748) (lf 2023635) (lf 2023635))) (node (node (lf 270359) (lf 102263507337270) (lf 1153049059096592422) (lf 270359)) (node (lf 65425170178103) (lf 837765194645454894) (lf 65425170178103) (lf 65425170178103)) (node (lf 52232909840411) (lf 136354743648356) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303956185273) (lf 140752723509296) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122606218043535) (lf 963883579015348302) (lf 122606218043535) (lf 122606218043535)) (node (lf 140200551866527) (lf 8412634130898297126964) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076773038304280612) (lf 963883576398102606) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195149) (lf 7010483400919983849484) (lf 3195149) (lf 3195149))) (node (node (lf 15637881001) (lf 12483543098) (lf 15637881001) (lf 15637881001)) (node (lf 13893214411) (lf 113256140750902) (lf 13893214411) (lf 13893214411)) (node (lf 1859755) (lf 8486529214475047567450) (lf 1859755) (lf 1859755)) (node (lf 3490127) (lf 7969714097152671875092) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 7010609506107596963860) (lf 1138823)) (node (lf 26941055082509) (lf 1117004868378099788) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 126450683084854) (lf 6375989319) (lf 6375989319)) (node (lf 16980484269) (lf 9371981942711529554020) (lf 16980484269) (lf 16980484269))) (node (node (lf 96217938911371) (lf 10604290144) (lf 6936804522011184791584) (lf 96217938911371)) (node (lf 3959873587) (lf 136350985551916) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 138552156323916) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980582645) (lf 1022405086678351898) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698111115) (lf 1026922978548154426) (lf 7010609525898806263864) (lf 14698111115)) (node (lf 34638710399003) (lf 8412643134799017001006) (lf 34638710399003) (lf 34638710399003)) (node (lf 2072789) (lf 9298086866831360507980) (lf 2072789) (lf 2072789)) (node (lf 1711436586065756220) (lf 140754334220348) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12013887651) (lf 117656670437462) (lf 12013887651) (lf 12013887651)) (node (lf 1459221260487196741) (lf 981883681256456244) (lf 1459221260487196741) (lf 1459221260487196741)) (node (lf 9076870068535266394310) (lf 1144027563506401358) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227941) (lf 1153043559793541132) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1237127) (lf 3391851) (lf 7969714098252183502870) (lf 1237127)) (node (lf 6936768500368374268044) (lf 1144031963700510806) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7583948877) (lf 12483035194) (lf 7583948877) (lf 7583948877)) (node (lf 16040911023) (lf 1022435872064864268) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 11678048302) (lf 6936768495413189017636) (lf 1204243)) (node (lf 33538930286613) (lf 9298113870836938735660) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 126458065109076) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 1022425977802244128) (lf 8523800663) (lf 8523800663))) (node (node (lf 1548443) (lf 15301910628) (lf 1153049060572987452) (lf 1548443)) (node (lf 9224227823600260169882) (lf 1144009971320225838) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245099679) (lf 8486484170782192386124) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358953183) (lf 1022439175700070488) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 6641602578041397330052) (lf 126452763508832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1468220762757849154) (lf 1144013269855240244) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1117020816129425608) (lf 9150621005030519259220) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391797) (lf 1153011674090078222) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1812062219) (lf 3539315) (lf 1153029266813255702) (lf 1812062219)) (node (lf 105015240155303) (lf 139648580960368) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 927843785336537146) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 140754333843470) (lf 974899) (lf 974899))) (node (node (lf 14295408787) (lf 12080685108) (lf 7969786164642314584102) (lf 14295408787)) (node (lf 103915996881045) (lf 9150620983040286703660) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288981) (lf 14630649946) (lf 6510288981) (lf 6510288981)) (node (lf 141303956300009) (lf 140752723410980) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 105014166282391) (lf 963882479503720524) (lf 105014166282391) (lf 105014166282391)) (node (lf 139100905971885) (lf 119858847760436) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457315872) (lf 9150621000632472748108) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 17249059068) (lf 8559955859918876213260) (lf 17249059068) (lf 17249059068))) (node (node (lf 1035920284480454790) (lf 139647037456496) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490512069) (lf 16912449590) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 1144031961552781398) (lf 614443) (lf 614443)) (node (lf 3309887) (lf 1153049057485979662) (lf 3309887) (lf 3309887)))) (node (node (node (lf 147339658756109) (lf 3539325) (lf 1153049058291286042) (lf 147339658756109)) (node (lf 1450033) (lf 11543167020) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 1135009369001033786) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056371) (lf 1130531059751780372) (lf 2056371) (lf 2056371))) (node (node (lf 466965) (lf 112159246352438) (lf 1153022671488221232) (lf 466965)) (node (lf 34638307581975) (lf 117659421818926) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844702937114) (lf 136354877866086) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445854497302812360888) (lf 1022421581366280248) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8191075032088930599054) (lf 1026933973664432206) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139650796044446) (lf 9298077846437966217268) (lf 139650796044446) (lf 139650796044446)) (node (lf 134705812644037) (lf 981897974907617358) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326221) (lf 8191093036038052151308) (lf 3326221) (lf 3326221))) (node (node (lf 3959791659) (lf 13825720398) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 963886874261880886) (lf 13893198019) (lf 13893198019)) (node (lf 9224444023323630321834) (lf 1144034160576168026) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3391829) (lf 8560027921910960783380) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204363) (lf 3375461) (lf 8560145015501272629268) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 1026933975342153806) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644899552838074382) (lf 139646433230902) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211047) (lf 9298276032309361573990) (lf 7584211047) (lf 7584211047))) (node (node (lf 6420178585566483398790) (lf 138549069406332) (lf 8560118000500578123808) (lf 6420178585566483398790)) (node (lf 12148170899) (lf 7896125292435443646508) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 119860592590926) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 140747823931418) (lf 16980549861) (lf 16980549861))) (node (node (lf 102815008776331) (lf 13691297868) (lf 8560145035292481929272) (lf 102815008776331)) (node (lf 94905178115550791936065562) (lf 7896161322331974303790) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690034775) (lf 8486457149184428113996) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304224719037) (lf 140750239850558) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 55528894341157) (lf 117656804786262) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 1035926877187604532) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 963886876006727764) (lf 1908841) (lf 1908841)) (node (lf 3391789) (lf 6936642382528994508814) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384583) (lf 3539307) (lf 1153012774138593302) (lf 1384583)) (node (lf 8707709974640019669132) (lf 1144034162723766362) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 184725470298188) (lf 136351925076026) (lf 184725470298188) (lf 184725470298188)) (node (lf 1144045712428351662) (lf 140754333827084) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12013707411) (lf 954858787574546478) (lf 8560081973902582349860) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 9371909854331165917228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 139652204838996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 140752723378208) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684894349) (lf 1089648) (lf 1153040264614051902) (lf 12684894349)) (node (lf 68723570860077) (lf 98962489393204) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579599) (lf 1026932871938179148) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304358756543) (lf 140754334449752) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8412526040113757855876) (lf 136348368306272) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007083520195) (lf 1026922976333217846) (lf 127007083520195) (lf 127007083520195)) (node (lf 1117020816129196200) (lf 981902372954128470) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3408183) (lf 8191147080333092323342) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13624254603) (lf 3424633) (lf 1153043560464629782) (lf 13624254603)) (node (lf 131404458762415) (lf 95669054717996) (lf 131404458762415) (lf 131404458762415)) (node (lf 1744981) (lf 8043744288718243676218) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 1022407285298987028) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 954862085975212084) (lf 8560118003799113007142) (lf 1237015)) (node (lf 9002839869819446395028) (lf 7600869301964008489006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762026697) (lf 15301640288) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905775456441) (lf 1022424878693253158) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 122608365609119) (lf 112159112429644) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564735) (lf 12080513076) (lf 1564735) (lf 1564735)) (node (lf 811043) (lf 1144026463994773580) (lf 811043) (lf 811043)) (node (lf 3227907) (lf 1153003977374351372) (lf 3227907) (lf 3227907))) (node (node (lf 11879653543) (lf 11678236718) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 981896874993221686) (lf 15638012101) (lf 15638012101)) (node (lf 2056429) (lf 1135024762163953750) (lf 2056429) (lf 2056429)) (node (lf 3227973) (lf 7969669061156398088212) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11611021453) (lf 3441023) (lf 7010501426313609642016) (lf 11611021453)) (node (lf 97318524526761) (lf 102266124582956) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564368581) (lf 1135009369001164858) (lf 14564368581) (lf 14564368581)) (node (lf 9224480056518695862450) (lf 1022408384944848918) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 729145) (lf 8926265398) (lf 7969840213335401267248) (lf 729145)) (node (lf 93696104730988573316399126) (lf 126455514972206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967070875) (lf 16912449648) (lf 14967070875) (lf 14967070875)) (node (lf 9445854496202495295672) (lf 1022435875017654328) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8191210140077751713934) (lf 1117005966212005966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4765294659) (lf 927840486801653812) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 1035941170838765646) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293455) (lf 7969786150348663422988) (lf 3293455) (lf 3293455))) (node (node (lf 11611234467) (lf 1294432) (lf 11611234467) (lf 11611234467)) (node (lf 14698504331) (lf 981902372551442486) (lf 14698504331) (lf 14698504331)) (node (lf 7584194637) (lf 125351842578528) (lf 7584194637) (lf 7584194637)) (node (lf 3359063) (lf 8560036929110215540756) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597587) (lf 3506533) (lf 1153030366190682132) (lf 1597587)) (node (lf 95119232770189) (lf 116558836662356) (lf 95119232770189) (lf 95119232770189)) (node (lf 131406606491791) (lf 139646433361974) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523735143) (lf 1022395190134030348) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600842271574514024582) (lf 94566926254124) (lf 1153024869437767712) (lf 7600842271574514024582)) (node (lf 1482805) (lf 918828889500385324) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 13825343566) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443547829) (lf 1022413883174158368) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805797005) (lf 14228168788) (lf 1153040264211398712) (lf 10805797005)) (node (lf 105016045559963) (lf 981880382721572910) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 8412679180088710447180) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872513900345131196) (lf 1044959921273897028) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99517145063587) (lf 119855827910746) (lf 99517145063587) (lf 99517145063587)) (node (lf 125908377247941) (lf 8486529193584326639668) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642341) (lf 981901274516242516) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359023) (lf 8191020979543525720078) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646725) (lf 3441009) (lf 7969786155846221561878) (lf 1646725)) (node (lf 26941189316623) (lf 136350046027872) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107603027) (lf 8043699252721969889338) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510992432) (lf 1022420479036063758) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161207443) (lf 95666572099630) (lf 8560118002699601379364) (lf 14161207443)) (node (lf 101716973740181) (lf 9371927868729675431980) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061472918) (lf 126458199326806) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 1022418281489170468) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220749) (lf 16912523388) (lf 1153043563551637572) (lf 1220749)) (node (lf 1423205656064065580) (lf 7527109350565335220276) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1144036915530088654) (lf 1135019264605683788) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 9445881521099734106302) (lf 140753059471464) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1324087980348203042) (lf 125353251962980) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 127007486173379) (lf 14227767350) (lf 127007486173379) (lf 127007486173379)) (node (lf 893003) (lf 9150566962934502342742) (lf 893003) (lf 893003)) (node (lf 3359035) (lf 1153022669206519822) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11476885643) (lf 3187075) (lf 6936768489915630878746) (lf 11476885643)) (node (lf 105015105872015) (lf 98967589650476) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972254741) (lf 9298122885732774887482) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007251) (lf 1022420479438716948) (lf 2007251) (lf 2007251))) (node (node (lf 117657878806662) (lf 98964972896308) (lf 1153025969352065062) (lf 117657878806662)) (node (lf 31339772796967) (lf 954858784151748654) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354006221000) (lf 16912449632) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905641238745) (lf 1130506872374657072) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 105014032031887) (lf 1135019265209892940) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216672815) (lf 7600977391653600460852) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859747) (lf 954876378217087054) (lf 1859747) (lf 1859747)) (node (lf 3514795) (lf 6051252709085342334988) (lf 3514795) (lf 3514795))) (node (node (lf 12416524453) (lf 12080889908) (lf 12416524453) (lf 12416524453)) (node (lf 6107537483) (lf 1144026463994478646) (lf 6107537483) (lf 6107537483)) (node (lf 2056431) (lf 1035947767908532314) (lf 2056431) (lf 2056431)) (node (lf 3227975) (lf 6051252713483388846100) (lf 3227975) (lf 3227975)))) (node (node (node (lf 148437156880394) (lf 95668115922990) (lf 7010510433512864399392) (lf 148437156880394)) (node (lf 97318457409680) (lf 113261241024556) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307415701) (lf 116561923440716) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121131093) (lf 1130506870629826582) (lf 8121131093) (lf 8121131093))) (node (node (lf 1270046982567772170) (lf 136348368306230) (lf 1153025970023153712) (lf 1270046982567772170)) (node (lf 8120639543) (lf 139649654702126) (lf 8120639543) (lf 8120639543)) (node (lf 14698586317) (lf 139654889193596) (lf 14698586317) (lf 14698586317)) (node (lf 1007675) (lf 140754334187576) (lf 1007675) (lf 1007675))) (node (node (lf 10805821584) (lf 963886877550231636) (lf 10805821584) (lf 10805821584)) (node (lf 13624729795) (lf 8412670159695316156468) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 1144027563506270286) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277077) (lf 8191183108030599725068) (lf 3277077) (lf 3277077))) (node (node (lf 12550791339) (lf 16644292728) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 117655261069366) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 1117019159478976608) (lf 7315693613) (lf 7315693613)) (node (lf 3359067) (lf 7010555462912068419604) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 1204357) (lf 3539291) (lf 7969822183543728963604) (lf 1204357)) (node (lf 1417261) (lf 112160790020172) (lf 1417261) (lf 1417261)) (node (lf 15906480269) (lf 119854284357686) (lf 15906480269) (lf 15906480269)) (node (lf 15906676941) (lf 139646433362016) (lf 15906676941) (lf 15906676941))) (node (node (lf 96217938927759) (lf 113260301951054) (lf 8191147090228696973344) (lf 96217938927759)) (node (lf 3959857203) (lf 125355869110316) (lf 3959857203) (lf 3959857203)) (node (lf 9002984002601856041108) (lf 126457528238156) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852564565) (lf 1022439171270885398) (lf 7852564565) (lf 7852564565))) (node (node (lf 14698143899) (lf 918836587625283642) (lf 1153040263674527792) (lf 14698143899)) (node (lf 16644513960) (lf 7822347324439237607470) (lf 16644513960) (lf 16644513960)) (node (lf 2072795) (lf 8486430127586663841868) (lf 2072795) (lf 2072795)) (node (lf 2072701) (lf 1044959920737026108) (lf 2072701) (lf 2072701))) (node (node (lf 12013838499) (lf 116557158940756) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 963869282746941492) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 9298194954321929224270) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244321) (lf 8191201122429109239820) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1351813) (lf 3506535) (lf 1153006177068728342) (lf 1351813)) (node (lf 130304812916909) (lf 1026938373388664918) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071978770998018190) (lf 116560715481146) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449731119) (lf 1022420478901846028) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456909) (lf 1144008872412823596) (lf 1153040262600785952) (lf 11879456909)) (node (lf 33538661834773) (lf 9298086849239174463532) (lf 33538661834773) (lf 33538661834773)) (node (lf 122610110881991) (lf 119860995244116) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147479) (lf 1022420480244023328) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269909) (lf 14630838362) (lf 1153030368875036732) (lf 1269909)) (node (lf 9224227824150620029082) (lf 1035923578652721198) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364418639) (lf 9371909871923351961676) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902398014) (lf 1044959921408114758) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125905692598437) (lf 1135026961791287386) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172896167501956) (lf 9150620987438333214772) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136904835915945) (lf 1026937270790029396) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211569) (lf 1153006176531857422) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1138699) (lf 3424627) (lf 8560136009401529499670) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 1117019162029260902) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14295916691) (lf 8043708259921224646714) (lf 14295916691) (lf 14295916691)) (node (lf 1007735) (lf 1022439170734014478) (lf 1007735) (lf 1007735))) (node (node (lf 5704687637) (lf 1135002772669693998) (lf 1153024869706203172) (lf 5704687637)) (node (lf 101716973625493) (lf 1026915280557473836) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 14630518874) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164312) (lf 1022435873675477028) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014166282395) (lf 927853682484691020) (lf 1153043564893814872) (lf 105014166282395)) (node (lf 139100906021037) (lf 113261777895476) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690018337) (lf 9298185946023162839116) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304291885304) (lf 7010429357724455305228) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 127005338427555) (lf 138547391594608) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466154191170060422) (lf 15435874358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 117655261151318) (lf 909355) (lf 909355)) (node (lf 3522875) (lf 1153029266276384782) (lf 3522875) (lf 3522875)))) (node (node (node (lf 147339658502154) (lf 3441021) (lf 1153025968546758682) (lf 147339658502154)) (node (lf 8781505959783715651726) (lf 8486313016404165951532) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486509076) (lf 9298140900131284402234) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023603) (lf 1022435872601735188) (lf 2023603) (lf 2023603))) (node (node (lf 466967) (lf 1089590) (lf 6936804530807277813808) (lf 466967)) (node (lf 31339772698647) (lf 112161863598126) (lf 31339772698647) (lf 31339772698647)) (node (lf 50033349713947) (lf 138553766936676) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956054201) (lf 140754334122032) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 122608365592727) (lf 981897977390645326) (lf 122608365592727) (lf 122608365592727)) (node (lf 140200551768223) (lf 8486421107193269551156) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598678076771388835266596) (lf 963883577471844430) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244301) (lf 1153009474932572172) (lf 3244301) (lf 3244301))) (node (node (lf 8560118009301034123428) (lf 981886983952089146) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980291) (lf 1026933971449659446) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 9150612001129799385178) (lf 2056395) (lf 2056395)) (node (lf 3178833) (lf 8191075026037589147668) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 7969840197942238478356) (lf 1204359)) (node (lf 33538393350157) (lf 954876381304094798) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302181903) (lf 7516979254) (lf 5302181903) (lf 5302181903)) (node (lf 15906480301) (lf 1144039658134306916) (lf 15906480301) (lf 15906480301))) (node (node (lf 113810124955787) (lf 126454441500774) (lf 7231952427191074488352) (lf 113810124955787)) (node (lf 3959840787) (lf 138550008840236) (lf 3959840787) (lf 3959840787)) (node (lf 52232775720983) (lf 139651667968076) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712114405) (lf 1022424877887946778) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698373275) (lf 102263507779642) (lf 7969840217733447778360) (lf 14698373275)) (node (lf 33539064487963) (lf 8486430111093989425198) (lf 33539064487963) (lf 33539064487963)) (node (lf 2072781) (lf 9371873843126332932172) (lf 2072781) (lf 2072781)) (node (lf 1711436586065690684) (lf 1022424880303865918) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 8338730055520019054755) (lf 117656804655190) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853827) (lf 981883682330198068) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076870068535266394278) (lf 9298276019115222040654) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309861) (lf 1153049057351761932) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3441003) (lf 8560009908611962896406) (lf 1368199)) (node (lf 8707709976289488486564) (lf 119857371414618) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7584096335) (lf 125356808634426) (lf 7584096335) (lf 7584096335)) (node (lf 17114718415) (lf 1022439170599796748) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812111379) (lf 918829990421299246) (lf 7010555471708161441828) (lf 1812111379)) (node (lf 31339638464533) (lf 9371900847131911159852) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 14227996756) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 1022435873407041568) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805747853) (lf 15301927012) (lf 8191246185913173721150) (lf 10805747853)) (node (lf 1548349) (lf 1035923579323858990) (lf 1548349) (lf 1548349)) (node (lf 140202699612367) (lf 981896876469731404) (lf 140202699612367) (lf 140202699612367)) (node (lf 141304358953151) (lf 1044959922616074328) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8412490009117514285188) (lf 126452897726560) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1468229558850871362) (lf 9372080995515052818484) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1117020816129425576) (lf 9298194957620464107604) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3424565) (lf 1153012773601722382) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597722763) (lf 3252619) (lf 1153030366324899862) (lf 9597722763)) (node (lf 97318524477583) (lf 1135043456143425656) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569923) (lf 954865382027067450) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 1022399588717477908) (lf 811091) (lf 811091))) (node (node (lf 117110136283283) (lf 12080701492) (lf 8191147093527231856678) (lf 117110136283283)) (node (lf 6936804533563976614036) (lf 1144008871808729132) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441764553) (lf 136354072559706) (lf 119311441764553) (lf 119311441764553)) (node (lf 141303956299993) (lf 1022413883576811558) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 122606352326807) (lf 112159112298572) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980091061) (lf 12080382004) (lf 16980091061) (lf 16980091061)) (node (lf 827491) (lf 9371981929517390020684) (lf 827491) (lf 827491)) (node (lf 17249059064) (lf 1153002877862707212) (lf 17249059064) (lf 17249059064))) (node (node (lf 1035923583082487942) (lf 1135043454465704056) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270279) (lf 17046683702) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 9371972927815693402198) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3350935) (lf 5903633724897170210836) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9731940491) (lf 3359103) (lf 6493992592248802672672) (lf 9731940491)) (node (lf 62125695688749) (lf 918828887084285996) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916741) (lf 1144016568389992506) (lf 14295916741) (lf 14295916741)) (node (lf 1859795) (lf 140752723279892) (lf 1859795) (lf 1859795))) (node (node (lf 729109) (lf 113258757996598) (lf 7010609521500759752752) (lf 729109)) (node (lf 93696104730989123407855654) (lf 119858445107246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388194831515674) (lf 138553901154406) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445854497302812229816) (lf 882806688678707256) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8191210140627843104918) (lf 1035941173053407310) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1144019321196232862) (lf 9371864822732938641460) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108474179749) (lf 9298140911126400680014) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162383) (lf 1153011673955860492) (lf 3162383) (lf 3162383))) (node (node (lf 3154468899) (lf 14228373588) (lf 3154468899) (lf 3154468899)) (node (lf 14698537163) (lf 116554675683382) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 9298276025712291807322) (lf 1941613) (lf 1941613)) (node (lf 3424597) (lf 1153011674492731412) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335435) (lf 3391845) (lf 1153025968144105492) (lf 1335435)) (node (lf 97318390292645) (lf 113260301779022) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609439695047) (lf 1117019159478976566) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523751535) (lf 1135043453861691504) (lf 8523751535) (lf 8523751535))) (node (node (lf 7600770206283894702214) (lf 11543814188) (lf 1153022670414479392) (lf 7600770206283894702214)) (node (lf 12550824099) (lf 918828888426643500) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 13825212494) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549845) (lf 1022407286104293408) (lf 16980549845) (lf 16980549845))) (node (node (lf 120407194820747) (lf 13691314252) (lf 1153025970560024632) (lf 120407194820747)) (node (lf 94905178124557991190806554) (lf 954858784957300782) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690034767) (lf 9150539935839179931724) (lf 53332690034767) (lf 53332690034767)) (node (lf 17249050813) (lf 1022425980218163268) (lf 17249050813) (lf 17249050813))) (node (node (lf 1315079681447600162) (lf 1117010364258517078) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 117111747322053) (lf 98963563479092) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454243941) (lf 9298122900026426048596) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440941) (lf 7010429358823966933006) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646727) (lf 3285391) (lf 6789194535126662774806) (lf 1646727)) (node (lf 8707709976289488437388) (lf 125354929586272) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 184725470445644) (lf 138550948364346) (lf 184725470445644) (lf 184725470445644)) (node (lf 7584211049) (lf 1022398488803180558) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161191059) (lf 963865986829303854) (lf 1153018272636338212) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 981879283209945132) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 119861129461846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114800375) (lf 140754333990944) (lf 17114800375) (lf 17114800375))) (node (node (lf 1319053) (lf 1106032) (lf 8560289153779092930622) (lf 1319053)) (node (lf 68723570810925) (lf 1026919677798301748) (lf 68723570810925) (lf 68723570810925)) (node (lf 122609976598687) (lf 1035940071327137868) (lf 122609976598687) (lf 122609976598687)) (node (lf 140204310257855) (lf 1044959923018727518) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1368103) (lf 138547391594592) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 102262098051126) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117020815994978472) (lf 8412697199984778100822) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3424567) (lf 1153018271159943182) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10403045515) (lf 3449251) (lf 1153049058022850582) (lf 10403045515)) (node (lf 131403519221903) (lf 783720899605282860) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972369477) (lf 963872581281824826) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023669) (lf 1022408384810631188) (lf 2023669) (lf 2023669))) (node (node (lf 5838921751) (lf 1026919680013271092) (lf 1153022670817132582) (lf 5838921751)) (node (lf 9002857884217955877012) (lf 810743596881182766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311374647496) (lf 15435874400) (lf 119311374647496) (lf 119311374647496)) (node (lf 136905775325369) (lf 1044959919260631078) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 87421577519247) (lf 112159246647372) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638576148527) (lf 136351522422836) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876195) (lf 7896161339924160348238) (lf 1876195) (lf 1876195)) (node (lf 3260675) (lf 7010456379322219577356) (lf 3260675) (lf 3260675))) (node (node (lf 12416524455) (lf 918829992099020846) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 112156629106742) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 1144031961552912470) (lf 1941707) (lf 1941707)) (node (lf 3260741) (lf 8559964871516177481748) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13758734477) (lf 3473791) (lf 7969732118148251156512) (lf 13758734477)) (node (lf 97318524526737) (lf 7600896322462261133356) (lf 97318524526737) (lf 97318524526737)) (node (lf 16443449557) (lf 1144016568390123578) (lf 16443449557) (lf 16443449557)) (node (lf 2007157) (lf 792716004433461270) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 9060483126) (lf 8191201142220318539824) (lf 1269787)) (node (lf 1515577) (lf 11677859886) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 17046683760) (lf 14698569883) (lf 14698569883)) (node (lf 1024123) (lf 1044959920468590648) (lf 1024123) (lf 1024123))) (node (node (lf 1318945) (lf 1135020364721520718) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 9298086853637220974644) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 113257214640206) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326223) (lf 8191147079233580695564) (lf 3326223) (lf 3326223))) (node (node (lf 12550774955) (lf 15302115428) (lf 12550774955) (lf 12550774955)) (node (lf 8043708269824413548682) (lf 117654187327542) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194605) (lf 1135032458745249888) (lf 7584194605) (lf 7584194605)) (node (lf 3408215) (lf 1153012774004375572) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597603) (lf 3359079) (lf 8560262109091584475156) (lf 1597603)) (node (lf 103915728511141) (lf 1117009266424610900) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978770998051014) (lf 1135043453861691446) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449927759) (lf 1022398488668962828) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956877) (lf 1026915281966759980) (lf 7231979448788838760480) (lf 9731956877)) (node (lf 33538930286643) (lf 9150503889449974857772) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038389123694614) (lf 136353267253326) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443416757) (lf 792721503602212896) (lf 16443416757) (lf 16443416757))) (node (node (lf 12684894363) (lf 14228185172) (lf 1153043562746331192) (lf 12684894363)) (node (lf 103916399648923) (lf 981880383795314734) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701903) (lf 8486466156383682871372) (lf 69825498701903) (lf 69825498701903)) (node (lf 2089087) (lf 140750642503748) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499043) (lf 1026940570734198874) (lf 99517413499043) (lf 99517413499043)) (node (lf 7822338331541218279556) (lf 1026919678603984948) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835916005) (lf 116555749523540) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408175) (lf 8559955861018387841038) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384593) (lf 3457393) (lf 1153018271696814102) (lf 1384593)) (node (lf 34637904994319) (lf 139648580960352) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107619411) (lf 918836585008037946) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 1022421578547707918) (lf 974965) (lf 974965))) (node (node (lf 12013756563) (lf 1026916381612605486) (lf 7010609514903689986084) (lf 12013756563)) (node (lf 103915996995749) (lf 1035922479141093420) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798001593970114710) (lf 14362214486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 1022420480512458788) (lf 17114783959) (lf 17114783959))) (node (node (lf 1548437) (lf 16912539772) (lf 1153049061109858372) (lf 1548437)) (node (lf 103916399665325) (lf 7600896326860307644468) (lf 103916399665325) (lf 103916399665325)) (node (lf 1004422578034032798) (lf 1144026463994642508) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 9445881521099733975230) (lf 1152999579327774732) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1324114368627269666) (lf 1117018060839911524) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 127008023044291) (lf 14362001462) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 9298140915524447191126) (lf 892971) (lf 892971)) (node (lf 3391803) (lf 1153024868229808142) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624369291) (lf 3219847) (lf 1153018271965249562) (lf 13624369291)) (node (lf 131403384938639) (lf 7527082324569524437036) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308436063486623812) (lf 981886979791339578) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007219) (lf 1130506870495608852) (lf 2007219) (lf 2007219))) (node (node (lf 117658348609670) (lf 1135006071070359604) (lf 1153030367398641702) (lf 117658348609670)) (node (lf 31339772796951) (lf 95663954509870) (lf 31339772796951) (lf 31339772796951)) (node (lf 136354006204616) (lf 17046683744) (lf 136354006204616) (lf 136354006204616)) (node (lf 136905641238713) (lf 1022424879364341808) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 122606218076303) (lf 1135019265344110668) (lf 122606218076303) (lf 122606218076303)) (node (lf 1432213954964668462) (lf 7822338320538517733428) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1876069) (lf 9150539936938691559502) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 6493974566855176880140) (lf 3547567) (lf 3547567))) (node (node (lf 15637749925) (lf 1294390) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 954876376337989686) (lf 6107553867) (lf 6107553867)) (node (lf 1958091) (lf 119854284406874) (lf 1958091) (lf 1958091)) (node (lf 3342663) (lf 6493974571253223391252) (lf 3342663) (lf 3342663)))) (node (node (node (lf 148439304364042) (lf 10604306486) (lf 6789194540624220913696) (lf 148439304364042)) (node (lf 97318457376912) (lf 116559775957036) (lf 97318457376912) (lf 97318457376912)) (node (lf 134704738771093) (lf 117661435084876) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131061) (lf 1022421579084578838) (lf 8121131061) (lf 8121131061))) (node (node (lf 1270064574753816586) (lf 138547391594550) (lf 1153029268558086192) (lf 1270064574753816586)) (node (lf 136901614280873) (lf 7600977388355065577518) (lf 136901614280873) (lf 136901614280873)) (node (lf 16980336853) (lf 7822347340931912024140) (lf 16980336853) (lf 16980336853)) (node (lf 2072827) (lf 1022421581634715708) (lf 2072827) (lf 2072827))) (node (node (lf 2617548835) (lf 116557293027412) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 954862084565925940) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 1026933972255146062) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162395) (lf 1153022669072302092) (lf 3162395) (lf 3162395))) (node (node (lf 11745452171) (lf 16912728188) (lf 11745452171) (lf 11745452171)) (node (lf 5167947789) (lf 1135024762163740726) (lf 5167947789) (lf 5167947789)) (node (lf 8389501005) (lf 1135033558256894048) (lf 8389501005) (lf 8389501005)) (node (lf 3391835) (lf 7231916391796985692180) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p40145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc386516183e245828ddc2190bd91c9638591bb0e491ef629187228e231c443de528f853619d2946c6fd03e20d5c189528b804a009c148834105ad4a263d187c2a30f461c32a52878496094c19649a78a02269a942c4d10969206e420881aa41f146490752838e021c14129836ea50318742bf527f8d0217e42a782d505a6064419785650e1649f640c885710cd35ae25384af02e5211643288450ca9259624889648f531ea453a833314b91ea619a833716751dd63d488090ee935966b285150a2e14646b54d659aca35f42908dcc9acb148c2928d64a4f735b42938db49ae3370428d8d709ac7147428f8d628f6f215c3db52798d12211e42b88470ca91eb643287ac8edf21743b75271a4e230da93bc8250f851d9642f8764a4eb1024288527381520112938c359179949be28c8db6a4db1fac231526b8f7e1ed23c6c84f0f1949a60a08230a4cf339c3008a86a4cb039c07a849aa4c7453c34185bd0e114986224837f0785497e0829159868a456292ec299052e47e2906c7010c6248323e3c7c70fa2201a92dc7010d7a18a439e52598dfa0d644085257815205f2919d2330e791fe642b87f88fcb204c3f252558fa21f1a929c7b9104b210441251c58986451a437c6fd06b24712392c86f0f7a1be4392864d06254946406854ca49f45fc430524d887e1454274524b80860a02924c6710bd9491e382871d0cbe0c92922c8651019490e355861d0e4549061d5857ea47f0784184523d87aa01123bfc85d0efd48ee0ef85b4a47310fc24d52378e0a0d8c3a052358c2e1d82919c667064948c630b8722906320c42e7522f8d7e1cea8fdc7050ce60a5c14c91fb09f52e063418b808eb71d6c43151e18df60f742ff91e0a45b07f42f651ef812610923b0c6fb0ffe1d848f7522b8e0a07f41b18631064a199c3a147fd8c1e1ff2914c1f7068a1ff603b82328ec31ff439187610c7e2184384522790e21ff28f7c6fb09da13ac2e291ee8e531be439448118d5e1c9a3ffc6f710de21cc3b0875b10c21ffc913475d8eba2042913c4ed09d616f43218708a44b02e40705223868a09ea910c4c30935483e300920f0e45487e2228447004109f638283650e8509ee13e803f04f546fe382811923d512f63828365237d07060e0826a896f12f433284b6a43b189437c86af06ba1c9290dc3f107da008290cc6f90e12485e3d292158df21aac30e87248b0715442c152138ab218ac1e086c10b2548461f291e4a41f1e94387520d86c61cf2905c1d903a615ca904c5590aba072a415c7611056173a416c5cf048620b4432879ea40f173c4308871105520163ae8804a40b17fc901c5250df2480438488610ec21ff44379170a40314941ef86230df218fc321872322fa13a28ffc8650ffd47f61fa91fb87e600828fcc3eb07ce00828fbc72322fb45f43ff51f58cea017c1c080c1004147ce1a3860d045d47c62cb8580a3df192c39151ed8ab6157401051eb889214b427d51e98d5a149c39147e190821f828f3c63d1073218c432883a8f3b17dc8e6863d0f3a21c441c51e58c1e46aa8f1c3dd0df24786439875b0ffe21bc3b088610e12190c27451df8c2e477637c8724a3b7155c34a86050ae5476638291bea3af024c0fe836104cd47560fe8266a3a7155c30491aa8f4b46ec437475f8ebe1e928e8c7a11047215c41151cf83e2090a8e6c1eb04de090a8a8d1510b9d472e053827ea393173c40188411061471e03b8234a38b0a3418951c383e20a3418b51c18876125a391c6f90e4546fe082832ca37b1ff48ddc87110c11e8e42087a2a373072431681cca21f02c4069458586ee0f12128c02f0b0a09440e542d9804e074c0c181b0859f0b3c32f82d8816f00bc0ea824d039102d605b80b50ce9403e1488324854f199c33984b4853f0a7c15182a7221d0a7e807829f200d46de25084a90ce913e6060846b09f2114a8dac025008946862c383d1234116262ac85890bd946ce0c181aea363155c2ad83a0a35f07540e9822ea35b105c1be83c2a3571c140fb85eca35318ac1f285eca34300bc8d051a7805e075c02251a586d218c41b651a383e6183c1f485eca343073400f83c6a33f18ec855519d844a0a028cdcfeb0e6a3f9a8ccd0870e6a422a8cbc5590e021af433a5195860e0c0434982d6a3270b0c180518f805e463a8c8c1d3005e060c0e6518f839a002402247118ec22184388518d83ee08d4095832aa3171bfc30286950e3946268c4871110c21d843de88430626172c32a51898b7616fc32a8313230f211c42b87c0a30b10ec2618496a30718cc21451818226045c010515588921c0c8aa84fb07e60f128bfc8710f7945f63ad887288a3114427d517b87760082891d12307fe3e028afc54f0d1217f48af517985220b5a8bbc7fd087a0e1c3b087eb08bd45d60b7825302d945ce2ab8570a2e31be431183df0e46192c274516f87a61baa8b6c5af101545ae1c98020a2d31c0c224852907de13ea8b3c557073a15e28b2c6850c020cdc385516390e61efe43287bea2c30a1c189515f832a159a8aec3d50b69456e37c87fd0ffe1d843ad886110e61c242dc8722a2b307dc194515785f61b2a3f3c76f10ba1f9a8aac3ef089213ea8a9c5cf10e64546432882ca29f1bec21e84e8a29b0ddc1e6868f0d220e8a2d7c87110dd11462278451004116b62d680430b5d) (ReplayFast.packedGroup 6 0x4d4e1bb83c2a6a31fec41a534f8cf610fc2629332a69b18a435e83cf07ae16329a5c1d90b6d02160ff808504cd4d2606d84baa68f07640e45345a3fe13a29a1c68325dd4d068b88422a67f21c4363933d8fea21422b8c5a90ae10e66303839922e54cee4228872854b0a942b2533983fa09aa99bc2f705a14cd64028834a5ff181497f5333870e4b52998c05701294cbe34692db07ae1bba996c0b101b54cae3ad8852a65307942d853278cf61664364532583ee0caa991c4c324a34c1492853219012200298fc34106554c762f08328a63719e4265930510a61b2a98cc1e1060107ee133826903f6073298bc4970ff2200298ac1fd06494c4e02b809c873b181c1ce53118b324a1e2fd9286a5ab4b548e1530f83560b42986c87323fe470a985d04b092244d2984d1bd0e154c1e300870aa60b47fc3ad9154a6070e1c261843b0d0e117a980c69b22e54bfe34a9172a5fb015c04b52fb8c624be635b873aa5ef0f7442152f58c6248ba979c56325e3117c3f9881ca5df17fc38452ed8c0e1a6c1cec39d22e54bae33c92e98bfe4b7c973d1bd0e114b96305871ca5c718bc91752e1898e451a96fc43f25bb0f7427452db8d1a1bb296cc1e30b614b5e1ef84e8a5ab117c969c7ef10014b2e05c80daa57319f426586c6a53f12dc25a844d01b54a1e1c38562a503131c363527f83c616d2931c6b7249b18bc39d52418ff2125a919c1eb106110862ef8420a41f0ddc1e351e3a2a220828e6c80509d1471e26286c6a3870f748a7519d8d124a7a8c9c6f724fd4636382918ca3131bdc8c4517180564b2a8b0c6f7241d455637b92628f3b09bc3ce44518e0611422b8c5570ae121c6358924090cb1c04919485f8be6478a42ec03122a9215e292917090ab154495c484f8e0a4a1a426c6fd22c1212e2a892809093078493948438df64932420c61b239920fe30791c6838307ec0e0483786ae470a408c6f9102113e625084f8905f07748c9481f814e46722b1c54f0ac515fe2a8857e8e4f1be439345818aa216023cac8650f291fb643287ec902f219440b481390e220ba3abc8710ead1fd6438881e8fbb21c43fa47b390e21eca002c83700091f5e41b87d68ed320dc3b44755909e1d523eac84f0fa91e4642787908ef7213c3bd47d1909e1f720c0c7d103011eee3e887ba8f371f443cd47fb90261fea3f9c8130fe51f8e40987e2906321044184819908220fa404c85710a91ebe42b87ae8fdf215c3f747d990ae20623e7c7cf0fb11fa63e787e88fbf1f3c3ef47cd90121f323e5c8090f951e3e404878e8fa7217c3e9478190be1e023a9c85d0ea519564268654906b212c32a483390921952417c8430ca9173e41a85ce8f1720cc2e74789905e173a0c0c78b03011d5e3c48180800b1d5c00247598eb200123aac75500094b461c385fb0d0e100403182350322159a967c87b0e5547c630a855123e10c4e37e8312862f1bf418b43158dfa0c52384c6f70e111c3e37b870e8e571be439544ed8df613b2274c6fb09d113ae37d84ea89df1bec27745658a9e15922b3c54f0acd4ade01892b6a453183c9145261806249828acc70522b1497e382925ea46f18c491b522f8e0248ba128c1d504a146e601791b8a417155c905510f804a443a2c2c0310b0947ce0fb91f2a3af18cc8eb5225805a48928f4c62323d147ae38191eaa01f1c1480751ad806246b28d9c1d3236546860ec91a0839300bc0e441cb805e072a0e6c02f0399074601781d0878f00c41e343cb80620f2a1e2c03107890f0e01883c2879300c41e4473f8e021cfa39ec7010e791d0638087408e771c0439d47438e021d0a0e7c02f039d06be01381ae865b1c1419644fb8e0613ea0c7c55d031d0e0e2ad8382813300ac04c409d805602722c9c5590b25037601680dc81c300b407040df805a037a04dc02b013502560158094812f00ac04b4079804601e2069c02501a5036e01680da8ae7155c2b945778aae15da2c8c5590b21163e2ac858e8b1b15642c641ad804e06b20dac027036906c601381b08367009c0d943a180520e821cfc029073d0e9601483a4874700a41d143a780520e9a192c70506490c9e382832686531c14194432b8e0a0caa8b2c6f722c915d62ab85748af3155c2bc471d8dfe1c72958c6f7256137c637b8df0a037009c80d5209805e48228d8c02923614536014914ca59b083c1058f6e8ea71d4c00252cb812a0164964c05b0bd94b1e67a8afb04de2a3a962c3c70ab60dfc33a52c38cea030c95e52c18bca080c1008675257f112c2268020a57b17942f1806123d94aee86590e705ce40e295cc61d0b014ade1be83c4a56b196c33186eaa56700ac0178264a5631bec37e8c66a55f1a3c2ab85730dda077495352ad8bfa06541094df18df61be46f84fc59f8a08f486e45718d1e45bc2b852ab8d761a4426886ee8deb110424346f38de6195c37a52a987e2023c03052a786021bb2952c69108de19d2897c3e50849406e01a801103613e767ce840f20353f0e7e1840f225d4a8e34884d50dd51c4637b8710a48b154431086b32545218e9228862a54706ec2c047258dee1c92950d1d104854a7e2a788150f561594159859505ee1bb294ec6810bf21c2e37b870aa53707dc11852998d6e48323d8c7b10f3321043cc529787be453a94ac3ab1e494a4e1a09291804a009c34991788e1b)) (q (ReplayFast.packedGroup 6 0x4e0e33994e527060caa99bc87710ea206c40485650d92064499b550f8cce0b42a86c1ab0c1208ba40bc81710755206a408874aa1716742b295090d91158e2ce8562aa13205c42955078b5e4772a82c6170a32217c3915503852a032c1695501846e08cc0cf81f9004153fe2cb8562a9fb199437854fb8d0a0ccc38553cb8c124f2a9f8c70527e153e63418708a9ef49140dd87bb90521eec17a54f5817602f4a79c6dd0da619d20dec241037953c606e94ef817a02ec33a54ed87ca18cca6854eb875a1dde3ef8776a9d3019c3b387d1081e0eb2a73c5d10bbe10229eac5b127aa16da201c407080617b2a72c29704020caaa71c6090ae51e4e2be81bf07621f7c3c954e1814248f2a6fc2c701a552d61eb94b4884f1a742bc44218842109aa6ec6290e85536e2a59146a9b30e243e7c7cf0ed9535e0f0827ea9ab0f441e4512f8c5e44baa69c63106ce1d02a68c60f2805533e31d914aa99b165c1c554cb83b608d2a49c5f329255326021827ea98f175c2f5822ea98b07941eb86e90b6d11ee26e84d70d221ae433a446b88d611ec33a54c3904a20caa42c09f290953063bd8772a97f02fc33a54bd830e06c2a5dc1d3039152e62b785b6a96f12bc06e54b58dd216d2a59c03f0b6152c63748304a95f1e3c3b554ad830a06baa55c377241e167c1d154a180925282a54c7650ee1529e30485ed043a15caa52c2950041528e0248080a94301fca5087708adb15b423d83a2a9431d94033549f809e027c04b549d8c921944a4dd1dd2933458c189549787de14c427d517ba57e51a425a80d922f552560ed81b0a927479c384544fa436513aa48c69f01a20b4c16b948f83ba06baa46c15524ad48f6014923ca9171c1437f94898f522d64a43ca8f066230daa42c04f00f1520e1b5809306d9520640486c8a71b148c9c6547f88a619d2a3ec6a7098e145424b547b8d3e487c24354798a3a148c6ed54778b7247728c3d187109951d628a9104a8e7204c4285471851a4622a37d27d0ac551b6026807ea507028c129928322e151ae2dc8708a8d34afc25c546781860082a32c1f10489483e1e6920ea8c7202443a419782fe065aa30c221035d517e158945d81de3b1a937ce6b05623b2a6e7cdcf24de370a924c70503fa18cc924832aa7230cac9c88326a8b71804387545783ee515ca19545983ee0ca2a2bc65f0655515621d9416a8a710ec23154518142026aa27c62b0bd9513634c834305221c742ec832aa897141c6665449850a4f1a9f4c36327d1511e0fe93f6a88b0d8c0fe920d0cce0cb2a21c6790e19510633b870ca87f1a0c983543d864e0ca433385e10e7950ee2fd93faa87307f4196543787ba1002560cb971bea065456053a786c64e9aa1ac68d0dd550ce30683470e3950c62ff870ea85f192c2e284e8a7cf07f49f39314a85b07dc1a28324a85721e443587290e4e16e431f8708a8533ad433a5427989a10ac62054258bc20cb2a11c3690e795086306871ca6cb13049b2541f8d3e19d2a0ec6af1791506e31586c107821632a0cc1950d121592a0bc285108d50562a78846a8271934395541186662132a07c6250e515036341870ca7571a6438e53a9a7524eac38e540b8a1a32baa04c6a5108d501e0f98232a80b07cc133540383e617b2a00c19505652a762ff8a9c958f17e43008ac6a7ff10f427553fd8c620d8c3a153fb870e159a9fcc1ab05ad4fde1a0900ea7eb2da42158b74a7e70d049e153f185224b0480753a381a24e8a9f7c1db04fd4fb632192eea7d718a42c953e983fa48349d3866727cf04b4196530f8d3a4c3a9f2c7090f4a1c9a9f1d2c106554f863608674a6fb0f94315937ca7bf1a748b953618d1e4d829eec5c909d14f6e196812d06494f6635b873ea7af180438453d58d72164a9e9c6850d062dfa597c625165d386635786a91c314f460d582cea79f131424d53cd8bfe4c226e8c6b30d6a37429e5c1ab0ae52a763008a9ca7931b042c75253a4a60bba9e3c5510d66211a9e2c12706554f0e14883268fff1ffc39352338c4e48ca9e0c69f01a2121a9dfc20306514ef62ca858ea777038491280bb064d4ee64098860a76f010c26f53b58d524c6a910c43b24414ece33c92eea76317ac11953af87ca14fa9d6c1d7039d4eae2e885d910c94ea632b865f0e7a178419253a78c6207f443251f58e661cbc8fa91aaa74b01040be53a38d3e0b4a9d0c29105a54c7698e8742a64b0d14992539f83564e763048578a7371a0c97791bd23854e6631985eca72f10ec22f516d8d5a130c393916d0a994e560fb8324a7270a4433a48638d06130c38688630a994e460fe8370a71f1fbc404884708c60a8c365538d8d4619e48ad538b90e61d6c38453898bf21a04384538783ee403a9c2c2012707080c90f5381833e08ba9bfc43d26d14d8635c9360a6fb0f0420f537b8d061ab42619379a6de15321cec59f07394dde33a937586f60e7a9b9c6bd0c521cea8add15b09d216f42e287090f4a1c8a9b8c68b108d4da6341930522b613a44399368a6df2034405875b0b5e4db638485b90e454dae2d784e926d3171439153678dd6163426083a9092d4d962ca86eaa6c716541d4858ca6c3167c9055355900a13aa905c58d0b221744316920b26aa07229afc59509821b1a9aec7a50e154d6e316858ca6b3061c0d653578fe621aa9aac1830ae5) (q (ReplayFast.packedGroup 6 0x56e47524ba19ca619c432d82d30dce2dce0778eae8f93081c6a8433d8aae156c103850f0a1a0e943e4833d17423aac5b98d51827a35425b9c7c906a22e84753833d0a1a143c7298e9316e60a7415882ad1d2e49ec7524e938aae156c1d28eab040e04ac6a8cdab1c412dce3e48ba10aae15645b985ad1d652dce5d08351028601c43e485570c1a143c2ad850d074a1794ae2866f0ce235445b980c323da00dc26f4b7389b2176c2f186710ab2157432d957f0956137c7568eb100860c1c0e6841f05a63a64206857d16e5354672991b12b51352e2b08b7c9743183432d83510bca19c409b8133046a08cc0ed95d52b7d0cf63e4860d06a20cf409b813d1ca62e840768ea4974317945d0927b247e08ba5d0c6710cb60b5c0d28306867b1dac3e5860d06a2179411a823303b60c1c30685e506a208cc11a95bf053a196c33887c9040e1c1c1698133067a3a9a3e4c60d06a2143c28685e50e0e57445d082352b7e354416387c901e23ba23e4c60d06a217945d082352ba256fc383850f0a1a3544093829d0aae156c1d282071a963a3c715804b067a01943b487c89a971c1c10383512ba215642ab860d0b5a17945d0823503b656fc287850d1aa2049c1638d4b1b53570c7494d51853a15642ab85ad0ab60e941038d512bb636a26a5cd4b0aae1564aec55db8aae156c1d2855901d6398c6a595d999ca338cae7c59b19c136a67188f1d1b5236ae1ff806c9b53573c3b54d518ab2155c2d68f071c4e155c2ad83a51e0215646a58d511b520ffc6a04da98aae156c1d28f011a96166c1ff8d429aa3352c2ab83ff1a89352e2ac8d4b1b520e1c6a88d4d8b2e35326a5c59d0b32352c1c38daa97430d44ae8850f0a1a04f411080eb2bb12e762ab8559173a2e842cd8b9eabb3155c2ad83a51cc6196c33882d7247e396cadd95a6abaf030c8f655d18c1a196c1a8850d0bca19c4119822f027a5734ae8959b03be575618382d2aba703cc0758e66aba303cc07280eb1cce393c26c957f09563612ae7c7cb067957362f285590aba572e8d781ccab9303ac72e55c7813e013c04a55c5804e008c11a55c39e0e19c42ab855d0cb60a74168833d28c21f2471887692b83012c03255bf8aae1574a4a55bd88f2137a5d4c15304d52e9e5d48ba6ab7756ec72e82ab1ca956ee15682af1d7d56e615695a6ab6f152c78155b5890210141d255b3814656c6129827e9b0b176c2f1841f1b0a39a2ad7c2c724f556b62a58f2eab2f013c04c5523aa4618f272cc3cf2b2d395e2a585491e5936162ac8e6b1cb2395c31d8e65081a15f46c24309807e0c226d6c043061136a62ab85591b6236a42cb8dacab57165c67655a98aae15646588cab0b3232b25d4c5971751569e5a48b51070e2d12ad2c1e5061149ee2ab855d24f537eead28df30b3a37eaad2c5990b3637d2ad1c5611d5556860448424ab3f1cd43a7559d8b9a13baacdc5570aba077c0d852f38bf60e1c97951b19d56117475744eb8a2a10fc27545098aae156c1d18509236156662ab855b08ea0e8aacbc5590ab6129c1e355959e66152c75a4051804a0142ac9cecb1cd60abc77b55918aae156401b80350b61563675e85611de14a562ab8559135e26ac2cb89b2822f156466b86630bb6178c33784b5083e32e408b9295192d045eac685e30cde3a1c27d8113144a149c5094113822e044c8f6558d8cc6176c2f1866f0ab200b40158031135e12fc214898f2b1a25aa93dc1dd03613a1e38f8d6524f507be7528e97055e394a0dccf251e5a1244743418183de06e40c982890301563e0f2830080a302cc02891ecab1b149c94a558b8c2e1a8c8ee53cb8d3a4f2aac4c5230a32315a62fcc550a3a317aac3c5d10bb2099aac2c18b0535560e3049172ab03110422380dcaaff12bc1e784daaafb0ddc1d1557b87de1092abcc1d7039955de05880dc8b17161c2c586eaaaeb060c0d6547d887e51f2ab9c1b105b2077c2c75571852e0804192556f8b264d1c2c6556d8af2077c8b94aff886210bc57f556b8c0e0e4c2bc50c38c1e08d22b1c67b0ac53e1e7c390c3041a43daab4c0a70811559e36886db0ce95596016802b02e9558e08c91fb2abd5586aae832aaabf0464aae832ca3f719cc8fd555d8bd608041018450a6d310f42929368aab71abc8ee5559803606c2a19c68d2865555e2ac86c1283d55562659250aaa70d0c9d5541f8882507aaa8c8510d954f36356843f22b54b7e9e692deaa9f4d74391554d887e5522438c55110e1552e17d911caa931c24aa3d1bd25ad5516317853b04f9550e35384c72a831c2499586c6aa7f0f04a0d84bf0b26036c0ec801b039154f62958742a67f18642a8859b267d54ee2a8859b0d924cf443847f58fea21828fdc4fb07ea47eaa9cc3c10d8212d23dec6ad0f7954de3048232aa6b46fc08c85eb065954ce2ce86c6a35315648d454a583ea07e4a525531a4aa21ec8ee552f87d247aa8b3c69b22cd54b608c9496aa5754242b255298d8e4cf42bf5527a3ba171c18944598f5e202442382b508b21b2aa92c6c92a47202441e55218d821632a8fc83110655476a3191dca6ef4dd41cf8377096920be35d86eb0b521bbc0f28557060220bc15c93770af1207640d88028fc71f8c40e516f874e0f548b7551b83be06d2a8cc2851025545e1ea83a0aa2b4b5ca89c80510d61c3aa88c1ed0625) (ReplayFast.packedGroup 6 0x662b22c68f0ae536a605180991b524b221d6c40f0ece1d8c3e8876f075a0004040425f83fe097c964564382be4bf2aefc63308451f9e05193308867012420885492bbe1f9c21956418bc217ac214563f84b617b202ec05f00ba17b2b1ec293004158ee00f81aea977060ca5d526b851a0bd49358312a7271c149c956398c620d9c39e563785260a5490d5635a64a46acb19c10b021247b2b15c65d0cca1bba134c04109b9098613485e104c1091630d82448c8f18bc3188629161d173e32486470b9d583e2a886151055557e43d8728a9ff156c2ab83a2a67f17c4a7f50f78d62131499f50f38ce613c4aaf50cb8be653ea82ec6792a9d3ec60fc80609dbb14cc39f47db873e58341bc841e8f2700fc0be4237ac5640e40588ffb0172417411b803f0086005476d8edd01de03b487a90e703ae583c3ed81dd03ca432c87994ef215a43e42be817f0dc2137424480d9095643dc3c98fb1009a104c03f877707611e4e04b8095081608e43c954bf878657941e340c1818252fab18c04900cd58be2d691678c0e459ab15c0e32c5558b63038572ac573fec0728133210158a610e85ecac230dd41d64237846e584484080b101ca40e2b13c3cf0089588e02695daac431b5c37080b4ac2304cc11b54e987f25812878c14f02f93dc687782e321cd15b636c86cf29dd0e2e0259606846f08dc87c8ffb0036038c07780ed207243d487380b9017a41742b68f71009653a4878960f21e60dd41c5560f9db63b741e784af0fb6583c26e54e98176007476d8edd07a61f6ca77846b07461a74b0847db8dae12c426e438b9db63b741ff96070ece1f541c583890abe158422a90ad03620b2436b84b109b115b67fd80eb0fb508de7fd800f0ada03ac0779081046e43d23edc137210115b67fd8f712c461f6c00e83d70dba15b487894e901c640e2a74c0b920ba012c00383d7001e011407590812c420284b0c8fb1091212bc879837529d1588e7fd8edb1dba038c077903921ea53d4b1194ee8fb703bc87a423787ae1f6a116c22d0bb208dab12c3d709bd588e2589618ac431f6c1ff8f70a8f700540078007003651eab0fc0e31ff5587637483068b0f161c0e6561b87aa0e8ab0cc3d709b9585e09e8232ac2b06b4ac181b0ac271ba426dc3d709b5584618286d72c1f1b84a77560d86ee0f341cf560b87a6135ab04c63124b655e4131560787fe019ab02c04b00cd580e35f85352ba95806050817cabff05240be55fd809201faafdd4ef01c157e61e783c2abef18bc3a055f5800e003c02255f3830e0a6a164c2c9057619d2af1c15b2bc557c601f82b9060157bea7795b8abdb0de41d055eb908a20842c155e9857606c2165c0d3057a0b2c33a55e786ee483c1e195e58c56163a029c05300aa17b2af1c4ab244957862b783a0abbf104403f55dd848201f2abac1d32ae9576e207807eabb3057499855d7844e09ea3edc023014a01123e9c375075a0e243e987daabab18bc3a155d186ce07229fec53527f94b8e29a92e2ab9b0dec1d255c98a2204b48c555c38496095c2f655bb82b64892a57c06b295e065a034c20d00d152e61ea94b8ab7312ac07055a9808200fc1d1957f803e06c2a2fc3c90796010400c8098a74b010426b5295a74a13720cdc17f03353c4620d92fc9c9f11042688691090d36a602c824b0131354637384d89743093c0e58017013126ee026807c92c31244744477f8a9638b219eccd50b2e335a19dc5e51741045e19d860d0cb60d4438e833d0e8a1794ae28671040e1c1c28785070a1a393c3bf82352b7e354409382c701964c940ed95bf0bc6179408b894723da517c500494792c2273421889ba822f178c2f281170dc63c44a2f91ed128e4a546d449478bb6178c01580310846251c4b9842b12ad251e2ed85e3005600c42118431085e251aa2fc0610146023413f4f1186da3c440788eeca47f00ac019826b04fd045e33185570ab2196c37892d92b220f4402092bd23da09fc04680910a86395c08b51b194023c464f2835913bd3aa66168e6786b22f0a3bfce4f027a08843bf865b0ce20b5c07585570ab60e94ad38e629ca356ec75e8ee90562396a3bfc2212b7639443bf8e5a9ca356ecae482b11d7a1b9ca2f4e4f8bca5714331866f0ce2155c2ae865b046608bc0958071027a57346a8927b2b3606c480d86f1008647b426b80c3095e12ac71bc0eb1b093546338865b05a61dfe37395d2867718341a885e5067604dc119833b015218341a8865b067a1c746a885e52b8a19c4103850f0a1a048409b8133046a0b4c0d286e704fe1dfc72e8e1d81de3c0a3bfc0a902fa155c2ad83a51d521dfc72880ef1d211dfe11c8e1d0efe387c7338f110ede01f471b814b01d2393a788c7631b551dfe3bf876301de01947164e1d8cde19c4023804d00963874015814b2bad1dfe3bf876f015e03f418680ef1e22054403e8e449d53398c749c0ef1e3135462f28137174308d4adf82328f932dcc729433b86a23a9c306865b0e3a0cf42f295c5040e1c1c287850d0f921dac3e58ba1024e04f474682350466076cadf829d058e032c19d8ea5061a3aa40738e73005a56cc95e4d4b81ea3aba3e4c5570ab60e9475587c91743394c2ab855b074a3aac75386710cb62e8474b82d7056203b475286e50dce3acc8d88d4a9743394c2ab855b074a3aac7538ba124f6)))) (q (q (ReplayFast.packedGroup 6 0x5d362f18674ae971aec349829125824c7a8fec29323f95d262cf941aae8f58f433a57458d061bdcba1c43b2e095d062e5865106255cfe2ca82f70de15cf63479694a9fb1974a7e531f85224c7ab9dc63308495ce62b58610ae6f16541c29172ae6b07f4b99c36106515cc61489692ae5f1ae42c6572d8cbe199c378572b8a424a5ab94c6271061115e36384570ac55c9e01780310b255c962f58230adc31854b7054718d5251c2b91c6a9050a1162b90c1bb1081160630a859b0d4a1602b8fc60722e55c762cd86a50d915c6e3038574ae33186431e57058aa25c12947c01d003e4a3ab8bc3ef23dd205e34385f5102e4a1a31bc6870a9e0f742fa881b106218dc9435715818a118ab89c82510e150de04380aa8fc71f8ca1b56a18a9e5a823f9c45f0fe620d2b88c4490ce95c3e00f83932d29471e33e91c6ad7319f4b5c478f8cfa1e3ab86c63307de17b2b85c3870ac55c261c280c508c95c1e319841ea38f1a9c8e34807900e5b4ab82c6b1108d474612191d10b01548e2f8859d2a4659bab65d39f2d964eac0fa960d2add5c0e3d18819048618f49dec1b727791e3e2a886a52d3d1d663c78758ad030a4cb4057018c521af42c756ff898a118a403c6fd1002201c42392550b960c5a22cc67d08b15bf61e9839ead974eacb65568183ea5a02b7dc5d70bd608d2b7cc37b2de55b2e2ab8609273e5b2cb7956f7836e163ab78c4272de215cab7ac37b2de14f3e35393ceade74e7c9e596f187aa0e7a6a3c5f50be2351ab77c01d02355bb6060811aa7f31a749fc56eb86c2511aa0bc6a9282d5ba63018830adcf067c11a56e586f20fda9c3c33f270d4cf60dd933cadc700fc18356e18b3618f2b6fc36303fa0ca2b6ed55d23f60caa8b5c69d22d55b6e19685e10bd61d0cb6cc66509f550e61b19438adaf154435981bb0f9d5b3634383872d9a5b4e21e96d2adab206c3f092d0aa1717c4a8556d387ba13bab68c5f10b3a158c40bc8170c795b3e4098814ad9b20742b356cb86f217b2b64c1e1060d5b1e1e983a2ad8b186c31e56c38b3e5b0635c858ea2d7181c8b9916b0ae55a9eb4a96a7073d5afe1bc839eaac30d84ab056bd8d1e167c9b096bb8ae615dc1e683770c0e0e7ab5cc6a7098a1b2ab5bc031077e0082b5ac1d703955ace2ef84faad6346cc131826b03b65a6a9a0c5e10bca17ac9a056af83c60a02b56c43d09dd5aaeb06917307a255b21c0c38108a55aa606d84beaadb55b42da9172ad4f5a5402183d5035a15cab52c10506515a8e0828326a67b1a9430a859b0b024cf43644ef39de65a86429969f8df610f4422515d8ae645742bc569d860e0b52b4dc0a305015a66aae91fb06595a5e0498170a2d7068c8b556958af255b40d651ef8c6647bab49c1fd06c20cb29a2c7bd087e148c9a288728f7307c414681bb05de090c3d187b8aa1f195ca87538183ea4e02b48c5950c7955860fe900ea6270224210409d8232558202cd313013a0164195568f81620382b46c5c723b92fce35186af17e55a2e2fc86810ac947f6339829523fa13eab44c3e923c95a1e013803b004a46541675685804200c4b2a5683803e0dfcb2a5681833e063ab3fc37106d659f6082967b85224c92b3cc1f7045d59de2ce9481a902562a950c1bb25425992b3ac1eb255959ce2cc9244ace30f441e1566f8d121674b3054958c1e430ca4a8232acdb144c39d5525aa4a18f2b35c10709f5491e30681f7248d1e6e19b81eb04de4594956879b10d94d769ae91dca4a71acc0dd92532cc959a6a7d924f282159962cb9244aa230a1c1989510acc30bec35486c8abd71544af5447b8ab211eaa27c559289d45ee29b917aa7c71c149f151538df2454ab2fc5e72cc1596e2f9965eacb317ccb2d523f806a48faa8ac5172a29529e2ab94a6a2db14748b652c18e0a4b02962c031258954c63579530ab131a74b2c53ab86964eaa9cbc683272d4176351905c98bf562462f54b583ca52d2a7bc6b329ed52762e0949ca647145499152d5887a4b52999c68726651e7630d879cacc70a34b3256558c52598aaadc6172ab5579e1e695e68303153c0c04ba181462e82a70c1e529c152ae1ea94aaa64f1a9499347578aaa1d5ab28c6bd2ca951ee0539650819f033ca3d55e983ba57a2a5cc1df297152c60f294b0abc30f54af0458783b2161a9fec6bf27f9158e2f885628677174c19d4f1182be3c42438c61f10e1515e1a39456a8c3076ca304a9d8be62a721cec68f07392b1e2f98ac690ab1aac42a484b8d56212a41bc6fd106d13e61bd84f8903f078440f557d879a55f2acbc09f2b2d56661e99598a9bb1af4a6e539f8d3a4e7a9a9c3cd26a516161e68584a367009c8d956678c66024c135553186b254c4437566583da0d6418956638d7a55ba8a9c55122a64852b30c0c100be046ab2fd38b2ab558f614a963cacbb47e492e81090655596e9ae955aacb306ac9cf84052185595e92a886d0e1955ae0bd8044a7571a740d5883f2ad607e40fa8021052a032c16b434d869a4eaaa4dc5b90b7e526ab2ac53929b9594e0f08044aca3076c1108280ac9f076c0d6562d896203723e7c8450f6a0bba242c39f2c5a0e8a1c6c69b0aed01b61ff838d0f9e01b2239c473090a19d297ec15725fa59363199330a5fb055c97e564b80360372b24c1ad27be06bab23c04300820a020ccc56102fe) (q (ReplayFast.packedGroup 6 0x5f3cb288af119ae33641ab81bb0b3644dc86d926d83b2073a87bc1bb0b01419e21e89f517860a34833925b19ae1e3c3fb926d0e7e1d0435f862f21ed49b65e186a90a7214ec65c975d192d419e4fa8bc3051a1bf466c906729ba335c2a8878f0b362084bbe924519725d8c578506797860a3437e872d0a7214ec3988cb92e0a325a795c6fd0d86115426c8f2b19710bae495892920ce0bac289926d2ac627d2936c2eb0a26419c66e926d19be2f0c3548cc726d2325c4fa93cf06ba2bc40fe8093020a0ca409c8170a79f49b466f8cc713ea10f466e90670d861d2c5e186a90cfa3c54a3b810527e60a145a742eba0ce33749368cdf0d861d2c37b8bc30d5224ac494867d08aa4dfc66389f5023254d4879949709b232e4c038c97087613149e791e91e62126c43a82eb108d54d608c852d23f654d2a8cc2fb222d419e66e926d19be1b0c3a58bc30d5219f4616828d06b23c54c039067198e10f4a3b506799ba27d478a86f7020e14148b491eb20ce320c64b83d90bfe4bbc311935d10d20c4441854778dee2114423887310ce51da936ccdd178619f4361982b197210ec9368c2d2fe2144cbeb94dd13ea199c66b85510dee50b4bb98a85169e4594a8c8860afe35fec663982b1972131421d86c308aa136466e8bc30d5219f498287f710a648e424b89f52fe21af466b83ab192e14ecc169132aff749b46168929125627d42999562a79f1fdc3ad867d2ff549b6c158cb90876337437b8bc30d5219f4361828d279e144cbeb94dd0cce335c2a893c724da219c06297f927121c345428cd5065e0ccc9fc8b4ea79f4f3c6638bc3051a60ac65c843b19ba1bdc33e97f10d7a335c9e3880110ce4552bf8c6c3305627d4beb853b2fe15c16b95970510014f3e5e1828d305632e421d86c308aa136466e86f70cfa3cac28994dd19ae4f1cbfe4f2b97860a34262843b0d5219f44fa85331e5644cc41a88130ff621449e7982d85c61b2ac15c6c30d7e5f5c29c89f4b0531a8c91858278d320d0c9f8478b8bfa1e2abdec6fb0e4621d4bde8872aefb19f421d977cb04b1564c11c5ad1e795d5e21d9756aeab204c3f588512ea949b633e843b098a204c936582184de18f254bc5f70bea2a5ac0fc847100213a2c0ec46325a613a222bc59d0a9e1a8c37c867d10ee21d440d880908ae211ac0dc0930c6647bc2f58266b0331be42a8861d2a3d605e8bf8814b02b17d4c0758138d320d3c38e58118a0e331ac07c50f19055c1621d867d26c65c1466b580d8c4e0f6c415572987be5ca2c05c73d0e7e18bc29f5241a48221d2c04c5e1046551dea3b8708b00f1b0c22a84d90e9632e42629134b00b166442a535fa8364d7ca9c4a258a462892c01d363100160069739296afff0a1c0f883149be716746f957f18d865fc487b53638d4e131421d87f91012125c9b191c6affb219cbfdd2ef0a0a320abfcc335287d2136199884cafef0a1c9dc94faafeb46f49ff50f78cfa336465c8cd721ee325abf9c5f110615fc63a8925a974307545d057ef958e1c22bf6c8210b015fae2168e0496e32dc45b157e9821e4c92bb0c1bb0c425d82beec6bf2c725f72bf3c1870ce95f8ebf1953cafcb5f74bcc97e3820e5f829fdc5fb27f55e8ebd19799063a5f862ef97d496e32e5c2168b70afbf1afc33a57ddaf464694bcc5741857e19d28a8c7bf2e824542bedc7510e755f6609684faafaf1d4439f57d5889214ac27d5391821e0a4498f93910bd646fabe9c10f22d15f46013802505ad5f3e318953caf9b14bcaea553d8d7e54f29fdc2f7070e19f43ec87ef27f64a1c0c886c5059e031423357cb87821b04315956ea2a718748a957c98cce1d0a416c5510c4206ec416411f823e05ca8fbd1f723855c263049708af8f024c13057c5900a470abe1d17d2f7d5f0608c9692af7f149494b57bd908e47fc9ee57b58df25ed2bddc52326fd5ee631291dcaa0f541c43057b7a2fa4b5aa93c7c12a4d5ed62e58655108e4954a93c8752a4d527690a878f10e5172e2e5949caf6701ec12357b1811a0182bd7d69f10e5595e0b9816f00ae0262426d6571099284e51f8a2f0a4a284abd6c12b08115eae1e984deaf5312e425b844b07895e9e09c8f0ca45b1c04318922caf4b043c9f957a38d7e14ac39f54c9808253228d1c7010c62468abd0c52f24995e7e29c873eaf3b1164433579b820a14fabccc52b245d5b6e299836502325b6abcbc73506595e5635f853904f95e4e14883412f015e461f28408af1f0d2c14881f72c6a20fc0cf965caf1b05ac39a816caf170d9cbc4c53b2ba95d76262975caf0f5adcab75785868e4e52bc1c1f3107d5e061b19314aa331aa4a8c577f8c521632bbec6a728e6471aa01c60d022e500abbdc3d3074d5d8e35f86312ec55de629c8742aeef14eca6e576d899619f4b85859d2eda206c32588590d8d5d8e29c9762900f10f440357758052009c2bc57718aae5dc2bb9c3652ea15dc69c9829108964f8cb78810b03464afabb7c6bf09695db633e838725e25c2abb5c36524bd5da628b9296aecf1654a0d57658c625d8e1b38742a66710f49995761875657aabafcdad09bd548e30d9522adff10ecb7f575d8756125abadc43b279d5d662a8861f07be20c2a04c55128115d5e2629755a38e5cdeb9b845eae1306ac213970927f15d4e0828370aea304149f9574fa3fa) (ReplayFast.packedGroup 6 0x138c43085af22fe1fcababc3352d95549e354867d2621346e37e862503e220c2688c3592b1621d440487ef0d52549c34a86050a1e10c4688867d0996154c363842f1a3616542cd8d01283634b2a93c4312a4e143c69557238a6e54e2b3bc67f2cc154de35482f101d21b2aa99c6fd03da17dc418552786b21aa433d82fd2ced4c4614686fd0a3210f49885157898e455aa0bc67b2a65500e21784311a092d762188b5ca61b1bfca014daf8aaa132c33e86a90d860a3437e84890a3a10ec26c983924b1365e986872a9adf51c429297b694b30a3418b883703da29621a6c60d0699115e19794172d96115c6cb887a944318cca9b487bae462d6222bc32f2eae5b2ca0b84570d8607b4b31953124aa184c30e862310f64964289851d0a3235bc5108cd09b2f0cbc1ac828d0d52549c3db87af05f619fca8382b494430fbc51084432fb128866d78d9714425d861e097ae9adf14646b085011add5d5e19794172d963372b91c34b151d5c162f58264ad971aa433c85c6ad1b146496e553781260992a0bd4170cfe115c1a794818a1a2d22a0bc50d282e5202a83c0e305e152061a784571691505e19786a906b20a34a9388090f5e0bec15a80ef0d95115ea83832f0cfa505c1ac86a9051a5ed4b91843d08762d646688cc32a6e33d422b8ce729024f2aa9bc32f151e07b4a98861d0c4633bcace8ca0aa0f0d3c33e832f06b21aa414697b52e4610f42838b4ca9370f0425f5415969a2d4421e941496eb188c5ba4ef383da3bcaa38c6230a4a1caaa0bc6a90b8f0a341ac949b0e16171cc224ef38c2e54c2751c6c10c5a163a73bc6c1077212d2403c217044617b23f9d68d062d1e762a894c324891e1e2a783870fe5168e303869d22e60e4c2b981a322d64afcb1e80cb0202036406145a183ee54da2aac2eb1785154e33e975685d70bac2a985550b42154c1a48787198e10f466f86f90b42168c2a986a905d619f48c58cd513ea153c1b08af12f7221d4a0b8b4f020a51323c3cef30b411d56bf097988b43610c2d08cde8b47154c175855526d116862a982eb0aab0d944fa45538aa60cbca388c2d051a0bac1aa867d06a20d3c5428b4f05f654443e087af018e0ad22a9c55328e2462c66a854f2e0a30b414686fd0d5219f42878c832a0e331c21e88471026200440a91c3226e144c9b98cd68aa7541c663843d28e25c1466c981505d61cbc3998701185a0a3437e892b12521aa41aa867d0d8611544fa836715e207c430d976119aa1a54302850f19060f74403951f01f203ec2a885530aaa335c3aa920b0f0e16542d185a102f21e74b658b4f06060becab58ea28f3b3364578861b0d520d54542827b04de1e74a928e9b05ce053473b5761a8e2336430d8c2d03e2541c663843d302a0a3437e86a90cfa153ca8f83dd301d541e283947193ea611c66e9705185a24ac49486a905d60d5433e845506ce2bc4a838cc7087a51c41998335169e2a14bb08cd527561442bb0ccdd087a30b414686fd0d5219f4c035507985a0a3437e97e50a66041c65c93732a0e10ec66b9761192d611e3618750ae0b30b466f98472e0a0cbcb91834f169d5c16c238cdf26d2462c66a854f051a1aa417583550cfa141cb828cc6b08f337cc21c2eb0cfa610c66e5845a9364d72437c43d28ed171e43085c722fe21bac21c3552dd23362c20c59b307f06ec3ce583d83e21c42a01c63328054f862ac93e0aa4318b4a90583b8d82482ab6cc7a5271128e62cd8a38aa0f14bc1f796d92f411c463888312a903165417e9480a8ef51dc2dd85c12a0e1c22c1cc8751e62211ab2cc6172cb15bde31486bd2ded60de3d782b2b06b0ddcaef5833851a1e3ac18d6b70b2560be19485e12f295bfe33e96feb05b4f74c15c5f30e1160368ff843d09de1724b4f58078a9e4ee49c457fd87760e0abfdc6170c4635dabf8c02d005605aabdcc35d2f715d56262867d2ea9482e8b9960d24154f8622493e0ae470bec1ac828d0d461bf4a9385cb2e45115e22b958aafdb07b4a9857e383761f043db82ee9b6b10f421d8db4a1b7112429490db22d14f764338861108e489c9ee575d8aa25d72be7d2ef0f4a47a2bd7c6c10a5a112425a96250b195d762cd977ca4ef20dc93b9244add3185cb2d559d889214a48b4810721b5554e0f8980caa1b07cca8653cfab3a0c5a3c7c1ed066a5fe4927831285d70bac3c78ef389c260423c7c78f05d62f0cb748cdf279e3bca795c343201e1764aa94ef3add2337c7798cc70f1e0bac5e186a90cfa0d24795918b19aa153cb82d69f10e6562c66c56e99de61e3c17593a986924ea29e7c35d13ea2bc40fe83492d493bce66386c31de61d3a795c34905064f3a779c78f05d63cac7798349279d3bce65c84c50d86115426c8bc30d5219f41418291169e0c0c17d8ef32d714f3e193810513e93cae66c878f05d62f0c49589290cfa1afcc138b4f05f627d4b28976319ae4cf45784f1587b65ba23c7cf2b185a2f0c3c78cdf06b20a34354867d26d23364ac58f152f5d4da6361874ea623496443a88470b825ef289bc67d2621436e36083c1259612fa795cf2b198d419e2e383169e57141c175478f978630b41468f2b0a26537466b89f520ce32e4bb197e315e2331c66c81bb0f1e5fb2833cf2b0a26537466b855117860a3437e977d0b363362795cbc313ea419c6638f2b0a66))) (q (ReplayFast.packedGroup 6 0x5d8c9b98afb139633ba2ddc5bb2ec627ec287843113d516ee26586a90cfa10f414686fd0a1e419c34a86051e1215442dd85c121b6165495c885910a6214440c91ff0fda1eb4c0687b32ed2117c23183850af20644946941505f60acc1869506a82b2d149efc43116a94a360d181ab251a10c431e92d195ce09bc53d528d993a5f2c67550db88aa60ec643843119d53c26265843d0cfa5a7c7845067a0ce153c67184311909419e265843d0cfa5a7c423885310024ae4bb4859520ce338c64c859b28363382833c67d0f0e16746444e1196aa2b4c1378a5c939b0bec56949cb8b361e7217ec45719a60bf433e845508ae1aa417584cb0a22272c2dd8cfd29f2219c404947693971bf414686a908ae132c833843d0cfa5a7c409885310c21b2c17d89cd29f24f5c2f989cb1c1d273622b86a9051a384430389cc975f0a3494649cd887a19f422b86a9051a1bf4b4f881310a61fac36386cb08be165417d838527be2eba4e5c9cd13962eb49d58ace9c2319f470d8e112d42505a833c43d0cfa153cc03969f1c36214ca0b4f099026214c3f58e0dae6e4ae26c1cce90f0e323a17ec45705fa334c17584cb0cfa115c35486c3051a1bf421e850f1b061a543028e0d0b2a4ae442987ed0f5a5a7c22f83850af20644784834f16b60bec1594f098e9e3c2217ec45719a60bac265867d08ae1aa414686fd087a143c6c186950c0a38342ca92b910a621443f6980d0f66118c18680e305fa0bc2706c43d08aa45cc1c2845f0fd6204c2a8983b19d610c46a74d838cfa360c95c88532d3e153c70784311a91360e21e84cb0b2a419c7078d490b3610ac706941b1b05419e33e859d0f0e355278ac54f28e6505a775cce90b3a33da751c1f10625138e360949a88af138c1ac845724b2562c6d7ccd90a3233325afcca90a32329a437cc950a32325a271c50706b21aa422b958b051a138c33e8daf16be21bc6664b5f9b5e115c5af4daf9b5e138c33e83590d52115c8ee86230b72562c146906707de32726d7c3590d52115c8ee86231942485467784e308aa184c3618daf1a235d8486d4a218bd628825afd2590fe7337428c8cd089c70d6422b958b0fe61aa48ee86230b7249641468b5f199a14642718b7b8a1632a2271c51919ba138c6414b5f8a0232cc64883ef20cd1fce33c8cf488af115c33e86430fe621cc8ff850f0a0e14345af44578fe6115c22a82eb2a4e141c6888ccc88af1fcc287845710ea21cc8ff880910ee1bf4283850d194e2d7c53f8c7d0872193c21f81ed0c060f7478a89ef2f5e32944188c91098214dc30e953919592d7e6538c7d2d1a32a222bc6c30e3e1fcc22b8a598c1a1d3cc09445794b21fcc43991ff08ae190c33e867f0a1e2d7c2838b792d1a2dea22bd51909c21b0c1818a5910ea20243db887306b21c7c354828d0dfa0c2c22b92d1282a5274b4f82fb2cc2153c77582ef2d72165465d8ce106d606dc75152d190124b4222bc7f308ae1c7c36195378e9e462aa8cca5910ea20243549519194e2d3417d86cb0996331aa8cc5070fe54b465a48cab2cde32ba52cc50d0fe721cc3ad83590d520a3452c86792eae4b443f98a7f10de4bbc541850514f51fce33c850115061fcc2858a7aa5a34b4452c8679051a1aa41ac88730eb65464a9b96cb10de4e2465556cbaa6e21cc3ad96cb27123322b65c5052a6e19e4439875b25de4e2464255378cf221cc3ad887510120d64354828d0d3a18249e597750b2a1b1cb6595370fe621bc48f93ab18f95b2e33c850525de320c2658c7caa6f1a743049775124e4bbc9d58c80aa334b4452c96cb066619e4439875b06b21aa41468b4910de4bbc5a6850516894b4652c867906b21aa414692d12a321fccb6c850b1909546652c92d12db2140466453fb8eb64e22968d6cb066619e422b83590d520a3496882f727a24fec3f9850b16894fee22b86a92d960ccc96882f727f64f4606893d0a7f714045a652d18cf221cc3ad887510121b242ca93cb25da4bbc5a24d5386ee0e8268cc69b2b0529666a98d191aa62964a938cb29aa7337417e887314b21464146835910ea1edc8ff88090a16323496e86432a6d29666688a590a0234661758da294b34b4468c8cd106b21b0c38f874b06160daca8c845714b214049fd4a5986b221cc3df850119ce5c341038a5901ee45a42828d52ae1b21d440497b91965346668c92d1a5a233428abc6a91986455c5ac52d18a0236be361871f0e96330c6d78cb2975305545d44d199a3233442a788730f7e21dc1ac828d0dfa4b440f6831701ee45a428297b6a5a31bf414688750cf61aa42a78847087221dc3f0881b08ae1404b86852d020e141427d85d707b217ac6598c8d25a22a3ab86c6c30e3e1d2c22b835906160db4a8c93fb8a0a19ec43a88090d5232cc26586cb27f63232a8cc6c3060654645ac4d1999a21414146835910ea21cc3df88090a02339c68c81ed062e323407b91690856328268cc5570e065ee45568d1903e61824b8657b98d52132c95c85950cfa1aa43658a8f05f64f2c5ac4d199a3210ac6b057b7991a3c5465056978a6e5a5a6a9d7b70856354abdbcd8b08623432bdac5f515413c563118f149aa710bc6a957af8d5251de17e86caa0cf51dc21c93e50e12144c43084fb0b5e45fc8ee80f720cd1d6628c93e483371d640cd47f38bfe138e9f292ef28ee) (q (ReplayFast.packedGroup 6 0x32ecc3fc52b30f12a669a193d7153154fe315953eafd35b4c8de93429533197cbf48505153161f61dd84beb0f703c42a65689a4a21534664880d0eb64d0ca7c8c852d12499ac3cc65f0cba0d04087832b0bd613eaaa0d541185d61c6c388554b0eb1a745795871b0ea61c2c3bc69d19d161d633b986b09961fd4c39c69d19c561c634e8ce0b0df0bac618554185d62f123fac6a50be6166caa045818be616043fa8708b0db188c2928722b0d71a7434c8ce6b0d31a443775867a3862074a1d53798d06132c3519378b0cb18bc20f5863883e61861e783c6b0bf1aec378585d84da08b2c2dc133090d4b9e2ff864b0c7e4b9c96e542ba3c250ac39388050c965a32b76c05d2dd961660548280b0af015c08d58558c2e4d12c29c6b70e8a4932c28c53b24c5613e28e86ad246100161f083e3000961360839496b097148c97458498d461c8ac23c69b0ae561160c6829ab08714649bf583b850a1a2c42258398a3247dac1bc10722d16096394930510e5605602283cf0841603e22084d1097160361f497d4afcb107c21180930a815f8e35b874280fb012403e57e1814609fabd8c0df01b61aeca77577f8dc2129433a577d868a4c6abb3c0a705015d4e0fe97b0ae670414b4956ff83aa09aaac4d287070e1f8a9b4c43d08bd478e8f19244a66b06ec6784d838df64bdc21f93348aa75b9461c8553020a28022a9c55319fa5b9461c86a90a1a143c65a8cdf0cfa132c9b4850719a610f437d8349289a462c5ad82851b05455e8b28a908aa7154c8ab8c8f0856337a002c0050f0603f298dc1fd020a5cca8abd1570a0a334a8abd157152219e466f93d710c2489c2a997692f71455e2a9840b2dca30e435481f7068a1414669850b19be32d428b931b22ae562498f530fa2ca0cdc0ca983710cd4926a1697532649154e65186792dca30e43548553191e4bbc434886710c2206c41287ef1012489c67b924906820a44bbe82f7238e32d4b858ce90d3a4c3c9d08a91018a5bfc662976727222bf466981fd2da603dc98f577d99ee19e4364971d0b2a33c4a0d977f1989492633c86a922ae1b24365971d0b2a33c4bbe9248af6f33c4924d41b1989471e1a080d10d3e4e822a9cca30cf2492443388090fde471c2ca8cf71dd65edc2cd8607196a33c4a0d8cc50aa65ae434e9156a4931c242f98cf6a38f19e4b728c390d5221a4433881b104a2024b3b86c916b60bdc1a091c70bb2181c98f8ce92d16064409382cea38f5b9461c967716b60d041f28705128625048e381fd0c664924b1985eca38f5b9461c870515fa491467891a904025f2c66291c72f73142c65a539983fa4e62bb3c6790c3643dc1378cf12ece524abdbc59525da3baabd7c43f0a424b5ab86d68b24fa4e22ac4ccd301ee337c651851707be13b4402958910d64e2467454a5869603449cf970d27f20e54a52579f87ba20c2bbfc6790d965df62638cdeaec3476caba858eaebb2a440ca8b5aaeaf0ccc5ad56e5adca115c2858cdf19ee10c464757558aae6092b87c6072e1d4f3628c93cca8771a1ca1d57378d7e5e7a943c687250d351e2f98d46ae2f14c4b8b54198bfa5062923c347248d538601594e0abd3061caf451f58e0a47d2417c68f105d4cde33d9336a71f19fc9c7570d8c120d2c068939f035608d49fc839500e258f2b72c2eb08ae32d2b65c28d2fc62eba3c4d3c70f115a8602d96e4aa0f0d5c4ea515785f62d6a3d6c6bd2efd0bf639d91a50e7d0bae3d6843b087a0bf465b82eb0a0a31fc78ac431197d1fb6a5d96ba8f6706240e847ad8f66598438382fd08aa1b0c26c87ad0ea23cc23d6c67d0f661aa437e828d300e211c43387ac8f67598417e867d08aa1aa4361828d0dfa5a8417584d90f6633d43a8975d1e2a3cc46778ce7108a5b2c42991568f67541c354850f0a0e1ecc2a785510b921fb483388011086272c66647ed990a3324670851525ee18a435e98028f671aa414687b30fd95b2e34e95070d7a18a433e86a9051a1bf442288132efa1fdc3f5859508be5dfc2c78385075215dc24b81a30352144ca6e95d113fd5a8617e8cbf19860bac218850f18fd59862658554aa4f47fc42155198fde20242a95509887a10ec6e0550785fa19f422a84570d521b0c14686fd198a33dc21d84c51e2a33a426c874f1e62211c422881310ce214c3f596b908be0bec1c28b5b273e1a7454897552ff2181467e549da51a321c2158c9aa51b4a349c449db86ae276aa4dc6052ee951de01d8027004a0c1c16754158f7e20da17ec2fd282a0c2cbf286c30a0e1d4289bc599226e542495c4d118c563442946c599251951ce02084dea307024c8c1541588ae280422b8cf705fa1124083949705d610bc651532ba49e2eba97fd06710014a3699592b89e131c0435f84bf29de036a2ddc50f19010bf617e85bb199a1b0c1758f090ea24b8c86dc42f19293c2617e85bb1e11419e3028695099619f43f788091c193c2628789cb886232023f6c6fd0cfa33342658f151992211c40988670fd621443d6845f257233441c2859525fd1ece354867d09960a34b4f88532f5d16ee33e86a9087a1bf414685bb300e1c1c36187ad10ce4f749e3851305d61d4428b92e326e6326a3d6c7090e1a4bbc9eb85f3066624dc49a8ce316aa2a2c9d58c888b770bac354867d087a1b0c14686fd0b7633d44ff87510a72) (ReplayFast.packedGroup 6 0x1a7c51382e92d0e363c67f8b170b3a2c549c4886910ce206c41288090ac64a042188b011bde34543e99528962b2c5451382e9189e363a58acd8f144e4e2433b869f0d32289c17496871b1e33fc58b859d0fe61a4c32b886710124a047018b07162a366e31797da989f1674307834b00ee4e24434881b0ac65a2c1c281912df6102258bc42f0bf21bdc2a78d9b189e4bf458b4cff8a0a1a7c67f842d085e344a67fc69f19fe5a242188d58ad131fcc34986990cae557267fc7f30d261a6434f86570a0a33fcaaec7512f414bf660f9688a49f493c94e4d11a6e6344230fc6a70756187c97e432386465572701ce0314fd5a1e3f997731b612c5658a8535160d4a063539280aaa70cd454855298d4a51be310857ea8a71bf4aa9528d8d4a4a32a09c5f928de4e229cdc141081145f68be92868fe70ba43f993978aa62f3a9afd0ff0ac242da993c2eb177137be34f8c7d1bde0ba45dc82eb184537be34c8def1919380e2ce861b04de524a6f7c7f3191e289c701932726be5374289938910c2489c6f793fea6f3197432b85352a7d4c9e993935f86ca27aa24ec49d0b2a0ea43d65327af4a3202701c69f18f937be07b93f28fe74c9c6f7865d309a1fca6f7ce031bde0ba43518a270d321554b30851f194217e4a7c88671012505c64e4e1786b6385a993c7f31bde144c17489df08ae61e44f24c6790d2219c4128809300a0b8499347f38fe64d7c4f94c0998ce115c60447f3a6be0ba43f9845717814dae1c3934326ae4e5a97ec5992a511fce7018def05d24bf461596eb0fe62bbc9afc2e91c0637bc97ec5190aa949f6b85917da4fa4d0a3f9ce031bde0ba451386990aaa14648be8d890fe545f643085af243a2f0270bc35d176138562d7921c9c07363c701869f15d6289c34f96d9243a2ef2701c2e90d3e380c22b8bbc9c071a7c61396eb13dd2fbe627845717dd37be70182e91bde289c34f938910c216bcc148cae9c131a7c6544e0385d237bc51385f90d4619dc2aa966129f24de49af88669bfb489c9b54def8d320ba434f8cb3144e59846d08cf49bb35da46e9d17d30d9372634c89fe9b631a7c4f74da18d4660a4a3194169b1f1a7c34c8cb29b1317e4a7c4d798986514a2e3c3350b8d34ee08784fa98f314ccbb24c1f83e25ca2608d38910ce1fbc21e83872736151422f4bf3a6124a5a527c52930f1292621d8a4888cb10f41c384649493130c22f43db8df2188c1ed88310f8621dca098312947b10f41c391c3266620043f780ef08c91f8e1c387e328750ba634f869319620ba43498ccf0a0a307c60896870d2628f428e8a4f1ba63624c1b8a48949f293c51385f9147a53e4434881b2d0e1a4c608851d183e144c5f984311a152fce51386930cba0fbc27d8107145628345f99287148f165c5234a3d983e304428986930cba35e41f784fb020e28f260fd6871822147c3498e03085a14143498d3a949f304434986991c12289c34986991c2e0ba46f785132d0e197428e851f149e37646c7949717e6621c1f781191c2a31e46d08877242a0d6460f4da18cba195c412884b0752107c25f842126264bf2608c69918221a4c67c4d118b5a452a60cc1b72bc9304651398750be253e4b4398750c2e21842d787230d5e1a4c5e54bf38d261a7c68842e9ad0e1a4c34f987705d236c470198430d5e3062174d6870d2661dc51385f90df21a7c33b865d17e614642928523147a35e46d08dc9087a499c9c48dfd10d21aac90c8825300e47c41748c1097e7622cb43869330ee289c34f938910c216bc5f99230b11761dcb43869326fe62263578bcaa6231abc98858878b2a165ca0d8e14af771ab4bdd4d6f8d5e35bac42c6170e5109160f5826f04895a1eb43869313f9620e3a8920cb103141429f58778d261a6467c58758d2633cac39c28d278d5fd6bfa94f8ad0f1a4cb438cfab0e31bdc2a797292d1321a49c45687944e1a4c34c869f0cee195c3a896392d0e4934b448d891b62385c701986b8a2e10f4b89c5f92a915a2632b924d144e1a4c34c869f0cee17c46588cf919b6327c5fcc43d17f1493629d924cad0f1d4467c8cf3271221a44128ccf0a664dcc5e58ced2cca2be25fcc5172a912f9eb89880295330ef4ab74a278d261a745138ce494871abc2e34a278d3e289c34e8caa944f61ac34e86930d3e197cc388a990d461554c2198730be653e44338861101216bcc279231085e144c5138a4319925f045fc8d1117cd290ec3a986b153218943518a4323ba21cc3ad94f90be661ca521ca990c4a1554265986b0d4619dc1aa835b06ba290c9bc872310ea4d7e4048bb581e21b2a521ca990d4661ac2aa98430d3a144c5da88530eb653e42f98a4319924d7c6174bb58aaa2a6428e851f0a261a8cc35984330e21a745138bb519924d7e497892d2ac5289e50a8a270cee19749af554187de13ea62cc3d103be16da54cca990aa9312e2f994f897cf312c1758be697f331641758bf8a4cf506cb12972295332a6434e9540953361ac54c886129f25034197934330e261dc2f786570c525c9c34e86990cbe5a1c642978f24cd2a6654c851330ee61c4349869922ab1d449b94a99a44e132cc35987130ee18a434e86990cb62a64b4484cb30d61a7433b8cc9087a45549b1c8670fde03ac2314a99b0d6195cc3898770c521a7433b988126c6219c54c58818d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x5b74b4c832f06aa4854439875b0e1a1c3c34285ff153a0cfc5b44323a42e15ec339844908865f0431a88a31a120c8c3418d5d0a4e3652684c9950a4e25ca451c9930a4e25c2191c513023219cc451832f089219bc90b861d0d561c0c879832306aa4d742f785ff0bda0fa468485271a41228e195832703ee0d5490c860111462284b6e52178232144ca4b865d0ce6110c90b851d2ce20d5490a88730eb62aac197832b0bb207dc9e986832fde4f5cbba88a301394f4e4c489872db92aae386870f27a61a0c300967b155559c608c94972aca26c487952178232525c221867322d2264c4ca8d95013a43cc341832f06aa485c38656278a3631dc635851d0a3e316c4f498371899146e28d962713f5187e347861eacdb5b0c304859f2976591230fc59f0c3d589e1b28c329a77041c8f54719adba47ec38c93bc8a37589c619851b021e54f228dcd3b1476146c5144d3b942e144caea83ef0cca34eab13c51318662c0608c96db0cce19cc5805171ab8645c248ec91d123e0112aaec0312c4d55563438786aa7b5f542ef953caa8721d43d7828706621a240ca82b32a5303b415b469f833e1a7a3ddc7bb0b05090e3108242a93b489c32792d6a9330e541c1547187ca5ceaa37c2870d0a1c42a29c6450e154fee17487030bc60fd4ba353bd8e065d3427d537985d21c0c224852b0d7e5d3cbea53718d665b2a97ec43d26e1138e2ac86c1078218ac27186750b2653bcac24429af6610a2979c3f1011e10a2946c54f2fe5481e2a785f9240e4a72944c5cf28e1499e2738830a313193c32086490ca24622932c5590aae16ca70ace1510c146be434881b28311c9639291af0c8a52628d7d1dd0c7e1c928d4c3352cc545561ac955a9c270d3c1684e098be61c2a3c5c54f0dfa07b43c54e038b26163c1be967084870d5c5d781bb2512090a6f7c5f32cd137ae17494bb0392075c1684dc983be06ba100c29704020cb26d8c1d7060d366e906827a9ae31ab4aa74d15887e313e29186ad22b52f8e30791a8949f1c0cb884a2785d2009c01282d48fe7041498f47ed9aca35c23e9c2e90076009c012969c8d3f068c8d986998b2631642c74647b0de2f1a30fc6bd0c521eb43f6858e8ac7186c2f9870910d21e8c1378841277a524a174c677144e0ba432385630d4e10ec262861f2712219c3f7880908c603b4365461f8c3e372224ec6a70d961b1c16f849c8c3f1a7c17485630c8e1fcc51386570c3e1a64aa285550fa6145462746998c3e1a7c323856305d2289c2aa87d30a2a146c64a46938a2a146c5f1461f85d2158c2aa869f05d2191c2b184c50fe6289c34986990cee195c3a8924d18ea362c30f8deb149e145c314980298eb10bc6504a4f9b165da46f547d3898a3624433886b10121d74c3d96b88c3f384c30f8d8a8d3f1fcc34f86290ac6191c21d82e90d4e131451386990cee141467f86c725e6214c9fd8c8c8d3f1fcc29986930d32195cbed46478ac61fcc1748a270d261a6432b8c750aaa34549468db105d6191c6cd8d9d1861191e34f8c750fe61f4cc06852b0c8e08e434986990cae5f5c08783688fa731d43f9869f05d2158c2aa8db105d6191c11c87d326f237bc527842b1849293e63a987f0fe51f4e51382e90ac634542aa8db105d61aa49468c31149e527234fc9f305d2289c2b185551a2a3624433867710c2489c3f986930d32195cbb4869f0a261f4a6d8c9df144e0ba42b18d1518ea1fcc34986990aaa4a345e38d9d8a724552527ca4f18e9366e29c8d9a9a2b31d43f986930d32195c6e485391a2a366e1b297d69b1f46bc0e74d158ac60ba434c8b1699ff16742cc8cea98eb27c43f997730ac62fb41744c1b99fe2f225f6cc751851191e60d86470ac61fcc174865717da2c645fe920d05d6316a5f6c2e90ac6155457b8bed05d62f225f6c7f325c6158c1748a270d3219dc32b920d2fba2fb4626986b18c533fe1758c3298eb0bac5df4c4f97820bac6154c1b8d261a643a84bed98360bac63a46478ac61fcc17486930d32195c3238afb31062c5e61b82eb1799191e17485630c8e10bc2aa4647962e0ba4513859d0ac61fcc34986990cae15546c4928d10ce191c40492b90d522f043a897a12f322f8258bc6990d261d4417485630aaa289c2b1938910ce0ba43f986770cae4a3421786472cda1a7a58ac5f903e261c256ecc3103e22bd23e9cd9b13d91a7e265843d0fde118c07595548ac75a1c34f8c271b1e289c1748563271221a46d885f90dee1fcc2a786930d3e197456e86a50d4e1f4a56ecd8f144e0ba470485632712219c40487f90cee2b7428a84c7087e49943654add9b1e289c174938910ce202443488251b621fcc34f86770cba2c542cc86c709822b74b398ca52ec62baa56ecbed2ec614e456e976f075251ba58acd8f144e158c9c488691b6217e437b87f30a9e1a4c34f865d0fa73294656976324ce2bac60f8c908ac75a1c34f8c2705d2363c2b18a270bf2153c34f87d31922329c2828c7d2766514c4304b01ad661d0a3e9cdb10fe61a7c32b8aeb18f2329a2b1c5630fe61a4c34c869f0cae55746ce45639c12158c6c782e9144e16742fc87f30d261a6434f86770cae550c580978b0fa52c066c782e91c12289c2ce85f9085e19dcaa187f30ac61a7c6ab9763141d1f4e3e98a188ac71a7c2b18ca88fa71d4497145638cee) (q (ReplayFast.packedGroup 6 0x238c11882650046058c0944ecf83da1c4273dcecf15f9244e028834f12252746b8896ae922701441a480510e2e045c28486630aae2d6c61c8ce9311e2a44c0b859525b5238e2ac855d05f307640e6405180a20be477f48a596b65e6467442f98a123ba4338865b114a39ec17c82d3265a05340788ea685f30be45ad48a58a12039c77442f98a120be477440518a12155c0289335001e406c4718e5101a614344e8833706662294489533580a21e1c08b894116b62a4419897b318711e1eb1a8cfc80a35c2c35985090bca19c42ab85d30aba196c16882d30322250c67487870b2a372408b8cfd0bf20144b4582330fb209b467b883d1da7185431e4787b11e155c67485090ce2196c1698a270cc61bb437884c12f66034461c8cb50dfa0a34343874d0a1e141c6478cd3087a1e1a73ace751d1215f47414e7f9dda3b4c1738e7e9d9f15642ae823903a23b3c1b5988d1da53b3e11c85e50ce26284767832b2ce615642ae81d10aae33a499a8eb906824c94bae58a18ab2157411c81d11286250499a989106e23b4a767c2390ab262342ac855d047207447678aa30ce249223dcc6b30c420d5c3dc56cb80860c1a9dcc43f0d6a4ee2937c04306012a8eb658cf68a1349bc551850900860c0408b86710aae15742ad834f0a1e52441d2450995461424937589f879a61bcabe589d8aae156c28085050749626e0b0826ab12f53fcc37c50b07415d3e3738306ad0f15642ae95789e2f0f1478b4ec59e2e15847624aa38aba155c55181dd035e045c937d74f17072b243a68f3c95935a7467b4aa399ee5a74c4d9687312e5d3c2ab8ecb1e3a3c1c93781170a1e1d3c3738f2f170604f4718821115462b22937d89b2e9e3c1c78e8ecb2d0e625c2f285d30e921b9c7978b83027a61ba5c1cf070ce2196c16b926f1cd611745c1589bad0e626638b874cb12f14343a658959e7a3c842b08eccb127568c7595687ae9e155c79e8f212d0e3b32c48c111022a47b2c47d39719f5623699a8afc914b179433885d30656048c45257b38bca19c4bd95335a66a2f3ac45c15102f9621e61c8357179d5d3ec3f86e52e9e33dac41c5570ab24ca2c3fc1e5060d605ea0c98172a2161e61eb81e324c94ab62ab855d255961de38b8ebeb0eb388c1ff8ec2b0e33a741058ea6b0df38c411a8211152101464a180250bca19c42ae855b00a20cac61c83351522032c03880208b67155c2ac81e50b6561ae71383ff1e0116ce1ea85b2914f388474e820d1d2d229611a88a7114a58ca094c66f0bca19c42e9855d0ab608c409d80710252519ac24d419301b1f644339164b00b01c411a563596b625042ed85e30ce2174cbab8337187258d454858038f5233f2760c385090d39867608eed055e3982bf9c5590ab612bc1e357ef9d72158476a57ddac660cb2bedc47d2db15f469f38352af6758cc19555a3ab463a5aadbd5b71d4d56e61eb93d4955f0594adc4aa3955e0e1c55157a1807a00dc331866f0ce219a432d813302424b0abccc19515215d3e66f85570bc6174c2ac85ad26521ba41ea95950862323c09b84089dcb3b34772820d1c655d360a6817cae8f3b3477d82af1cdd5cee09f82d0ae53198c33786710cd2196c0a6814725855c462ab855929670104a59570b8ab233c2b6dc12106555b661e994fead3b155c2ac969d19d15b2e57e826f15215aa628a8cd29bd314546f4569d8b2e33c2b44c63b1dc95a1e2b08ce8ace7155c2ae821f255b076c0d74eeb9d6618ec74e47b18aae3cf47758cfa85670a1c34481ed032a4ab43d882b2ace31bbc1eb92d8ac4f0f5c2d84da59b4a336a9f8c2e92fa24fc26d2c5551b4955462aa8ca8a92f0f741ef8c7aa88317cc90153eda0f23d9c106908aa7c3155466d53d3a37a50329c6caef04de2a0a90bc6090b3e59123edc3d50fb546fe35185190cfa59846fe9550a26f598436550f389a21baa70dc2c50601375621f938c9b8f19e43fa4dbba286103c7e54d958d7e11246bf4d8ba3fe1d6c9f692dc9a43188cc244d098c521af4b934a4b879e107a4d9cbcd06ae2bea38cc3cf296e12bc00e83c28a37146c28e85231bbd146e6e385191b750c8e28d962706461c6452589b31baa147470249b38692043c28989b30a3a264c4ca96dc936726c44d996dc8e331c64525c5071c3528ee35291368e331c641f791bf13f51c662248a4b0a2628ec08c8c9d0a3e26c44d98e051b3e1c642aa86bb19e5292e5258119292e13fc702851f1b15292e27f8a4a947728ec28f8a168647589c28d83231a4234226bfc02d006212fa6b3c97312e200826aec28505f61162690ccf71476147cbe98a169a13146c1918cf71452147451d4aab83564b62451c6672d510c8e28d8cf72c4e046428983232aca558c451899322d23422451c51302325594ab1851d13610c8eb13851b06c20c8c08c851319d63484439875b155626c44d988a295570464289851d0a3e2aac4b98971114747ecb6e832f11452aae08c91691556264c4ca832f2db93486690851d0a3e357490e8b1922d22c426aecbfd22d22faa690cb29243a303a451c1190e06228c5558d770a4e371ca2093e095570464a4b84431555228e94e851d0a3e50344518d671b2a110ca4b48a38e0645a49f08d7f0d363572191c1190a26485c19184fb07d2348445189730a3e26ca690d2171a1325c428f89b09147) (ReplayFast.packedGroup 6 0xe841e980ef1e4510d62f185db00f6108c5bb44058aae156cc4f408182f2298459f8e1d0aae156ca7f83a507f21014710804900ce1d8c3b6876f0fd2020421a823929923baa70ec17914c212045b9ce532b322dca59fc5570ab60f54c37961a94c329840bc4a77866a1c2a530c5e30752176c03d84230052198c2f286710aae174c2ae855b026e5664090813902666274030832b16ee0e941d0850d006e010402197a100422984103823324ae5d3406c814f0e860144720804900ca52a4aed4a618ce2155c2ae81af29222984a2e8b3f1c39298670f8e5d1caa08445308aa7066629da5bbc07b0242179409c85e300c262740999599005215742ad83f90a16143ca7f80370082010cbd080211cc62ddca508e1e9cc70fe433185db0bca1ff492b974d01b2053c3a194a11c8201425bbc5570aba06bc70e865b0ce20b5c2f2832b14c20ac4a508e22967f0ac4530cb3f16ee0cd45304e61ad123cf2720ce2d1c5e15147434e2b80a2198c33785590b0a12fc6b28d639ac63a1a6fdc40f1e492e0e3409412891b3ce42a28f32837306e45c1848d091e3a0a5c1cf23092a3a12557d4a900c909c61e797f282f309c4731802502f22e0c6fd8e13155e02c4093813d257a059406d4e138cc619bc0168031097537ee5c1817909562aba471c8e319b52e0e1388e6317065a3c5574b8382f209c473180250bc61794557802d016256ec0b291ed027a0182557ce8104e2398c09980e51d55238e2ab85591bf5238605891ec903f02c45574785805639820bcc1791e3609c4731854911c505e61388e6311c609c4731881f1d1e03c477895af1d8604fc09e81791e0238ac3c282110eca570240fc271024e398a138c27101da3bc23d3c1d5049e4822284c2532bb109c62848e931dbe09c43b288e1103e57043d3481f8aae1574103820d291e3b0a138d68704e11e9e0908e8e84e309c40718e8084e31dc41388f0f0f4e2e0c76f8e13103e38ac73d8e4102c6094c04a801501b5207e5c18edf03c2031433885570aba518440f91949cf71dc43d3807c9c2715642ad80410146029c7208e2b2946102c2078f169707176c2f2826d1c2609945c1850904e23c3c2f285db04da384c132816302f9384e1388f0f1c2603acba68eaa9c2700fc18382711e1e176c07580ef1d563c640a686e701be0dc4255922e8f4f09c47878ed504721e9c76f823d1c82058c06d8015012a2e0e05085088f4f09c478787a717061cd47904b8383c2198c2ed8e7b0e751e9e11c8371170614260758eaa84e33b5413882390a1208ec7208edf0146535a138c7a71d263b7c79082710aae156431d8e131e393ae60a5817c9d273c840f08e7bae9e3a4a709c6e50b592e0e0a6814b1e1e14247204ac982721c72513c6710cb659cc16995be91c704cc75548e1826e38aa452c5570ab216b23d8c10323d914262ac855d047209040e88ed4859b17942e99804825316642cb8cf280a3280447082cd00a20d542ed85e515fa14240948787805600bc13545098bb617942ac91912b7e098a094c129059a1e1c5e780510bca155c2e985590aba142417087b11d7e3b44ae588a48f630b345138c39025217942e9835324d204a467e855719d217e416687b116b514260948cfd0aae33a42fc82cd0f0e2d6c5138c3911c201441aa8afd0a123ba41a988e30f6309b467b90cb10721ec2471c5db0bca155c2e985590aba156c1318231039a238c03b80431dee0e84ac64a2780a20d542f2867123b123865e7805106aa17943388357140230e44a1894111c10b365e7805106aa14242f28671144e0b341ab8a011872250c470d89106590b3657e812900a20d542ed85e50ab223848c882630e9a0b32489c63d10723822470c5090ce2196cb9d82d482532f3c02883550a12198c2ed85e50cb6045c09488e118720d5cc478afd0dda238c4e8826291c3157408b855700a20d540948f2b0366196c5e785090cc6623c45286ed0b2a2382094c12912260d2461c491380a20d542f28671064a30e2094c12900a22f3c1ab811706aa14242ed85e50ce2155c32d8afd2d62384a470cebd1d960b844718eb88253045c2ab855d03662a445ad88a5066261da028cbcf0252244c028855719d233f42fc826d065e4a74434881919ee1ec62ac8cf12d3a3b4a166c5090aae156409d85ad0f6104ee33185570ab2196cb3886ec826315642ae81d5039904a673d89130bb61794094826511c62e0a094c0511cf60b343388509025223845ad8eed026204ec1b685e50bb64acc2ae855b011a032c010413182620b36094805106822d6a098c5950ce2142409488e11cf6014433185570cb62d6c1668eed19d2623c3788ac92fb604c4ad148e1944e2382776c5090ce2196c16682d49593165428486630ce2155c32d8b5b19d2623c4a082cd0de20b54bed80f12b190b362f285db256619bc33885590aba156c8c882cd04ca098c1b6808d02c60574a334129922633f45648051065e155c094834519d22a448d7929c9cc300942ae855b00ae02cc010413b8bb6179413188e31e2504a614e85e50bb639ec959891300a214242e9855906a62b247768cf112823bfc11881290276564c73088e306da058c1324eff8bb617942ab85590aba156c8c8959b036209941318ed70086520c1b682e7078a058c73a4eed8bca176c95985090ba63bb477b836d2b36))) (q (ReplayFast.packedGroup 6 0x23324d4d315069224f24d0c431128a228445389c6928b10dc28c894f132619ec351855f007600f490292e923c2541492189710b6e25124cfd41b1261264e2858992929f142c4a7899399b625644b6c43119e5253e2858437004e00a44b689a9129e284c34d8579136e175c30489b10cf222749eb88610b5e10b4c1489690a2647bc446496d886e1a8c4b6850b004e00a44968a130d3615e4304899312ba226c4aa867927ae219c43088090b5e1b1c2a298289327264c21889c693271a8c01280290cf24ecc43388611012489c36392810982121c21c844308825a344c549758a3260a24b6c027005216541c6892c92cf147c69049638a3e188caa749459326506c675488b934216744cf48878a9e49e2442c20f216510de21b8941110a38ec443978b1101221e0128029007a195c72048859c7622144da8975085e33ca442c50d127a19e444284410cca1404013888712d2258c4b3851525d625148b3896c910f22143328501110e144cbb2888b1119221e286893d0cf222142208501004e221c4c6899b1ca64bac8b3894e910f143449e8501137a221421c80290cf21994013896d0af217bcaa4842f134122164de8e3b004a00a401e848709ba5d8c443888d0856142c44249bd8a02143449e8e3b0cae19dc34d88812ec65d942898e5312da265c4ba89bf137a2692729c98d133625a44d489bd887e5c4a4b6c8812eca144cbb18e5312da10bc4de4e53a712219c43587f90eba394c4b18967098e1a9c731c43f1caf126c72ac0e50a99394e2fc89212a9a249271dc6b711025e2c48c8e3b1251391e21f8e458be65452721c5f30e1d390633286bf09ba121a71fc3ff2c6138e683882b1211910de21b8e39128138f609691689c7338e4440488b8a2e222a71cc6b72c725e2cbb28c790e8a144c6a98e39123238ee21789349c73266c4b489b1136e38b634185f3300138ae347939c9c3f03c48034e1d81265904b334437927210dc6a9890105d6239a6fdca1312591a96352859b257110de21b8d53807a00ec01c891c8fd30d1c3f44437886e0d244a0812d0ea2511221bc94106c6511c0fe8325065248ac333810f0a26354c21b93e0913f17e4300889e886f239c49288cd086e24e26a9cd530fd224f26a9c93d0c6200e4004803b007a284c14085b704ce098c788858d0399352e8c78262939f23fc46f82fb139d311e19f9290974f1804767407d80922abc03e45278a4e258c28e89688a4f147c293898c973b2e744cd851f12cd2e961e284be973b1464292896896ef07cc14047f5acc21fd25b9c38722bd29862f9921894271a54a4d48a786a21fa60f9860d2b891e76017802b0bd6177c13540fd861a03f23c2c3cd1aa5142608882992d2512ce8dc940503911236157901089031acc3ce443785f64ed21c4ced705ce3bda0bcc069070a3b142be97ee800300041c4406982f256640bc8b3f00d10b36051850880d312340bc80690052155c2ad8a131e5e12cc3c284812b6a56bca7f83a51c5a049c020804307f23a4407296051d0a1db445387e9027e0b3421b863b05023b823c2d5d300d112ce509817900d2156472b8a61241e12cc3c24a61891a29845098e2d00d205e472b80291e462dcc1fc8b771d220394b028e850ec61dbcae996232b5e229c7228ec7027e0b340b28f030422274a5bbc069024e574a5b9c06902f2155c2ad83a50902574a530c06902f2155c2ad95b52ba5284e079806892c3028cb21448d891a01a2470c1e52479229e01688e08f4f03cc3c2c0e51d091b163d48cdc8b674f84654448d81e610d60788ef4832f3cbc4b08f2681031c5c3a8406980d205e4acc8081024204dc099989d032d10162ac8b9d16ee04a42ce8ba4832f028401580290cc6176c2f2855d0ab6284c0be802102a2052c0a992a90e8638ac79680ef1cd10206034808102f200a433185db0bc617943388121026e04e4c4e848d080a38e40308e3d065600dc02097a11c86108c8f6817d029a053c06c8e3f1c8e1d0c1868d65081a311a034c435010205e471d8069032e1b942d9419782f2020471d8197058b3a940768e52832f155c2ad80690902586a034ca611d2e00ac01485590aba2dccbed8eaf058a3a7436280690f1a03a473980b123da013c45395791d32065c14e8481221d01a63c28e8d0ece155c2ad84812b6a0e9471083f9009601a2162ca610f4e028c5b997db1d5e1e1401580290aba156c1628e21009e0084058839781d239ca162ce971d1a012c74c97db1d5e03d40748ea51ce607848da8ba707f20e5c887829d058a52bc1088ea6974f155c2ad848107491b167528eb30cc6196c26086c50de22e9a530ca611d4a56646a54ba79dd633ca530d5af16e510d60408eb502f2566421a4a13805619bc338817d1426052c061443582f22cfc7258a6108692dde2ac8ba7173929860a99600891b155c2ad9896886b4ad479e848d11c502060bc8081086a05e453094ff0ab2102c2c284111bf6010401b807b026605e401486630cde19c4334865b02fa284c0a78137258529860bc8559081616142088dfb00f6155c2ad850b026e0e84bd0804121e1284e080817c8f63102c28f8a12886b15642058585081e3ab2040c179010210d475685572afa1564907858500f6176c2f18425096639cc24080e31ca5040608087b0886b05e40998137080a39942ab855b086a) (q (ReplayFast.packedGroup 6 0x17442ec893114c20d546a5445b88b6215649e87e98a1e245437ac929086224d222dc897032a153c15a8437066e4a74434886710c2206c3d7915f11ce1a2c37c86af050a204c22d82b68d9323340038437126a1fa449686c9122a183c37a85f1004600a420483e507d2246490189248fd3009c0148e2a8d9324d436486f5914e24f2364c54f056a1a2c21b86f9085a4d0c8be891910ce16542cb89312836239c49086af28a911763438a3c856b0ad46a986c91bf61172364c02711f2459c47588fb086223d222ecd53056a24d4364845d12591b2621b8029000e009472780390076081c140893d0d924554445890123ae2202364c437000e21cc3df875b2352459446684ffa526240222ec0070d2200a401391670af2182444d843111390ad615a8d5308ba4e2428688fe88bb24a422e8873271214344d38029000e0094727899923fe4bdc285895c88bb10dc0148007004a393c22e851d05e613fc9c4899888bb10dc35787230c2e24d215acd53086e0ad435780070052009472788610b5e24d430b87230a020bca22cc51d11190bce179898d0a32262a182c90b088654b2179c51d0a46266a15ac0070052009472788610b5e10dc47988fb309e23d2003c891000e1fa44848437127219e435182b505e62394bfc8867101223ec2ce941701ea1b22179c2b5000e24243f489390dea23248b28869103650642ce88fa856b10dc49c8457120a1fa449c84370d46001c2a786f9121223348b2833705f60a14bce4007921210dc3f489390cf21a8c00386f9005200ec46e88671012243418282f3130223e446b82fb066e0ad436542f3921a237443085af10ce20243db8855086e1fa449c8679000e009c014890f0aee15d432b865d0ba20bcc46688dd10ce202421b87e9127219e4351845911be1b2a22cc7e912120cdc01d890d060a23744338437127219e435186f90052239c15ac7af05f60a1422c82b508ba3bba179c6a311e2260c46a89870b1e0bec1429829036e1b2c28982f30982035424784b912f5243e46e886710121fa449c8679086e1a8c2ca86c911be2334486c8dd10ce20243f48437127219e43518007004e00a417486f5121a15dc2ca86c901ea1b1a486c98111f20bac48648dd8fd2242430089390cf2237242ac7e91212180449c867927161fa44848601127219e442a88dd8e160cbca3b87e9121245944664855886e1fa449c89090d46001c37c886710aa2374496485590ce20244348825086e1fa449c92150cf21a8c364885505c2239a46ec551004e00a42ca859b0aee0ba447d898711ba0cdc6ae4909912e24d40f984370fd224e433c8023004e00a430b85f3121208c4ae2826d065e382443488190c7a16542ce85751259242644887e91272183c304892d24fa2452450c6170be6553a3f4c93d0fd2143c48a47e9927a284c496893911220e1c01d83070072239c17587e9040e0a0445082fb119a241637a89009143008c013802921723dec10690e88fd310dc1c38023004e0bac3f486172da2225c13681f30c1a08c23f4c90f0fd2228246fc2fb11cd22460038d52911724648f489208fa70f749a240078a16001c4c9894f086e23ac22b89050dea2344286895d0bf219ec3848867101259bc4aa40078a1a001c3e9894f1326237c2ce855f11165c5c44848df929e264c3e9892911be10ac4bb48df8b3a10dc9d988610b5e259c4b847d3929e157c21b871f007600f42db874f004600a47c783ff227d1bd614887d2800f253c4c9843709c2237c00384c10dea2e746d089b08deb00f44a7899311be001c26e84c10cf610dc351855f00761bd4363885910a220942d78909135a16dca0d4909886e490c90a884b10aa144c1aa83a9036e387444646f58b2a1664a0d89ac800f19ec21b802500521bd44b4890925de3754430898d0b5e11042438657000e26b490a8c6711e9001e00383c12e464d22484c437004a00a41ee86a3136e1a5c24384390ce611044c6852309d2201443c872706aa23d422b89a912151bd6012802907ba188c9029345136e263434b86f491bf237c4a2842b0a1a25da46fc945086e14644a789930d460094014803d1342237c1aa872710ee21d4439881b101247fcb468439138e16542cc8909090e267c26e49098d2e24f246fc9a1128a0f744a789930cf610dc3518025005226d469089bd0b2a38ec46f86c70d921304484848705d21a5c4e74909886e110448448df886e14644c986a3129e1c7c0128029007a2164429885110b6206c8ff8dfd0eba5064276843901ee237c24384c109ba15340bb9697236138ee97b9321250126f64d08437129e264c28c89450cf61a8c71d968d1bfa2014405885110f2490c49889bd098e61ec3654e3b886e264c351894f087210fc4de8e3b1c82490c4984e4190ee21d440d8809138d38ee4c9894f0b3224c2690c9a1086e253c4c98519128a1a8c393887710ea21cc40d880923fe5a3497b8439138e16542cc89bd1261271e33d80250052506436384c1090e237e174869711bd26f621b941b1213242422b88f2936b26d40fe84370a320f744a789930cf61a8c0128029007a21d4439880923fe5a34276843901ee0cb432f84870982137436385950b32267a4dac9a1128a10dc28c894f132619ec3518025005200f492189311352197c3398291090e130426e941b0b2a1b1c42c881b2832) (ReplayFast.packedGroup 6 0xf94ad04115822a5d4a232c68708c926062fd95888fc717ec3f145818cf216024bdc35726e125de2fd96cc92e314749bd446187e2118201ec2e90079008e1e7802292d30d94580495d88965ff24adc2e927412566174939292ab0ba4a8142d185d20b4216bc2e905ad0b4e17482d2920b110448249538a5636524a7c6590cb6197432b847f059520be380882e92970ba499b419b82fe066a4a2c6f7300d250637d93dc927b1aacc0c493986824e4249ac5d9268124c630a92a0925b1b04a9f492985d2464a426c685109918de37d8636924b19eca85469d8d3a5bc2490c5e32cbd2476017923e923314648ad4915800e0f5c0f19272922715bc1bd846f2c3524464ff890f93ca0cd44e945bf8eb61efc14394fb0b7e0c4a486c0072cf60cfc17480d1021645e40cf921e921738549774909800e1794bee49078ba2175c21148ed920e23b44a4845712b62416018802d09a21aec25d490181e62ed247fc03302f920768e1881d250d23f662587a5309d23ee1708ada883b107420c85ec85ab0ba416a48f98956037a47ac30902f923ce479966119b6130c51548f3943628642638a1e89070ba4241910e91e301a41ff8e288cab083cae04317887a1abc30b83592d3e1954a8f887324aa1cac272831691cf0774163955929bd121623e83d309be135c37086d70dd2588416594df08961212466c4410d764a12464c3ab28f922ee020803f0b6922ae049863306c24ce244fc0070c661b041e0859323064bcc0e3921b257e036425f489d8cf21a145c0489793f610b44f5488b8d4e131ca0b48818d761a4487948558bee07ac13782128fd3001c33386731afe5ff4010479baf620ba418046f586020c1c17497b08b8f0564965446785d20a5416b446183fe024403042f3886210b4624403d868645e201dc4670c86118201cc1fd04c500a600380452ca6078c37640278c5a5b0caba96bc804b001c0168044804712bca5b801d078d002e34193092d5900262e885e10469001e01c8023000e22ac4808025001200ec1834009805200e41798007001200ec0e4803d126a250445588e70d6e0a341ab802705ee494c49897010c521b9439e8369249a002a013c03d000e22ac011802591ce21540148025004e0b3c197924f175d00f601c8900805300e44808023005200f49cf892c807b225c01e8855066a171c42a83351116215401182e9125a24e433c89350e16186c137889d10d1171e011803905d2009c014892d0aee167c45d8934807b21540118027005217bc213889e8017001c004800b007a595446493728073171c011c7e9127a220448a8023112e001c45588cd0072165437a89350f3624b201cc9351116220446687e90c3624f448a86850be6008c44b833704de244a011c007007200ec13f8023004e00a430788d7046123ae207914491bb3f3489d824121c922064408919085a10ac4d848d78bd61022462c26f2ce922a6342982a91030bcc4a088810fd224f4003853b11ae24d431788cd0be62374462835512721adc45488ab0be6237c48048c5800e5f8c46288fd11be244246ec8cd0d0a1bdc0038027005200ec01e827d06ca5e5458086570d421af435b8997134a16d44e188c511fa10fc2bb8551050a06ec42289bf104247c246bc855000e22ac49a88eb11ba09b413785f3119a19fc0118027112e08b446b832f0c121c2c49688670b3a2024b3b88e691d724d446687e9000e24f4455890111ce23962f988df86ae59a246ec93510aa233446e88df11161adc2f983552cd22404aa2888091bf21544668007127222ac2f98685000e002401d861b0392239c17d86a9267a549449885952e0123764668007004e00a401d803d11ba195c35e86b70b6a15dc49a88ab11ce24e4a91892c91bb580c46688550d0a1bdcaea97cd0a2624d4490892511ce10fc14286b5305922a631780070a7609f4454966911c9235e011802725352356a88819522fe4672468d0fb1ef2084485b48bb800e22ac44b826f1175232629c83c29177001c45589311202239c121c1f10485123634494008563123488882b1201122be1ef91c92ed10bce3f482f2913b206401380292eea15dc2f7969091370ba48bc42f385e624f2246c2ab09191bd601380292e350bce445889d05e5149e21b958a88b31d6cc1542f385e600e401d803d123a24d430b86832cb6239a182c6832dd10bce00386f505e621842d7850b115e487447542f38dea24d42f9861730564e2434282f310ee20642858007004e00a4457895311a20e349cf85953042226a179c029004a1bd449a9389305619e422c8e4f0c7e48c417984fd060a613c4a54459804e25648b389be860b26343568007117624d491891df0a4e11641ad830491231ab444843fd866e17fc2a78195301a457c8b288690f3220c41fe8214914f1ab428e954e913b0d744734725866a1c92448c51d0e452236197940c9117001c45545c785d24a2a27fc285110d116e91884378f4a60aa15ac5d90811001e445800708b613fc62381f3056a10dc4738935120224f48aa87a50b8d222e45384fe8b8f222c01180271c124d0c19790c3122913fe003845b056a10dc44b88e711161fa449e84ff0d5e171a445c6870d0624b4509893c8d93185c31e445b856a001c21b8039004e00a401d803d119a1a2c364845b125a284c34785770af2167c49e89350502)))) (q (q (ReplayFast.packedGroup 6 0x19cc3e9950523c21894393835515b24f9c5a1925916710a8658d8887093614042868df1088219cc21c850b0d0a0a846048b231b7a34c428e85ff25de4f94433886106aa16bc39185c10c4a211c590828727ce3192150cb1b110e14042868df108d2110433284390cba142c15082a50d561ab421b851925ce347c31f8d1c886f36e431f8db6854b1a1448c82a50a3a0aa469792ef10ce21842d787230b82211c1428c06855310dcc2742a58d0a0aa2150cb1b0d0a221c22084390a024e2443085af0542613c15282a9923232da152c5010a1611044438c5d16350a8658d88870a0214346f8844108e2199421c850b18ba4e2443085af10ce1fe43428919128a0a141508cb70a3a490c3918613180a16341d4849f01d2125a150c945050e4e24434881b10ce17e434285952e1a506415282a905422d8c631834515712d8e80986e52009221e25e8b1b0a02110421c850b16c50a96152888696c732e45e98b8d16c61f4c30b8b9697a71a146278cc68c7f167c5ff44bd97a6110425e863f1636142c2808cc71256320c5e1852323c2496461683410ffd2f4e25e8441197118fe35786ad17ed12f658d84410872142c28084bd0c7e1abc3568bd325de2184913968d17e931763568cb718fe272e28c92e6897b2c6c28084bd199a10e448c86810a3219cc238850b139632241a593f923c224bc5e2890d24b230ca4e5c4390a3237f44308665191217fc8f0870f0e46490c1978613139630cc3ff97271265272e92c833514d912f658d84710ce610e4285850d0be6272c28c8dfd2a0a246443086810e1e0cbc62e84bd14f631b619a8c2298bb4fe464249cb8a1614044e54c098c7e1ab46de8b238a32456c9e692e71a452c6e280850d0882142c21c8673163630245918c8c9813147428c8dbe97ff1d343754b238a02143428584390ce6110458d8b23100a5a346684b238882143443c8cc30d5a1c9c39192430c26143467783550cca19cc286972724e234849ed4b1b9b96378469e86ad17fe0f74591880510f24d14393862506aa2cac9f39270893714042868dd50a1610e4339844116362ffc351849b10ea21cc43c87f923fe1d7459184c71cad2ffe28e85231bc12c8e6f092dd1a79126e351849b1bc2148c3de87270c4a0d5459593e718da115c609449b8d46147439187270c4a0d5424d8b2327ce302224dc6a30a3a1c8c2e284c71bfa13a440588010a9a1fe4072849a963736fc6928dcb2d1a201443c8f1121660d543128b1b27ce317422b8bfe9bab14042208dd5196e142c2808e550cf221cc3ad92ef305634ba72ac6790d4610e4878851d1caa1c8c430946aa1e314046634e558fba19e435184c70a3a126c9b78e549bab19e46ea84410d4610e448c8cb8a1d3082c1558a5c965f187430b8b2ea1cb0f541d1c37b0745430e0f081dd045942e61688293039142ce35185190e4516fe19985bea00f1d149714f7b885e2ba2797c5c50b82607a70bce1715b60d645714f2dac0e0ffca6c4f2b821e3a62793cc8904de2b9a792c5570d1e19d2791cf110a324d52790cf110a325f1278ec5191e221c9c3948805285d3c6e40e936526651cae304964488fb11f4b0545c98d5e3c4440285190df210f427485c50b921cacc1d88729e33129c29e4f178d7213441df84bb02b62332789c6b926cd3c4628c88790e4e21e43578519310a2f22787c7852b9a5dec25a4a1ba7c2286a706c4cb1c192abeafe8049155d3c0602980789dff07e4038810325513bd613796c49de31becbcf4eef8d9e3b42776c6070e0a17b48f282032e1e0082770c1dd06013b7e99291ab0532298276bc687267d3b56b8295de9da70d54a084ed1816a034a37acc2306662d12080c14d0de9001e00381009d9f001cb194ec5800e5ca2761c0072f653af600393789d5b001c9fd4eab800e55aa74ec0072ab93a6600396989d27001cc0a4e91800e5292747c0072f0d3a3600398308b47001c2d14e85800e558a741c0072db93a0600391809cf7001ca9a4e65800e609a729c0072ee13906003974a9c77001cbc74e2b800e5ada714c00722d5387600391fc9c2b001cb42409d800e0272701c0072cb937ee00396369b2b001c9d54d5d800e58f26a9c0072ca5044e00381129a97001ca804d21800e4e12633c0072705312600391fa988f001ca274c1f800e45ea608c00727c52fe6003946897e7001c95f4bef800e47d25dac00725812e7600392c29703001c95e4b01800e49ca424c007109129de003925c94c3001c90d4a3d800e47e2515c007243d287e00391ec88a3001c2284a19800e469a010c00700410116003804494273e2410690c680bf017c1fb49cf8e025f7a4e3c10506ca60ba4e1c1cf275a076437944bd991a27ac00389c3191e245c9c286730979270e2218c81088231fc28a8439122e1ab448c86851bfa2d1443087ff065e0cfc387860114f51ffe00393850ce64e0c19280f706aa1ffa0e5c6310c52072a4dfc5152a9926f63438c10936f1aecbbf49b58df64bf21fec6f707f926c614893f0935b0ccca3749a98dee481a451c6731145269e2aa8bee934b1464a1549a18df6307a4cfc685261d266e341980093331a0c5f949978d062fe24a2c681128924d62f48934890b5f6c242489f8a6e227a4c9c70527310ace19882b2931b180453b47b18e3e1ec24c5c0a13115261e2ef8e029307) (q (ReplayFast.packedGroup 6 0x24428d3c32f0bd21754119866d05a6522a8cec1370266397c19786610cd612fc25c83cf1afe19b42f485d510922c040ed82d3046a522a73ec7010dfe1d3272fc1330272397c0718e7ca327145c28f8cd2a3033adc2a48f3aa2f7012c1ba8f2ca2f3174c2f18408a2ef103cb1187772c2145be174916b858219d28adc0491e5943de0888149277e00824f0c43d237d228e14c88a293af27841ae89d69e4710f47914d5b9ab62f7c6af90f7160d455e6798431085e342a89bc62b0e0a0c9462386672e4d44661ca8020a1d3007cb4a4fbd93ea10bc4f64f499ea6038c7a44fad82a251427bfc43114f52b262e8858a942719d495296f4875b1d1435b868d075a2b242c5c73b02aa1cf21d6ca13075a04843a286b70d1a1bfc0be92570a1a04cc09b8139008200fc01980a10e3a462c2e885d30bae176439d873d00c23dfc37593290d1a1c7430685d90bae17448c5958f289a0da413291b30b16465433983831ab93dfe019803f274a46dc25084a7070635741804a138a1a1d1435b8a129edf3edc20791029b7736ec208840d1f910eb609087450d6e1a3437783ad08ea284e346850f0272462c8b743ad8e8a1a3435b83ad15921cf21d6c7450d1a1adc37786ed265e1bfc89b817d24ae04e42868133026e00fc01980a10e3a462c26b85d10ba6175c2ec860d0b6212249178061236e1284253838327aa3574aba818b2ade08e44688a131f5a0eb47c48f7f21d23dba7d6cfad1f7a43a47df43ad809201941d6911901da4072509cf791f6e440c82f83ad2b81234646892cd142544de3a2868d02aa4be4564c5d1159144468058fd981ce3f62443c1f1110d43ce79797bc8c4f18040f586f707be189c8798831100621a496b864327ad43ce32786412a9143c60dd8580a1730e542bb506587060082806c43f262e5eba802c33503da1804a2983129fe74dcc92d816106d13e1e61b883717993e162ab86090bd91c960f687249eef459419888670f5e0a1c2468685032a54a23e8c6170fa11f5617497408fa307b419a9530875f0dd43e887d5299a0eba0d6c18503593db607780f301ea3f82238c5e30bb6108a1c0c4710a22114c1c0813d06f610227abc56f2c7657827aac02f03162af40e48277060e169402247df8ade57a433a844121c91db63ef876c84a3060c128802f07aa15bc8d98807147a57b2706c3c326a611142434dd58dee5fda63cc67d1c1915e6a5d81d92171061e2ab85792e7a006c0c3947e94a7005c6ea4a5194a2294a55ec18b03992ade9628c79078d2ad607680f11f9d2ace38f8ab115662ada558cab50a3214745584ab5957a145455a4f0fac56121a5fdc6af0d561ab45fd4ead82d605bc049853c954b41941ff8f5694f310c45524a5394a629e272ac0a3008928fe7f58a2581ca3f62511ca23144a28fa6f8d4f501c1378684b854b22392dd630b8b748f631c7c20587b10a863f0a6eac0150535202e405854c9b9718ac54a4dbf850a1abcbde4db9805e07640224a9b98f25a9c1cf8a9a9b6f4be42898f1a862f0a3418b4d838d0e4c426b2c68722ee5b4a697c18703652356143833111a9349630d86190c2a2c3a559c52315652e4e727878511992e165c985190a3a2e125c9cb8d0a462e1a5c5cb9b172614545c54ba38d0e1a2c5d14a25944a28ba442cf87110a082c1088f76910b22147b64d23965210b45854d218a7a054c48345658d0e159268fc6b51b052a962168aa498774b4c8e14b2d842215845434ae58d76603a535c2f3284e31aa179c2f3187e10bc61d4a5ba0be18ec8364a35841a3e12516d543309d288e5118a350a2a28b2511c51d0a32288a3c3c5d90ba21e1a529ca5306ba29aa528ca5114b52b7e56f8c6f182a0d5c5964adf95be2b941ae8bb295bf0d6c1ac8ade9537061c2bc4a958d722a5201dc38500752a562cf976095272a4c54d887115291fb66b287ec9a3b11d4bbd4c79803a007c14d4c6588a653ca539c04309ad1fb66b187ed1bc5296e539835714b529461ad835914a131762de864309d1313e34283331485302614981ae980b11244e74bff869253925fbc3f31d592f4e2c2976e96c70e140344b618a623a125a1c68d0e8a4b9259cc6b718f12c8e2cb941896431a9c4118809281215fc24586c682230a640888326963719f489b4ad9a01a40141708ff295730bec35486ca939755bc2c78785298a121a0ebc1d70391234e1c784d5090d221e30d882a83af075c0ec86ec8fff10f4c3385450e4f0e1c978943a8c7f3c3c3f4449f87fe3d5224dc3ff1e9d10de0ef81e505a90a9634092e885430a8466f82a10a16323c28082a1093610dc24f82a5053a1a146698c392eae145496f42a5893e10dc24d82a505421404238867308722f3c6698c3916b60a342e08945065e0cd467493f9152110de150850d086e33f22e0c5ff2a264bda21bc2a1128610dc24d82a10ce6142c2808d2119a6323c97b880510d6280408287f3264a455c5ad44bd82720484633449f8a1a0a8467e42a5854a126e22082a119890a96150850d19fa0a841528cde886f0a8466f42a58542142c2808cd30a2a4b9c64742a18882142c2808b1b097a221c15082a50d5a2d844e58b84854b0a8425e8501169a110458d84bd110e0a8428c84372a0a0a945c44437887237f4430850b11a62da42f9870f065e1ffc37a42a59636221c28c84bd0542) (ReplayFast.packedGroup 6 0xa9c3f6887ba23e03b4811425fa9720b5433683d504be12ce25985b50b5a00d41ca8d5c8967199c1ea97271aba0ddc1ca934b0b25097e136921f04be496212cc23d1a46096202ec05d1ab9096611e84b3069e39f412c46cd8ad2184212cc4b306960d3c197823d0a02486c3808259057e47f43668b63088221ec77c92c70a162a865508a7b150617045404aa184de3c9c57785c115d921ee2598259057e486c380823d01a247f43668b630a020d2c1a7832f0a1621ea494caa108622b0a43dc26d0cde111422386550c620644380859510f600ac0d19219086233744948cd4834715ac0d1921f004121ee220826106ce494a32ad1b30b3e464212cc4b3069e0d2c11e859501a20a7416a86730a164f041c291fd249e09642d5887b01a20b5433886730a1612cc1a5834f23fa08f419785012782493c12c85ab0c22486c380863107aa57b42f6878503b204e414a86670caa1654136925d04b61d0c93480db1eda3d2410690bb01e241da934d78902ca481c1068f6d1e914976339867105d2098439a83671e12494a927cef91efe10c479342598966034416a867323fa08f49e083d50272142c338866724361c041a5834f0caa09b4318924f0f0a57b42d886110b2617b412c9259815636e243dca87170621ea929c9f513d627fc4f885c113e5493e338826d0b3e15a41ca8abd243e357401592b30bd600c4aef923f9256245c215891aa43f07fc9648264a43712cc1a7874c896708f42868e7d047a034416793a30ce6142c280850d03be06441498955238e19542ca826d27820f542b78f572bc21e14af685b10026006491e874d2caa18a49ea84b30236050c05095df240d12ce04383670965481e90c91f5886210b464b4655847a1954691c6e523392bfe57f8d23160547660378d5c9faf3f5c864ca7914f53f5e1378f27085a2ba210ec50d1cfa087232ac141047a143432a8e7d8dc61d4232ac23d043b034416793a30ce6142c286866d03be19c49e0856f07aa3d5caf685b1043a08ac2f686290e9908f613680d108aa08f48fa8e7d14b6481c31d829d1f1e409405780c90efa1da4ae08655041a4324161912c9cfb18ec73e823d01a214348d4920923b23f5a90ccc8d2e1a32125b1c2e927822d8c33a4fd79fae03a480f52098a1a1d3438087510d6e0bfc8d4958123f24f0406d80dd02f6053c46683cd80620f340225207826e39f28fac1211cfb39f406891f4a3fb0d3c3a851fb957a464416b51ed8e02037439794ee9cfb39f411e91bf8a1a46a273ed1bf01a247b431d8e7ca3db18ec8ec8fd4a37f18ec11e91bf0a1a2f4c8cf80d123d92f4e068874d0e022f4c0a182b90ea21adc8fc80dd283e2d8c72751f985d2033c5b194ee97a70ee42e380b90882580c06d93c102b659445e951bf81a246fc8fad19f0c7647b60759024a37f18ec11e80d105d21434285874d0e0247b401691bf08821afc9e0838500d2273ca7782c901b614e4bb783cd06ee1e146ae857300de015402785d114321094b808584a3db47647ea8fe8a37f143406e8295019e0e1403491bea3cb057cc2b5181805e46028ecc0e301de41428dfc74d0ea21b4438092a4a3735d9404c51b1950e09bc57951a98dce1d428c0cd5d0042060c16b5115afc61d42816c0ef01c640b27eac0e501e63f52512c0eb14494186b40807114554056499859b12753fd681280e320ad08f631d823c9f7715742e986712c920b527cfc7010adb15b406e4f4d8ac208345434f3581d6038c8154ef9950a09bc5784e6d8ada39aa1dcc0b901b908f611e83b9212a0344736415982b24892736c0eb201139ae37884d101b90ee611e80ed01a203c47f4439b8d525b949cb8c37185630b4a828c22847b08f41cd813901a240241dc80e320850e6e073839b05d203448e380ed1cd639b48c08fd6873708f4076802f04da03441748e6d1fae405475c8f9f047e0ee41a581351e9a01f41068fed03a64644a5d82bf2366561caab917307363aac06f43b9805e255416780db01ba074c8c894bb02f654841dc8044847b08f477c80d101c6402277cc0e7047b471c0688ef920123f5c0688ff51cda39ac1368eb91f3e08f479a9015029a037c06d911506d93cd61aa82e104c22b6a77ccf35238e09b414e845501da410c86a8ef904760d5475c8fbb04c22b8ca83814520c202bc4dd94c101913ae60508eb8a34f385c57e519d8a1a1d4288ac6bf052a507a79ad1c71e6a03b477cc2e91dee3be488a9043230305341b680df01b61afca774f3584da0d54076904321aa08ec77c8ef715b609840a591211d170ba406d80df2f620a5422389cf0e9d39f67f480e3205d2e2e3048b858d1e45ca32ccb85171517a62f48e7d230117a673e85e90cb23cec38187010bce17742a287ed1e6a397e52584d68cb317a438187010bce177479d854514461fb479a842508f2052c73880e31d1517a62f48e7d2f4d17a673e81330cb204dc19785e90baa495c11987050dfe244232cce5f0cd619846bf8659029604dc0bd919d008a46a48d3830709a61baa8d3c32f0cda0b4c8d3948b040e532411c91af9c9a01f471a51a98cd619841eb83d109694676197866d0bd217548ce82d3234e532ca45519d865e19b40ee90c305ae522a72fce5f065e198433584bf09720f3c6bf866d0bd2175438286ff026604dc8ce8233234e522c16b81dd1d56))) (q (ReplayFast.packedGroup 6 0x5c344fb406f80de02140db84470882037411e825901a21ba41caca25205a3faa043c53d0fda2262037c085047a06dc37486d504b20ba428593c1167e021c3808a13052a01bc971836d2ede12ec29c80da86db0f541bb87850b3e0f12037c23d010a06dc36a82e90dd24f0459f80d10a16021c3808a1305260ae44ac83d503ca0964136836d1be23834b2a85b1072a48fc0228e911aba1954787806e86db1b5417486e927822cfc068850b0e02284c15c82c912b2140428696390c624bec29f836d028608b436696ec86db2cfc1b681f300ea4acc470436d8d9a5214029837706f2108a043c23d010a06dc36a86e927822cfc4ac83d501a2142c28081e504b21434136856b010e24141b6806f028603dc2ee8e91045a4ca45c99517033e3c5cbe585428bbb0dac1368f571df24b1c55188d10be6185c52890a3226a151c3b08a8280df02140db823d03ca1ba49e083d5008a0e14068850b0a1a165403a806f1eae4b1c16b8b831aba0e548d8436d810a06dc11e81e50dd24f041ea8087120a011412c86d5167e15ac13682e906da07cc03a822d046617543ef436d836e021c4828259010a08f436a86e927822cfc286856b12b20e14068850b03ca16541368f5705ae17740a188d1151e2e0c543859f072a2af41b645dd810a06dc11e81e50dd24f041ea8905008a143436a8b3f12b20e142858595290a01bc6ae8377072a0de4aef85dd150e2e0c49445dd84122e0c6748bc50fa230ba043c259010a06dc11e86d50dd24f0459f856b12b20f5417480d10a1609b4043836b249e38ac116856f0592067ca5d93290bba272a715d3c10a020344095807511c25fc42a08a231133408c07791468ad7034415c8f352549021e36a86e927822cfc4ac83d501a2142c28081e504da2264a8693292a2e15ac00e80870089226659f8959070a14342ca826d01a23d5c16b8e2b028623445478b83150e167c1ca8abd11320db66ae810300ae0db41304e2b81a23d5c23380dd05ae19b428686cd167e25641ea826d0256521471585b1157a0e541308053234a18cc29e816c9c570f542cf862d0f0a57b4211853d0fda1b4e85480eb20451956055805702850afe7158382836f08f4c3f8085836e11a404241a38c62195413281a3295902160428139057d10dec1a8d5c873717749ea42bf810a0d2c0db91c704b208f406882bf086e1b4c1cd850b1fae37c63179851284510de042825906960afc11e81b707ae471c06882e90a1611d46f8839b086e0da4333925b0e7a16b42e8956c9be30e6c21b8667249a3f5a21bc2e9086e465c2da4a3f84de2be21cdcaa306d6385c88b80ed202d0afe042823d036e0964068839b1e524aac77e8f270ce237c40a082bf069628fa794c39b010a0d2c12c80d11e520a5415f80db028228fe13689d327da03ac51f4f29847a06dc12c80d11e510e6e042834b047a06dc8e382590a1a0344280850b07364aac79a8f27052a1a7a793c6d307ae10dc23d8f250b610e6e79386672c723d24c47839b0d462f0c5e68bc12a0a2ee27a4d88f19f22a3461a87d117953c9e1eb84370b6a3c9c79ace7101d63ada794c3d7086e16d477e8f27aaae1372780d7c72906577a029cf0100a600cc6ae4f1f8ad616c277ece7101da3bf2787c8ad04de2262724ca2310f5021612c80852556255406e80d11c923a5680580e3208939260768fd89a474154071902286eb1fb41ba4c7581da3cd2550d00b01e23faa34fc0dd2222038c55a9044810f01d40a180ab00ae021c08d4375a27a450c7e58f8d06ea456a2b5c62d2e4d02160688259238e4e8c11e82cf03be06dc1eb85b727a2142c04285b50a1a0a4c26e97cb0ad6404c31cc0ed222515ae2b58a850b9f10bc53e456b84120cd4179408585d24e8c33380d1059e08f48e381df036e0f5c2db85b50ce219b412c80852c724dccaf793d10a1a244431c420998ea3372042c26d04b206dc11e83d701a20b3c0ef93a30cce16d431697272972142c28085b70ad64f441498955238e143410485cf02861374755817d06da028404282671aba38ac2f583828b9f09b40db823d07ae034416781df2746199c2da862d2e4e14042db856b0ce219b48e382e90242173cb764639a026038c82445cfa86e01122c3c6670c5a5c9c1de8dfb2fc90826333862d2e4e4ac414986710cda2554136813702565214780805304d235742448e2b07060f642f583ed04ce0d5410484b3a02603ac84e42098412097e5428a7d085629ea104c5f70412623c30b825f10ee562c3948cdb199e145c64f425f8c2e20c47248e951e5245dc78f41b784b208f406882e9036e1bbc78786670a160b549d1843706963d5a0dbc23d04b214048e3850d04da03440db867308820b549d18437065e0d2c28582a1028204b412f92c715423be212fc441088e111433786650cd658e431882fd0a7e118412f85b50b5a464401b81a284bf1994684869f145506de11e80d10a164f04a5c82cf0696493c068823d04b214348e385010a164f0459f94b9059e0d2c0a08139025a097c36682d50526199c141866d07aa58e431882fd0e7a0d54259826d03fe118490f85ed0a7e06dc2c383d90976035419792b113a617dc31c82f303da0c4c3e192551062173c8c4926b1799097e36694b905aa0f54927825f0bc2177c319862d0b0a16d42d68035072a3574030808d0a86) (q (ReplayFast.packedGroup 6 0x1e141288761204203d480548e18ce219b401595c31bf65a823b0c0ed01de4472128c7510e9a1bc431883d504a24f522c3c0010b0e03444708f6d2041161e000850b0a1a034417487510e9a1c0435b86f10b0e4e8c4aa82cf0ce219cc9e083d50ade094496c878527d5161e00082e90a1a1d443a686b70de20d2c13d863113a21c0406885870ec247e43be86552fc51f5e7b68e1e8efb1c041b38e8a8ec33f547b68fe48b0f0004174850d0ea21d3435b86f1069609ec31889d10e02161cbf18c7523f219563808e8b0a7203722c3c00105d214343a8874d0d6e1bc41a5827b13a21c041b38e8b18e912f61de9654893f1d847ef443780ae057408d4375897a08862c38cda842f03ac7a78fa1202e3fdc120807c80db088cb9c4001842e10dc110850d042e46a40368121026e11d403780d1053a11548018f7914b602bc064877d0ed21f5c00042218a1a085c0368137027211d4234850101a2272c18391a90152272c140827f0472081c92b8e9d08aa134426a86d718da58e41108e3f00fa392c72682c8844307ccb7d82352bbe34841ba421780de034410b8221071743b407690028443085c03681392746199c4aa850d00de034417487511cfa39ac4c58ff901ce3f4210bc06d02724e8c333847501a202a44e5828104fe4e7c10b83d71e3e245210bc4750a1a01b409c80d1059e4e8c33389cb042e02a413f92572c7225548e38121026e11a428582e90dda02a474e845504423f6c7a7901922f64072110c4550442133c06e80ed1d29088626e8b0101c600b44a3904d093e23b210bc0a905021d443a684d5042d01b6068806f0caa14348d481a307160d2c06882210286272c23a939f0caa531428691a9040e11a422a830709a21b5c1dc85dd01d63d3c738806d1cde0b22036d02520323fbc2b0806c9c7f38d471982c89b573e3c6d5913e844303441c5834b1396195428691a90442119c18384d101ba26ee51285dc8d3f3f344dd906c8cab11d41c5939f069614340688955059e069432a83d71cfa16dc268869e9c1b1de47f9465587160d2c06893a30cce255428682e90ca91f4607587d0912f225c7f54c6d8056395221bc1e52c390e2e286843723520e2c55a4001a1fe0ffc0009606956b01bc06881a2954303ac8454437871601bc068843701d603c47fc449b805e011221bd07f01da3f7a1c5c4370502126c1c586e92dc50e2e286849b235210dcbb380d107160a0455080eb1e9e2ad4068850d235239c423a846905d231b415d838d2026409480c8b2d1fdd31b616b92ad0ce92a86286849b235210dcbb3838b05023d9c5508ab58dae5b8a550c50d23523adc23a846905d250a415d838d215642748528b2d20f1126e21b976701a20e2c23a850b0a1a0ba422a91c7274625541678667052606bc2af86551cfa23848098f4f2032126c0368c6d19191de6b1c86312dd9195677e87511cd6195473580eb01c62ad4815438b886e5a6cbb3827b0a16140428680d1025a2a8428691a9025a08e423a80d1071614348d4812d08ea0a7422a8e0d015e03243bc877d0ede1da471f4e0d81d6416a550d69b2ece09ec11c8475154239f4706838b9fb63d3c7d09019137652a41c54e0d81d6383271fce3f13763f1c1c58f3e9c7f3d6c7d38e3f20d1383673e889695435a6c23a8fbb1e2e2a841978e0c9e2f5a6c13d8239053a115478b80eb20b602bc06487790ede26ec7d54f179f760cbcb4d8e0d8ea21d342688f9f1c193c068d687ac886f03440f084371dfb238455047d181e2402a21bc1e301a210dc14a8667139607843e88e2b98ea195632a8fe101ce3f3a706c74d2f1a494a6f9c0ef01c63d4a10bc0a904fe2c0492b82170c6200bc5d497649be31d343a886b72f112e0e8d2963f06d12b2607180ef2079294680080e91fa128867db94a11ef1272e0ed81e1059d262e07180ed206d24a617482ff0de124167a180e31ea123ee218842f14052386075889781da425a3efd0271f4a588c82747d185d239ac8fe476181c640a232ac0f101ca3f4a2c3c59b1be512f68ab859d280511160758fd4886f076c0f082d4836f3fc47fc8ffd036e23ea12cc89713d908f680180e3207d06de7f882411f25068e845808581d6400a037c0d105d209b411e8259010a07940db86d50dd201bc0d1834b0a1604dc090822d2cf60aec0d5819f086e52ec1cd8445088e11041508df1097a00dc0208d4b159205f225ec5b11c1a59521cdd3c116c60f543c2839a886f048409b81f3046617442e985d50bae4acc33a8a2b054201844c59608834701bc042823d036e1ba428086d503ca0964286859501a20ba409c81a3258e3c3c21b84871c9e19cc15084bd05ae37c40c8970d236216a47558654886f096404281a31df201bc09b81390a1608f40f2826d1eae23447bf41a380de04e4042823d036e1ba436a81e504b209b406882e9086e121c067866b0ce619bc22282a105ae58e4318873d02fa262c01981a2886f01bc09081370272142c042823d036e1ba428086d503ca096413680d1167e0f5423794e11eae256416b84670cda10dc4828eab0f3612ec1bb836d08c2357221bc2930b0e58e497d817d0a7e00cc2308a61086d161e1ea87610b3e545c2c380868ec3483c3b085410842021a3b0d20f02f6463c0438a211e01195629f82fc8ad716542b589fe8bbb3fac07190308ad7) (ReplayFast.packedGroup 6 0x1bc49e0817b03be48f205cc3ff207501b6001800100de03445288003000201bc564405385d200040688053090e1104067806f0006037405c405380de000c06881a30006014c05580010a1a03443a8874d00da032407483d51b7103a635b8929079a1eb48fd40c980da0e14034846f05d214343a687010ea21adc33a829300a6000c000850b00de0344074826101921b941ea82cf2bc2077c2b783772caa16c2064c00300de1434000846f00a603441c2806905d21d3438080c90ea103a6068874d0ea21ccc07486e5059e077c2b7894681d303441c2806905d21c04064c6b70cea5cb45e980b9888a127a043c5490a964412036c0d100de0004001846f00a614343a8874d070a01a435b812d05d21c0433a82b92e5a01b4043829501920344037800300da0e14034846f0a1a1d3417487010ea21adc33a82b90002014cb968e8b010f0f540558db904c22b240db406d870a01a423782e90a1a1d3438087510d6e19d400082b92e5a0f540018053015636e4286874d0e6a142c1c2806908de0ba438087510d6e19d400082b92e5a0f54096829512b2000c02980ab01a201b401680dd008a16ac5c9406d8e661cd4bc6836904ca17ac212806480a704ac0a0838500d211bc000850d01a20ba43a8874d0e021adc33a895900ba0bfc372808700a61eb405c91fb00d9014e28687510e9a1adc1c2806908de0ba43808675052a04ac029816b019319540b84053870a01a423782e90a1a1d3438087510d6e19d400080030282017417f80870592142c02940878062021a029c38500d20ba4380867504b21c041c280690c5e108c4838379298e014a05cc2ff052a1cd41b4816d005a03744668087879a0ddc8ec406d870a01a428687510e9a1adc000800302820174372850b04c218c439a877d06ce0994c0785eb2bce577c032c8fb13e90176174821d0de1011e2a494da803b29ac1ba906d22760c34896400384a2078400080d1003a0484054925730b209fc001802b18da052c046824f2d0228ac9e0838f00423574061400384a2078400e9859015209fc0f98239040e495c090967b026e04e4000850b01a20ba414e845500ba121c339866505420b5cb1c86312f160d9c0cf9209123a28ac023806d010e01f403287670ef629ac796800301923e447ca830d1f2d021e5358df31e823d141868f4680db29ac036807d1f46038c7cc406d9eb23e0c1868f8a80bb09440f0801d30b202a413f81f30472081c92b81370272000428585010a1a03441c2846f079a01a402e80b900da48f400995172bc215a411a406d85d201b404340b983c20c1c0f09859015209fc0f98239040e1aec35b86b923f602e43f6853d1f9601f47c640b9a4ae599ca468420810f46bc33a406d85d2199c10d405d81a21d443a686e50c621eb41b391fb04d5007612881e10002142c28080d101d2007401580a32d3609fc1a58e91049e094cb40944700ba050c02b8a2b27820784051827f04ae093c4a38785070a01a4b4d96810056015c515825304960ba403682bb0446021c330880706f2017c530841d012602e43a084b71446348a043cf350ce901b6b40802b00ae28ac16b84672df6199c2c391e50e7a12ec20f808680bb093c015850b0a0203443b0822920c223849e0401d872a03a412881e10002142c280850d01a20ba402e801d042e09ec13f94c906964fe4019971105ae050c99485b700da067c35c81d7073619ac150890d1c19085e00e805d072a03a412881e10002142c280850d01a20ba479a8217090e1994337844105424834b1c82fd301614fc126824906da0b0c036877902850db606882d7031e0d2c096828108c200cc515421785d211bc59f86750daa5b2200ec0e904a2000406882e9088e15cca64850b06da09ec0d583a1003a081c1ca80d104a203a40f0800105d20c1c2c394bb0dd6177435b967f042d161e183888101b915ce1ca80d104a20db4161814301d2078400085012d920ba444086eb0d6e1ae48fd920f010e577c31984210bd6626c2a0436d80ba03a412880010a16140406882e905ae0d2c1b68447890e19942c343b981de408a1b6c1e10502010413d82e92d92220437586b70d72483c04395df120e15ccaf6405d872a03a412881e10002142c280850d01a219b433386710ce60ae414982bb2782050c22396c90d9a0174016879b0772056c08188cd183e0db2366c27b04fe072400480331d22251a02ec2bb057219b40f0805d00125bec7aa81f31f0a251a02ec2e90cda199c3388295052223b414086cd0066262c1b683770c6601724c5c6730cce12ec0438dfb2bbd251e1ea878527a923b6b1c8779023615a400c95168b0f1bacb64439581d209440f0800101a2029c3b086732782161c1ea80250729161e333844783c20ba410dc6eb060d03a6068821b04a214343a687010ea21b440008b63088e110406e858701d203447ea458784360944286874d0e021d44368800116c6111c22080dd0b0d1d860a0947b05ad086e28682510002142c0f0874d0ea21b9433993c104362f4c06887611faa03a67f280e91f9d1d86286874d0a1609440f087510dca000433993c104362f4c2c3c0eb2059086e33887012ece472c9e58071043608a431885ed06f257b401b8d5c84a30ba406885870a1604e49d1867300024f0433886670cda0b3c4aa89cb01521434c2c827f27a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x446498041c1838255d4128846d05561ea49638afb19ce30dc4d98cef03e224c2155d2bb15b218ec104c0e3208d079e0a9957504c2052447781e7064e080419490f718ce34bc2f5949883cf2d8c5d981c1a5da161a066c06f026204d40a481530e6a1cb4398853b0a72242447d919d0d2213541d68a51019e05ec380800303ce00bc8c782ab2dbe099c0e081ff1456111401080cd16c6291c3d48208855707442ae818b040219d4235846d071a0aaa6c0cf7120710aae5b18df30556348419e87a9085e36042cb8d869be718ec5804d21ac3e40e2067c06f026204d439a87310a7614e448488fb233a0eb452884d502f61a4439681530292000c036827b050209acb6f803503b607042ec85e50bd607fcb228a2b019e03340018d211aeb2d8c6ba8dad8f52521a6bacad901da410488682ed21a534865b18bb3976631d62178bba9767302c5d98a711eee304a1fec7d707fa10bc2188bd087fb302c60983fd17ad294626a8153029205ec001832f06a6080463a81fd14a2099a63ac1d1000631d49768d75032234826bac27b03cd31d613d80030366079e0f38eab17a7246c47bc42f125523be47b842f11dd23ee03781350a722424299853b0e621cb439a817b0a1a5dac3a884d517a604e409b88fa845708acb144bd382a650140f98a5180da2ea247dc003067614343808bd311f6294411648fb8a1a000c136850b11f52f4e26a86912b061cac0d081a708d657d414d413580de467437184d109aa1b3c1d6976518ea2f4caea954502a20e8468497011d56070c09a80031a1218bc212912f14c20d4c69b924f046d34de3d48a40826b01bc26884d50d9e57540a883a10dc65c04bb294bb0c5e34dc09a94c7084934de03781390459348e2eb972497a701bc8ce86cf075a1a440988b932eca000c691836517a5348e3a185e12d4a1d0c2ed976502f61c040018469024219d40ba8a53013134863cd8aff14821a1470488690f3221548644c75a33a1b3cbb2806f075a135426886e302f601b413d970118ea57540a883a098eb5dacbb2800317a7142c2c34b93827201ba5b1cb47085e2d3a5aec5f30be2339a59fcae904de29f2155d0b521f20aac8754b0185623fb40719032959b010c01b8e9302a25752523c23713a318ec4e8441da2ae336a098c1310a1a1d4426880de8263291c0984271986a33b45e58af906ae53da098c06f029e0534380919d0d221b3cbf185db1cd903266d684dc80df46fc064827111f2000c0648271095604c455a86911212578c39684750e6a1074b25874500de5c0438081650a7614cc56685570ad92b3600181b322b2242420e826114a306442858d250f3629ac520833314a104c6064827109562424098422381d6088a484c6e32c3104c623c80c904e21cb439884750e6a46743a288f90d220e34255802d0e02000c0b2853b0a661c6406e87ad017653bc2e985e51212142c486814106a608c4136813104d623ea564cfd711f729ac3cd8d2511f60ccc520422381e2088a55ad61909ba010c1e9964b2c2a1a6c0d84a6f89a24672528c8fb0c76481a523c50d1cf909c6138919c80bb01747ee8fe105563f8a4e8c2b1218926a62f985f72f6909c606486cf04e2274247dcd470f362bfc17981f1148223ec43488190c7a29144d48597292e332a522d40319a92906646843119b92746bf184d10d221c044e5c5db29e109c63a284d10d220324001873323da178c138850b083e037c4c5c367128f0d942c3c58715fd2436728879a91f71a1470448edab7e076c10f93590ce91b1e363859b1aea10b469b48e5843e09ea470c3d72475234e302969490b3426483a8f65165a427a403c05723ca1064ab890648faf29e4537479b96e210bc5ae409f813e573c672477d8b3a2b323bdd08f211a42548388b2d1ec10f1e0518c6d04ea025404d801900b60f1cc32437781ca03c41bb90368ef30064b7746c785e62dc433f86c710b2214c40c875b2dc2432c6ff476184d2492c26e46cd864219d2336c9d504de274a330d7012b0a465a32ac421079e0e822eec069045a389476d8ee3165a3aea2dbcae7191a2ee461188df1689161e2c3842d177632845a388e51849161e5738c8d1772308c4728b44888f111c522859b148115ce1f284228ad30b8c176907a893f571c29d9596888f167452340c38186287a222c55b251d027e2ce95aa809f027c02791b9293d0db61b69028883b55d468c82d8879b062c01043a18c5e109421083ed078d0326064919c87371ea496343958e021cbc18c8674871f585400f8183297d0dde31d904286db18ec81742519a5e06cc2ae867484533f7c31d8fe884473fe431d9008843b41fc31d909480df1c0423a846900dd086e1be83c2842f294c08d41b796a6165c5a840e982160082067c7010cea48b4c2285ec81931b9c23c8e2a80df56fc0ed97e72c2901b601781d50089017671c82ad055e41ca029d0bd055a4312001c06d00a63ae4067806d00a6143475c874d0a1a1d4403680030002143403780d100ba2f4c06487d71fbd032607780eb21090176000806d0e021adc8fc80530056027c027805d05fe011406e84410191017600086b702820172067c0031569032606882e916c6234c6ae405380a6000c000806f01a2441c077900280a7014c09c80010a1a0344174806d005a48249d18955059e199c33980db0ea2) (q (ReplayFast.packedGroup 6 0x16dc0e782b509ae0e641e981b50d8e05045b1822300b91b1e38091790ad90ad62db805500de1cd439884d90dc61b9c36c8745039e38aa133ca6f0be62f320e7d3a514e60a0452385132c16135c0be814f02a64d341cc8505026e04e415a81cf04ce561c46b41cf821a073c363490d87d60182363cb5d1aea29ba0e2cdad03891986641842f18f5191e36c93f31d863bba2dbc06f0b6e1362230cdb904ba02aa1fec41d0d8e10c42178d071b8e3432086c10d05a50ca61fe909a856b0c9c53b82b50651043660482ce80ab043403b8054871f2c5c65940c38ce219bc061412f9aba0b4a02ac06f00aa1362091c647195901560868a8d00de1c0436786d9274a29cc523838f024604bc330890d0e66118474e86d90d9e107c21085d70bc601541f695b11dde02d49c0802088c3013c1ff80b108c1243609187012fc657542ed804f016a0ffa2dbc74504b214cc288438f80de291c9d28a730e8a1b6436786e70dc604345468701098201c44868559269a18a43d6970117322e2c33094dd143e2adc1de85b701824604010838f038e531caec84248b6f351c38085111d0655ec1f7825d07ce16dc5208431197232a49b58cd4956f01bc53986e3121a5c0433094dd0f5a57e400f95d104b12436086812b0cc204340378a470e8a1b6436786e7151a1c0409b85111d062e34399890d07de0f9c5258ab730c92436371870100de043436c8661151a1b9c3678137171a1ccc5cc8a73009e24340b68258921b03748f6801b12aa58544864b99aef62e1ca534b8d8d9e0434aea804f02e209625b6c069159b3944ad34a47806e135a330c06f148d1186bc6825887ff096406e816c87cf0b4c167867104550436546806f0e02136436786d907fe11f426b8037021a183c20485e32df60fac1f38eef016a067c010410d80de13649d2810d0d9e29cc330827f2eca2a341c097e31d3a118412c4661951a043403793a514e613641c097e307fe3a7423086e30f5a11f45c58745045a06445229207067a165c33043ff80de13640868a8d274a29cc1c097e30db21b3c3738acd171a050c1ff827f24565e0cbb28a2716d90ffe546806f09b204349d28a7307025f8c5668b8d0db21b9c1ff8b93a3da38aa5c6c60f14e64e94b05817d08120d9c13f83c2959b01bc26c810d151a1d1436786e7159a050c2888107244a38aa566c4d9274a29cc1c097e309ae05f40a38acd06ce09f413f85110786294627d867305a6161a50fc24d04fd118621098652b620f0a1c0c63104fe0ac2086ca8d00de1cd439893a509b229cc37387450702174c2f285e32db20ffc19d891d04fe10244aa8a1f0a220434230853304b10e0603784d90e8a1b643968a8d0e022e34777847d016a2944307850508120e048b596fa971b01bc26c87450dce4e943988735151a2b642888b8d028614445c695e31c552e363078a73274a582c26b8409269a05f42f583c32df6054c13f919104d52b6627a853302fa050a546c141151a2b6408b806f2db2178c33785d32fb249d256cc13f00de2a3408b96d90bc6174c56c84090a2214cc47c4b8787a65afa5b6c6310e02183c8d196ec96d70f941f785108397060c0e54b6782de0962580c13f1c552b6603784d902721b9c7154a8d80de136409f81390dce1c042b68e2a94df2ef45dd8bc113362f32528c06f09b2291e3a28511147f14cc297825893a3089c8dd4905a69a3c021cac04309b90c761ca86710bb64ef418e97e2872b1c0433a8395063e5accbf148fb8c1255b2477c1e318d9207e0ed8c6c88e3396423847a98b2e2f1a33dd3c70d6a32f2330c431190d16260ea8abc88f7578c40f8b8088db174c2f2823487ff174c2f2823287fb18ec84043c38bae4ec2158c5d130110aae2ce859b1a8108de9a6818a843742842b4902e84131a145ab41fb879e0f220e0d4c909b9062e38097010f5a086c2c440cd819a2a320bdc1e32d3504c62f8867b2a56505a066ca6d2dca29d2052ca3f151901be8df8a6f00dd028634d94e280df2e4c066813100de1c04001890902f6070434884d5075a05f492b803f01425c04285847908d2048423d818b014a34dc33082370c76082480840a5adbe0722050c06f019a07040be80a5014200cc01f9257075a1b3c26a869102f624245c981310e02000c285847908d211d40908b9d26b20e3415883a10e6a4d64158862f03f65b7c15583c308623be448280b907fe038c7ff42aba49e34820fdcd3703f6073c155811085631e6c0f396df1fae2c040e2833d08620ac21e1cb4505632904128c33714f5080e530842283cf1e6c17981e713a207120f3c7a906622a3a0e2d0ad21ce0abc7fd41c180de033494a4135826a336c2188b6a826b04d45b68431173104d609a8dc716cd014e15880531fd905ee037890917260334380800308ee11a423a81371a320cec8ce86cf02fa495c33a803f297a08b209ac43119b62e349758b8682232ee4067c43117850336098806f0e02000c0bd813502921cd4396853b0a722424066934d1a125c043d684dd1d5601b40e9935307861a441d681c5071a0dfc222976b02720ca40f4850b0f362bfc30d83fd1fae36045208337219103360378131026a05240a987350e5a1cc429d8539121223ec8ce869109aa0eb452880cf07921c0400180cd2aea09840f381c1064e0804088832926b234bc2ec8203006a) (ReplayFast.packedGroup 6 0x496cb0c838c803b14ec0ac800101920214003850d08ea11e426e81552c324d34a1e86c70716007431d8d191a6e44b20acc21b08f202140ac81430d6e11dc00080070a1a6144b1c849f000e58e44a380070e0205ac4e5873c8ec32a1419b8b4e82b3086c35b8085000e1434c2881552c7250f40ac438d800e50f400e8d19071a521455a816a8d8f1d8468c801c8d3f0bcc57f879b109a2902053c0a72396106601a802887fb1b1c4fe42bb9e4a2e2c1c682bb03ba4d62061ca0d0b36282a042c0850186099e23c84d884333de431d8f8e8187021426c850d0ef6021426c80070432030c28082670c5e0e5413487010ec256c4113980b0cc61062061c2190ef6021426c847508ee0504b0c8237072a09a400387610382030c10395830472241404f8dab29521a7a11bc03709b908663bd808509b211d423b853b0272586410c8169000e496c26c800104da13043b081c12ed6560cb1c8d470d420ff210cc3950ec2070411382190c620d9c135823702d6592c0e6485986da01723bdc139010a1b3e003961900ba001cb0c836c883310648b846c793e227cc4ff92eb13d5021609f80848c8f2d146428c23302e29ea2ecccd5169e2a14c0b8c2c8b6f283c2168a048b4f1c0420c8b82810b021410d456da6be442a061c701050209fc11382190c62018406f80c30bd912662ac85572c4e3982159c2f705e61e6c5228fd705664322042c0850a6612622b4d2a709f30f5c26b449994e6001c35b84d707ae14441a7868d254d11861d685108887028c01443ff95fe0bcc75187c3104a206477a8a7915250216042821a86db03ac194d0030c76409214dc5d30bca3984acd823084fb02ac2308a190dd9099e280853e843727ac21889f4810b000410d808506ca14341a940858436001cc2886b72c721354348826704fa00ac0a981650052001c04286e91c55021602e8fd7010909f600386b70e7a176c3488701027201ba133c6b7000e1cf42e8925b000200fc286869106a64a9c10094b308ea5cf210dc6b7000e58e4c28976b06a205660008586824b0114afa85b100220a6c79240b3a3ea198204dc5a7008901bea78816a80bb467c845405588865502003c06f02b2086c003805500ba02cc09280d3013618bc26b84d914960fbc194409b85d24e94317852f0e6a1cb426b8a4714e64d341e7828101364794490842281370ba4317900f04ce24d202ec06f00ba001c317827d01350ca631787010d9e1b6426b8a471496178c1f683f1016a3b446ae947e84fb01bc9d2805d02b2086cb4780550e021cd4484817d148e29cc26c91a9050204fc323837712220ca20f3c91103cd099e3808ecf021207f413181cd157a15b2132c54f0d024e2437d93b88437056406f815900de4e940be805d235238aa0f3c9ef13ea27c44ff89f3087a218c98287f701ca12620acc0070a7618bc037805d0137135c5b58a4a812f0f94288405d8e8a1362029cb3b16922cc41758b56800f014cabb8053024e014c09e805d00de29cc9d2805308fa136436c86e70d9e1b8c02a82810e02001c04d817d012e0054069815904b1026e14081510135056615a971f0a0a1b1c09f83770ef6039c1b6409b86ee0db4073821c800f0174399806f14e6291c9d28053008a4d3423e84d90db21b9c36786e300aa0a0400387010136096415a971f0a0a079c76886c7263e04fc1688369157a099204dc13302d9017603793a500a611f426c86cf000e1d0c318805d027a539a02ec05d013604ccb2b405d82ea0962029c0530436056403784d90dce4e94029821b00ba38aa10dc21b00a601bc26c86cf274a29cc52380070e8617442ef804507a65eb210dc25900de13640298745021b041c288405d828e05f2029c05500de4e94539828109b21d1436c86cf0dce1b8c003805300ba1ccc086821b23da3a742ae85591dd6073471b421b80aa01bc00384d90dc61b9c36786d90e8a014c02e8733021a38aa0f3c5d911ad073e8dc816c821b4e9453982812c1605f4b8f827d027204340e2405d80a601bc26c86cf000e5f8c02e81cf009e05c47de41cf80de014c26c80072fc606d6b0594e680bb582c09b94e680a7015403793a509b21d1436c86cf0dce1b8c003805d0e66014c0da8143290a01e400a83fe836b01bc26c86e700aa001c37186cf0db21d1402e873300a6144452381b506a638749de866f172506d602e836504b1014e28893a514e60a04b05817d027209f4bb2805322e6175c528405d80de136436c86e3000e5f8c2e887450a22177c27d844f2dfa45cc5238f2b00aa4e9453982810dce1c04029813906a6073c5b34053821a06d40f3400780ba049c2db805d00de136437386e3148e29cc02a8007025a141408689550a7e040c714400780ba0154037872d09b21b8c37386d90e8a16dc10d93a514e60a0452387010a0a14fc003826709f219d49ac805284cf5c7c0e2c1b500a72d8c1a981c50c76014a10dc10f2f35017603784d90e8a1b6437386e30e5a1cd402a87010b6e017423e84d7269a0ad477780b501ba4e9423e82b509ae0e6453982810a2604f4099813f0a0a1b1c1688abd04ce0ddc1b6821b0ad22162363c0b5058206bc2b6c675003e114a15ac13d22f1017602a806f14e6136438082b509ae0f4c02e81cf8dce1b8c7dd856c80bb015403793a514e60a0439a873109b21b8c37386d90e8a))) (q (ReplayFast.packedGroup 6 0x32439b801709b20e5405b801d000e1c04055852f017e0b3421b849908ee030205fc0ab0a5e005c26c80c90e6e04d405b801d0e0211c42348477017e19d2055c13501560072064c017000e496cb0c813509b2000411b8395016e007428984c1019213d42348475025a11dc29f877902b2618410b8807003658542bb809e842f241c0b0d301088d04d600b84d90a1a007400b800702c2496c299853b09b20004af185130982032474a841d026a0bec08841e786ea42aa05bc01d021e007400b80b70a7e18bc26c8237072a09a4af180070e0211a423b8ecf025a4e9c13f81e70e6e1b320f3d3a710ca07dc336823c8293038c80140ab89ea14fa00bc01d0256005c1eb80ab09ad049652a8a8f14ea59a452e411bad06114a05fc0bf029102ae2858701003a005c08d81e700021ce41aa80ab0dba165435b800709ea049410b82cd086e030414d825a842f1c0400e86b7002e02ac08d81e709ea11a436e853f000211c4060821729e5049636e85570b3e030421b812484b7191c21885d883cf0c8423494f32b223b3a0a4c001042d049629f87792dda6184483411b81560b9a05bc105003902ae35b8017003a001c0b0873d0bc2174492d96390a660f5c07b85130156539c23a8a73274a16c413f856f0462143c09688d106ee17cc54740ab800e00740b0925b0a66005c1eb80ab14e657242d840ab8d6e005c36e801d0e02001c0b0873d0bb6030492d963907ae11a423a94f3020a02ac96c827b273a4e7caf940ab800e007400b86b702c21cf42e8870108d204142f0853b24b6057cb1c853302920f5c05580010a1a04b409282330b562b2200bc01d0256097412d86b7003a578c0038701016e01bc0f38739002e29cc9d284f50a7e09f408d86e11c550dde4688a7f151e5fd454140b7802e4e9405b8ad9016e005c9d28a7306ee1ce412e86b7003a001c380853f0a221a3438e811b0bae09f694c8e9d2662108a08dc9211d3a108c16684371cc2030200bc01d09ea001c1bb825d04b6007429f8469002e11c41668e60802f1a4435b8701018219d41908016816f04b400e40178d6e1a4495187390a7e10dc49087790236108c00b94bf30c202dc13e8ff286ef0974173c6b7003a001c0f342bb8be61a144df425d803a04ac12e801d000e058435b873d29ce0f4c23a84d684bb007409586b7000e00740b0873d0ba214cc12e851105671a34096871c84bb007435b800702c21cf42ed853b2c721c0434886ed08d211d415d86752bd20414096800100120aca12dc01d04b6007400386b70d220004aff803f254d096e9d295fe83cf13d4c0541c587ae136c2da81df2c5d06160c481c880df0fa49d7401d803a1414003839b14e64e9400e81c500ee0a0424c84d90d6e0614318873d00de4a642898701098214fc0f3825b0805079e03b850f03cd0716003801d0736136428786b7030a18c439e806f25324e940be8a7307f21c04282853f038a584c37084d71d3a0c041e98399040a0a748bc825304ba53b402e8a5b0432244402580eb0652386c47390c721b22344a5741c580de00741cd93a502fa141429f800709b2143c35b81850c621cf406f929914e6144c38084c1038a1264a7681e7083609742d386072b720dda0f3c2050752079a102c3e52bbd0716380813b050253b48d1853e830b01bc1cd93a514e600741fc800704fe0614b098a5b09ae3a741e981c5093e01dc33691031ede442c87f8fb72c460ebc3b941c594b60fe410c85052c0a14fc3b3840b07ca1024307866d2206442c1d790fe830b0e6c9d28a7300de00740c2849f310218bc1f28e9d0845061600e8505000e00741cd84d9274a01bc0be86b70a7e18bc0c28095002a038471584d901a6135c17483d70dd906161f2840b274a29cc13f84d907f2108c510866d0c1e1024a55914d0dd901be1cd84d90d6e001cb1c858b093e4e94539801d0e0209fc24c8137038a1b84037873906ca04f40c2418d85ce442a0c2c07700e605042018205031a06148ca406f8d6e1c0403741c5800e00741cd84d90a1e162c03b86b72c72127c09b85330a76144c0e2873902ce0d9403b8073274a29cc13f800709321364380838d0806081400f801b031a31921c6d3a514e609fc26c86b7000e1bb417483530719071626c86b7000e58e49d28a7304fe1cf40b585d10bbe135c1eb83d3265e15c4376939b05d2120ca1e81c48b17001c00e839b0b16136435b9639274a29cc1fc827f0d8e059c0b4877b2c26017474e8a5b043258143b1876f01ca1f7a3bdc01d07361b1c0b384d90d6e001cb1c93a514e609fc2c584d707ae0dde1bb805c8d8f001c26c86b7036a1cf22c5c4d90d6e582ca73858a8adb196c338866f17391376307823287fb409407590aa8737142c00e438d871a03940789044871b42741cd919885cf43442be910285c30bb41739116810b412c81a82e12089007600e808509b1075e3469420810b086c35b801d010a001c38098510a6658e453993a504fe12640eb847d09ae0f5c288868d265e508405a94df23160e320ebc01d0a66001cc288a73274a1adcb1c827f08c202140a1851123161a3468e871d2842174403c8019002e57e40eb81af2b720e365228fd70ad90ab651c8cda82b344b48129121055a04d200ec501003a0564286851307f900760ac80850a1a11d423c80010a7600740a1898b000e) (q (ReplayFast.packedGroup 6 0xdba040d22306d5017602e85d30cde178cacc84610e2e02043a684d108e214acbec4471a7361442230c05d1cc201742ac94b5027e10de77d80ed1cdd017609c805c86530364194442788620b9a1b6cfc5047608fc7d7405d80ba0db404042c38a16086a10eccdb0aaa344a02ec21d06da0174c3f83d72b7a38aa10ec05d07ae0db4ade84b12c4a0874161889706da01742589625043a0b0c1eb95bd0fa10b0ea6294b105860ae421385d5283d107670b9887234d0db609f805d0dd21b8c44b805d027e1b8c37487d086531f54af9422394c25c1a0dad1b306960b6202ec05d010204fc19481390369087623a97aa80bb04e410e822300b908a671e851080ff3e3c8a2913f1f9a5844024877700fd088e10e813f06d9087609c86e7027e088c10e80ed045108de29c86bb089212fc1b285392ec647ac42e81d30bae17ac30f9701046e0d4a166c32f0599106e2238ff482a3054476240b7a75a02da0acd2f502b1100e0ea8a1e87ff1becbac43ed8bee3bd210cc47104310fa634d90b883a7254c75e40178b56005a0e5c1d303950f362998968878f0fb44ae43bd8c365c0a1d7c65309390e6e1a08e52871b0c845f7438b8a6e138a1c0c67d0fe90dee3608e8e86ef1b0474643698c1e38ea17ec5eb1c050b9e6be842d1a7d0b364f789ed13ea27fc4f9843d1c890b2625484b102d90ace66f8c970a4a331a155c539245d0a6e29b8421095e05b212ec6bf2ef108f635d823d0dda16ac872825c84fb5b1cabe844b097d09de9ba960d097d09d6371962484d305ac255817084bb55f425f425b99b6269c6d2423d8d7619748a684be846f0b6411842198bc6176c21242178e2a1b643a84213a32621bc65141c59f5652847b341c1a99e44220d6cfcb29423e320d3c40d08223e6a0a3cab315622b1209acdcf28f237a46fc4079855601e2064d09301da3f9a05fc457180502f62ad85590bc6176cc3140bb84ee09d402240b98416083c7ae40b7a976074414982d080b30fc47d84017834e1caa003c0312bca0ef41e64001800e005c02c92630001029e0c8885480f335346a2405980b2000626c84790001016600b80070002016403c92fb014e4bec06440a78d6e11fc0534079800e005c03c805900024be42ed8701027e11e42f085d125f609ec11a80b72c42537a05bd2f925f6532413d85db0d6e1c0409f812708f217849b980b91da22aac3764079802e001c97c85e10ba24bec000957700b209eca648127027e04f40998235103e05b202cc001000e005c97c847900f213e402c4079827a11f4a7340598002049c003801725f2176c38086b708f204fc09e82b10ba203fc2ef80592c42537c468825e80b304d437640159ebe41bc8419081165a4222000c007002e4dcc02c80012bee037c0b186548003001c00b805902b202ec0e08007002e000402c937301ba005405d80b7038a22ec05f8078816f001c05b88588177001c00b800100b21adc97c85db035a1a4434680dd0e0202ec05e8f2502b24dcc0fd84c1042609ec03b9597028d084e003801700b202dc06e92f90bb61c04a7a8858836b03ac02e4159a9a6037a0a3cdbb028e31ea086c3d724fd029e26a80a6817f02fc23a84da80b3016405b8395060e38aa05fc4db11c216b423b939c80b3001c00b926300021adc027937303f6016405f40ff8d1a1c7205fd2631b7627b205cc65f06560bf202cc007002e534c05c80b700b102e6003801700021adc931804f016e04ac0b640b7826e000600080b7017e02e4003801726e603fcafb865504a609eca6483c6817f02fc00086ce81ff02e403240bf8172000494a401d803a1cfa05cc007002e534c00083952c3207041838329071603b431d912080b358640e08858803b1d0433394248003005c00387010d6e4be42f085db0002007417480bf01720bf44ac82910656030402c94e706f6043c2294059821a1ba400b800725f2174438086b70bb6000400e8213170a02fc05c82fd0bc20a4419580f725f6498c02c889b032225649b981fb09ee03fa0a3cca1193232449b58c9281ff36ec2db8a03142225dc50a40b9802e001c97c8001036a001c08686e9002e4bec0ac827b10b21c0435b8017000e4be42e885db00020074086821325f6056413d86e905d24f640d69263028e08641948a5b0172138423040b9815e012c13d80ff0f061da407196051fae02e2109c6e907a64dd4bbd82c92c89056600b800725f2007405f810d05fe00049d28380821b001c00e86b705d21bb41eb810c817f001c00b801d0d6e4be42ed82e9035a056405f41cf94e2295c1218abe835b1c04a7840bf803a04e41a58007002e4bec13d80bf0dd2216205fc0070d6e007417486ed07ae165400081390696005c97d834f06820cbc97c85d127b20d54931937314e64e941b485b1025a26a49b9816d039e01ec00c869d032234941798aff017e0ffc7eb9465051a1e7c3eb879504250076003801725f200740acd4e707a6043600084d68193532426b401d803a005c00392f90ba20acc00e8001021a001c00b80c8803b001c00b8001003a1a3497c85df026b197427d8510803b000400386b714e615a2000c50b0002005c003801d0193498c032401d8a1a005c00393d906ca498c97d8586802f00740938016817f0bcc0f88afe815706b42f640178156005c05bc50b09b102ae00b84d90a1a) (ReplayFast.packedGroup 6 0x1aac99d9242844334b41c38de4843f4a742fc89a110d1086e17f8044843317e44cb41c5a4021c3443092270b5e215a0b0c59f171504362688029021a05841a481c4840b35542158d8c82c3626408684d100520714283805d805227ec2688029195e00a41a7835119ee1a3402e89371866333466c8a8b16aa322421e860303da0a1c3458f2107ba24f40b0889f19d5017626886bb00520cbc6198ccd1b5e525c5458b55193a322421e8f1b0c0607b4143868b00ba338c49e816103cf009c67541c5845206b666c811f993a10ac644410d89a200a4197850f021a14144fd8cf5195e33dc66c940d10c2489c2d7811f23ae069c603921d163d069e3418159887a507448c411f999a1a0c21e89192ed21abc5f5410d8a0a00a44fd850f09a200a41978cf501860f946578029199a0cbc01484d1018614dc67b810d06aa05848c18093095e047a086ccd90a320562061ccaf199a10f4061810d19390586619835b15ed056698288731e390436aa3940c8187030c28c85251aed030e70385171b1902862fe88d4812b14645194091936a219a02ec6230c0607b4a8883db24aa192496740298052025408b805d0122143403f4091812a1c5c04840979d660394744409180ba00a42f185d300d20e149cd96730121025601485e30ba601a41c2939b00ba59cc2ab8559012a025c3a8975525c60dd204bc05d005259cc2f185d300d20e149cd809509a204b4bea8510812b155c2ac874d0122079cbaa409180d20e1433185570ab2196c269808125b20864c4a8a4480db3aa466f402980521434014871700ba00a41a8807f0d761a34269850f00b60204036821b025a0a6a040c02b0885015e2508057236d01b6014850f0165016e054841930b1015e1a783490dfe1c6c28385430c621cf4222817514a60fda014c05b0052020406196030e9a12ac02e9257027e26ea014c05b0186580c3a6805d0102495c01484cf0006025c01580a318da01b40ed809100ae1f9c12580bb06a6042418f818f021a088a048c05d099e495cb01874d012e31b40ed88ef283600ac2688003012a028404880bb06a6213c10088a3053204361dd8020814309ec050813f08350256258805d099e495cb01874d012e23bca0d84d10006110409f9257012a0ff204bc0030882134402e8421095e12b41e0810d08fa02560868447055a1a6c2f488ed08ea15da014c12d00b6020406196030e9a056404b80950c6601748b480a3005614441f2841f095a00a403f8a1b0bd253b204ad16900ba028c01594c904f609fc04a8d5309be089c1f8823d08e1025e02d916902b2017404084af02c218cc04b841e82c3028ca64827b04fe025426f8227002e00641f896c708e1056602d815928e208a20acc05b0186580c02e808124ae1d3421084af081609ec112822907f2071409f8a2481870174040925700b6058425584a9094e14d4294874d02b2094c25f82050a221344086847d018610c4156416180ba020492b805b034e133c26880030ea24b8c0ac863304a609342108425242600c425784ad0bae179c0868461063211f42358160834f020402d805d034e1d3439981ad2506094caeb41ad80b602040d3874d0e6644bcabd8510834f017497181590c66094cabd94710a210206096805b00ba069c04980a304fe07840408df1027206b20f3c221086201e20d6c13f1df9020602e805b034e024c051827f03c609eca6488e50a6e058c0d684d10ea24b8c04041ada2d2089c26f86bb0e5609f428883e52735069e096805b02720a6a04cc3eb0131016e059850b00b503262c78ba480b7032402d806482b309ec1a2836e8193141402d82cc80ff51cc92584de80b7032402e807f0056028c02d825304ae093c0ac4169884e0b9c2178d0e82b35d8c3a6805d027204b409f8511089214b48f58e9922ea175c5c384b1095e00a45fb85932c4a096cb648353043e15d40d381e680b70174051827b0132089c00c810300b65bf48f5847080ff03240ac97630e9a01742448139025a0504288826905921124296849906c235fc8ba85d717ee2e1c2578353097e36ec10f80bb07ae134c2ba837500fd0566064805d04f60d141a58139025a09a41aa869e8193017406481692ec61d3402e80c902d2028c0158159035a12ac25480290272137c021969b06965d7c58041ad81920564b9b805d027e04b409c80a3005605bc25881690052137cb6480432d360d1412d8897034f152443d402989a600a405d865f05d25f420b4c0a3299209ec04c827f09be089c00b801907d65b1c9cd415980ba028c0b1816904a656cca6480992bae078426f83eb047a4e6a064c3f900ba0cbc09c812d027e0504134835502b21d348d487330e6a5e54bb1978d04f612bc1a581a7019212746508e4310c245fc5b18c2528222ba20d3c1ad192e10cc07581a6886703ac7ce41ad885e15240d694a101e23ee20d6cf7d01da3d2a0acc139027e056425589ba82b3017409c812d059209a40a0813f07f205b42578dbb038a06b426d815906c210cc2a4825a89b7071413d834b26321f42219c4d3005a0fe402e80bb06c20d4c17480290fa257c44db8e350866393225fc255049a164a24ec411081a3ea224cc4492fb1120e2f991e71c8511fe2f9923484931afc39f4175849209542f6411f823e05d223ed05701ca42aa23bc68d0d2e137a230c3530176)))) (q (q (ReplayFast.packedGroup 6 0xdb61b690fd21a209047db4911a2063edc87f917720bd228e66d88a3169d2436351988891cf1a8c35788e69213226c59d40a5814a33ca482c02117e661f2477c4b700622fe2476cadb139a2be2473c6ab182d23962a290848133161404c840900824ada04cd79101321022471c411081a3eca04dc09b2d8123865e18cdf198e35bc64b48d789a60112159c59f1709084e10982b28137169404d48d58d0a5ba220dcf630836420245dc6af1bb1219608b886487fb07d45f9416982d20ff2451c2fb1785226e61a82fb1761225e0d98e50823f047c0598cd8911b322c17d8bb8842f085c64f43c5888a1bc493783c490bf217c5b8487b9c9e1614466486f95ca1d42432c1f70c1a0ac41e185ec90c72e3c28a8b8890bf1e6c9fa485d807e0c02055d51b03be181c05548598a66534c59c875090af14ec6f895f6842b06542fe82148e570d1c395484fa48633aa405cdfd1015207e5bc8b4105d62cca27bc4c309ed04361ad810d1d45201e2cf83e88feb33ac0dd8af6897b3424317853b0e020fbc2f681f903ea114425e8e808fcf0d94aa286672f091f7e21f851512811f5e33f8ab88fab1a8c33c845a8fa34e3c43a47c7a71a33323cac85f25ce48c21ccc68f0b520e6239cc14f0e711e0e298809c8ef710fc21e8ca48ef32d2465882fb17791c6e38d8ae68eef29b41ae8a548edf09bc575476990321b223aacd630a4a148c6494741ab1e1baa39fcdb31aaa3594707473982961092395d30d2ae2298238dcc8f06ba2ee238ac59f1e251b7e5a68bc105f6333a36ec6b509fd1b6633c982a830f1a3c0c346d58c0248ca367d45b288650c454f409d8232312404e46c78c5a5cba34fcca517da330234ecbf51b260bac6de469b9782329c1758cce8b3b09bc57641318b3a04c2111c5510445100e20181e32e010ede31583b70b4a5cba34bc665090d19569938c7c817f02fc6f3465386b22f021c7c38f19f1191e37e82870d16461a2ffc595170917ae34786ea8bd306ac90b45e78d061a145a4421f8a9e087a2eccddd1802491458e405f86fa017a16ed71d05ba2c822eac62b2d8116de33386ee8b4f0f7c8e497ae87eb0fd41f9879d0041163e289835502325594742458b8876530a2c3c6851ba915f677c8cd88aeb0d1ca2c4569a4aa21b472141138cde198c3388113277914ae33386ec8997355c2658d68823f02cc08f45299c86503450e44fb8cb619bc760806889f301a41c29178813f027c6718cff19e513de6af84c71aad13d633892ad05ad0fde1fb8cb2808f011c27a4187a1d2061a023c047095913d602390a689c7196c33186f089b72864a5f41ff83fe2432267c41f2c9a108225fc6df0daa19d2256c545215112a626384c31a2d129e4ee89ff0666279224ec59d12950e961d383a5008655fa23ec47d218228d487a420597f61c8a0b4c169040912665e4835913d111f623e8f75042242c223ec20f04163daa238c6830d021a145be446b965e1ca2230ccd519520e1c64144578a9e1bf414396cf22bd110e28e96a8886729fc543838714f5106620c8ca509963302213cb4d25ee2d1220dc20d20e5106626384c319610ff60b48e0687ef29fc19a8c2687d75cb416843db83ea00821bacb4d066e2a0a1b7ccdd185a0ccc5a7432986c239ea18fc8e32ea9096e12d8cf286332f0cb728c2c85cf33cc63b96e518390b366798bc905f62d52164d88f18562f0422b8cce855f381c6358457181d0ab6157820d14bd0a6e5f285251801096e60d8cae84a7146421e90f2847b1d446cd4237a286452c2be90e284533ac40758e68844f30ccb728bc8842f2eec17d8b46818725fc4d5838712a1015e061850700ad01766578ce3070e322202bc23701861c5c02b85db0556143c1a4805c8187030c1858057005208a419182170e9a089c79c422980ae134c26894ff0bc6174c23840c380ae030c01485e30932089e29485050359030e0148cd9005227ec268805700520cbc11380510e9a33d406185371b5e3ce2086d2552abd020601580310841015e014805719b1016e21e981c80af015c1a4823700ae043402d834504a5016e02b8345021a1d3402b822906c21aec26981052d26197c02d8080845309ec0864081810209a202bc229047a1a3480387450e02043435d83510a1e09ec129805725f508f611b810d0452094c014834b047a0cbc113c4d1044e32ba129d76304f508a62688029195e094c283825b0452094c014834f199a2d54345827da6222f2212dc0291865095e1ac8bc884a713440148caf065e00a467a8683045230cc5218bc8845300a467b410d821a00a466c410d84520d24114810d09a200a410b8253195d085e35d84490a565e8c10b831c84a708a408686bb005227ecaa2825719ea33341298c9c84af333428b8c9c84a74a5c8de888c849b28cc28b8a1684970d94b9b4229845213440148cae845308a4283810d045200a44fd9007065e5d8c6198ccd193a2bdc5e497690f8e2eba114c229046f00a44fd422989a200a4657810d045208dc0e9c10703a508de224810d0a721c0426886bb09a60d4c083849902821d54a9e8d23042e1b8c11b8329149d08f6bb18af719ea30cc5aa8505191217fc46f8bc884530434014832f044f4ac46198cf5199a1a0c21e93d32ed2327497186e317925034a0d828d10ce4f1c67542258e1e317438642238df2) (q (ReplayFast.packedGroup 6 0x5440a981130e860ab4286985904f6010c0ea8a7304d6599c0a580c8855b52242888f0509a219620e8c0bd0276174c32d86e71092495c38e84d502a6044c28841b5817a04dc27c81330bca19c42ab85d30aba08cc0e882d3036606d4162948883a317942e982330dce1ba44b482b4828f04ec3388147017a04cc169813709f219bc32d8069070a616c271959b03a106d633882d3067613e403483851db6397475f8e2730d60ab47744147817a01a41c2866f0cb60484099985b026e13e40a381e124ae054c0898511022e61620a3c0bd036a04dc09d8ec30cde196c09981210dca198c2ed85e30bca19c433485570ba6156411989690bba0b5c4be9489075a141c028839702a607bc0a384b9096a1ce41e241478cb2051c1988c5e83df01a42ab81ee872f21740be41ef9e6e38bc5968ec8836b198c32d86eb017a620c020813b0ba61c7403483850cde19c4090813330b604dc27c8511277a05f40a9c6630cd2054c0a7856c827704e405ec437017a00b427b412d80d23afc2b08f06817b0e5c0f78437036a02f43388479024e04f423d82d112aa076c9568b810146235c27c83970276045c0348557025a1d3223dc1ef072e10dc23c82a5a21e13da0f7c1ef0a1e07bc21b81b5017a289c33882d50bca3b0c41f94891cba03b477441ef886e02f41628397027601a41c28437036a02f40f78e4f0a02289c728867105aa155c3a68001171e2eac5cb8b9f1712218c1528b6883df06d433880bd00d210dc51381ee827706d421b813a88db3b0ca4444378f920e5c05e86e70dd256bc09e843388da0ad603485571e163cf47198b2d1d9906d60da80bd00d20e143388433086e0ad41694437886606d427c83970dd210dc03b8968886f02f403483850ce20ad416b4433836a13e42ab855d086601dc0d944338866174c05e81b50bca08bc23d8e510a1e10da23dc069070a0ad221bc397086e1b8c05e81b509f21794338812b0656155c2ac8b55291206dc7834437886606d40348385056a10da219c5e50ba602f493d822f072e1b9c32d871d036a13e4338812b065652247854263912e569a0dac397036a02f437386e300d2155c13182c508f2017477580f10c750c76034855708650b1608b80690ce2155c2ae82d30366394428695a684c70e5c0da86e300d20e1405e86e70cc619bc2f286710aae174c2ae865b04c611e4093813d0a2208cc9de82c503665924065803508f613da162c6710bca174c119832b0aae0b442ee948912f9098e1cb81b50dce08a64c882c483df0b4c0e8c557159906d63bf86630cb606d437695af027a217a0dac77f017a174c32d871d072e1ba403485e50ce2155c2e9855d08f2049c195813d0466372416894891d7e3b6c713820d08650506105820f1c4504b6000805c817b04fc3e4839700d20e142f185d300ae0504513939b025a02f40da412d80d20e142f185d312fe0e5c331865b0f921bb438b8141144e19c416a899700ae00049cd812d0bb6179439a86c5065a24740f784d50176074442b81b5932206d20f7c0690aae01720dac67105aa07ba0a0c5590ab60e5c331865b0f9225fc376805730c21c5c1978557025a265c0a081b50452361407582c484530e5c00085db0bca19c42ab8735065a098c0e8853310ae327457b8ce319ea333410f8c3283a3037c0e841418cc6196c3e4897f0dda265c1cb8057000201a41c285e30ba64e6c0a0812d0e2e19bc2f2867105aa08c41a986c512a60cb41b2831d017a0934114499792fe198c32d87c931321bb231dced90c763bda4c8c0eb01e2396a4bfc7c9072e1b8c21b495380d20e142ab8d39158261d242fc5e50ba608c403483850aae254a3e4c3970dce1dfe75a80eb1cdd1b162f2867106a65e5c3a641ef83de217a1cbc3970869118674b989330e22a1a1cbc7c9024e26443e495af00d2155c1cb86e508c21dfc09f95b708da1d04ad68b2d132d118603483850bc6174c4c884090aae1b1428684608d8b1f24ad78991072e1b9409f86c50e8311b4034855712fd1b164c887c9027e56bc2368069070a178c2e984090aae1b1406884608d8b1794338832b0d8a03cc7814397932256544d385e50ce20cac2e9865b0e3a1f24ad7846d072e03443628f0a872f2644aca89a70ce2174c32d871d0f92198c03483850bc6102433785570a22030c3a093bd01962e041cb81652659269e09f87c8932f152c7634991827a1f224bec0690aae389c75f8f4d1e0d1dfe3bf8e2092d301a41c285d30aba0774b24494d8aae118403447a780d2155c4a6897d070e26423a0c6630cb61d021cbc7a7072d10d64b484351d5d1f26ae987c893173ccc0778e6e92ff3a5c7538e21165a3aca4b4c0f501e63a921cbc3971d5d25763198ed48b3324bc49d85991265254ec4a8ee5150d254601b803524c913de27b8ea501ce39ca27bc0e501e239e20e8cbc90ab215740e884f71cfd24864fe966113dd0b8e5dd842f1791021604282e3124113de5e489db13d1132e27b84ca9297516439a94568cdb19b44fd41b1856208b41e191d30361108e4ee89fd05f6277a037c06f08450b8686e82e1209506160ec81848d2f00a40004417882e164a32bc6570d2d1b2e351951d0d95154e679855318392436486988e928f023c02c46ef80ae1bba490c2ed21ad22364468b44923333e45ac82fb17991016baa97470809) (ReplayFast.packedGroup 6 0x562a366c51910151b2e3a294328d8b1454699469d8d761a44220831c8d371aec346870500422fcc1dd84330975156e0cf855a8ceb518c95c46718c4a1b2a2c5c5510d62162c438466f8eba1fec73146698a2a10fc91084c301c6118a331c6b70e8a602a32dc6ad0f7a148c21f92408bbb177457543db83f20f6a32cd5531871195619b8a908ca71a0c3408da68c770eac03445598d5e18942ac460995de59a45a646038ca630aa2f6cbc115de491466545e58d3630aa2f1c43d289117765718adb05d62be22edc5510f11174e2ca88168b871b942bc45b7add22f022cec68f0b3e182490545999772455461145818682256a2b6ccf128922f3a2b0d1c3100a21e4c42455d8d5e2ee22adc6bb17e60eb22acc35d1b2d13ee27d8c228aaf17d43018ace89f7195464544f993f2277c0dd89d4817f02fc63040ab8aa207c48f14029805202aa25ec029097912fe01484be89ef00a48b744f58052559a0bac02902e9138e01495fa89ab00a44e84483805253c2115c029045511ee0148a1288e700a4602410180520402236c0291dbd11860148eec88af00a44c944378052273a21ac029149d10ce01497b0880b00a47844403805248421f9c02924590f4601494ec878b00a423943af805236a21d6c02912b10e6e01495c2818300a406042cb80520b2a1cbc02929dd0e3601494d0871300a41c640b5805202d219dc02923550c7e01485ec863b00a433a42dd80521c1434897b115c90b162928dd3252d0ad634e8c54855b32ccbdf8ca0854b1e94c4242638c2e120a117c0290e021cbc366422995de0d745e041efa79606ac37282ce83c3006400f83f308a107465f397ae83731a143408b64836b19e4c15886710121bdc30a859b05ba16020d9c27b2cf64c620d7c9e713b2278c3dc8a30832f1674540417987de251c22841538cbe16da0a8c3d124c1051e5fd91dc828300fc201412d8a3a4b82086c625021904a63448456822f0d1c4a54015845a0052089c65f1535032632283ae81870ba41cd40bd80ae20ba03fc07f2f79025eab8913680ff170c797407d8d0e1ffa003c667000d01a6290900c80bb180439240518d0e1c9a014c07d005200dc02884df0a1a05e2028c0291c2601f44a88031005a155c2ac89230b32065a014c07d0aae1564014805100d204f409f813300ba045c28692ad0b5a1d0408b81130a9207ba034c0510266017408b80510372143c286813d027e01f403483850ba6157409680972c924edc21a405d80a204cc02e4051805201f433185db0aae156405e80c30192045c95681370a1e143428381391d8613d40a085ad1ca2253403f81510e8601440898519103e2e4203fc11700fd032606180bd00fa051c094813902821d44064414180fa5b2c4244129828e030c05e802900fa01a41c286630cde19c432d987930b613e409093bd0a21030e05e807d0ce2155c2ac812902a6045c09b81b90186177416b897d02822a1c287850d058a39445348a6714ca297c51d8a6282a704a42f286710aae174c0a382330372030c2ee82d708da25f20a3c137017904a609c80bc8193289c219405d805201f43a8805c817b08a406481b9017a01f409480c3022e1d42094c0c90ce20c72064c1e1017b00a402ec07d063e3ce42a48eb48053017409b8133005204840a9925680ff1e4cc2c405d805205e408b92ad0ce201fc02e82d10a1a0a940148179022e4ab4338807f00ba0b442ab850d0a1e2db203fc02900fa01a41c285e30ba64e6c05e81170e2e14344a6807f2b2902f6014805d027e59cc03e8751036901760648029805205e409e813f0a1e143409981b90ba6196c38e811700b9025e33885570bba02f41688141221e04a404b405d80fa155c2ae805d028e4edc0d7412dab5e051a02ec5db00fa17942ab85592b3e0174b58809f1dc63accad6857c80bb01f42ab855900ba027c7718f072b5a3b2c1058a84825301f42ab8559150e04a43be8aca80bb17942e9822f00d20e142ab8460805305e408b812d00fa01a433885570aba00a4287850d276e06bc16b975f159900a60bc812d00fa01a42ab850f0a1a1364014805c818719c42ab855d018606ca0bcc1d100fa155c2ac8178825b0ab427d80690ce2155c2ae82b5022e143c09682d304c504b61568671056a045c0968969063b0b5c162c07d060504b608b812c856b07444c542ad83c2262a0f7c07d0b65078638b81d180fa1d420dcc07d114906d603e867105aa10120bcc09f3045051e2e985e5046601f42ab85590bba02f418e809f041e38c2096c07d0ce2155c2ae8dc905ae5692064c1e100fa0c1a061c96905a502f627c807d00d20e142ab855930d604b478380791a8501f606180c9006200bc01680bd0ce2155c2ac813300fa1b9c371813905a6406c72888d911b6232c0bc83891ce904ee19a8ba680fb04ec06185e50ce202f4090832b036a04dc0648033005600d413f82811c66392c11c820700f9030e06480c32b22138a061c0c9006200b405e866f0cb601a41c2985b1c2604dc27c87a70372155c06185e5027219c4090832b0266051c017803502ee176c37288ff02aa2ea48ca8969022e144429980511c2e45b44788948828f196c06486632b221baa089c1ef1e09032609d8ec3017a051c33185db0cde1794338855b0cb60484099813709f206d448a81d105a6289c19d8e5124ae))) (q (ReplayFast.packedGroup 6 0x10e421d95411ac106de3459742834706342828a4119e906360cc83331866063428286f483330dbc0cc82fd16a906660b28b4d03322d642f38b3b03465d5c5aa84a7309a0dbc22482a91695068e0b28b4d0a022d545b18b5916aa0dbc5a481a302ca2d3438188cf291214bc1f7862f0a0a1bd40db8f8503f2114408384a6836f17cca7c88670fde2d448be93030b2a06dca0d8b4a83472d540b28b4d0e062d64a4481f503462d2c28286f50332179c9778869103610b45a383ef0c5e56747c28b5316a2569c99f41a3a91207d41b78b5502ca2d345ac85010be61c0c2f38b4929f210bc4338b470fde0fbc3178a49063e3e1430795a682cb068c5a38b5906de145c5aa84a10be6266c0b241a383322d641b78b3b0bce2d240d1975726222cc20d1cb4916b2179c1b78b553056219c3f781a325c62d2c0ded32301d635e20d1cb590bce0dbc5a48b553056218491385f309c21bdc59d875103461bd421383dd2fd226f45a584a706222d44bb1960f0c3e2d4a0d1c7510d6e2d642f38b4916aa60ac43388690be618bc380843d0dee2ceca44832f0c1e01dc1f283d1063e2b4c0f481f5094e37c41aa8b31051a4f1c5a9861f077a55ccc2e419996b22d5428586f5031b10c41b7417f83f6535437541658a162d220abcce516a20bec5e241558716484ca0d8293268d05362ce94bc81bf0e2425880de829318c491b8363222904069cf93cb07aa1b8c9bb407380e607fa07ec51305ba288a073c56f058213dc1e290e481b702c406e962d0ae102be9638022815b02b47d581331f4200b40718fa4815b00b40728fa4809b055447f4023809a008c2a54049a9d651b2011c0ad211601240118fb7015a422c0ab816302ca44240809003015e152487e905f027e11e487d910f061a4f0c61640af815a02bc845402381b6008c07e903e8047052407b807b015a422c0118ee7005a02c407980f1220e43b44a7962d01ba122425280e705960c748da84d1057a0c220a4d003020302b455040e787a60f3c48840dba0be048409381a2809b02b4845404981ca40fa011c023009203c4845404980460134073903e804702b4845802301d612da011d0ed03ca00fc0218a1903ba02b4011908b01ca03cc075903f220e400c0b385c702c602c4884905f2aee52dc7db84892206063406d84130eda0ec2011c0ad21163de40ee90b7007e010c50c90d102fe07948858ee721fa008c7db80fd207e055c82f80f3220e03ac801848521fe036c3b3878d0092066207ec0ad01ca422a06dcf792b82012609f88d08047434402482412bba1dcc3c881bd037e0bb42bd818d207e008c057c0f3220d02b6026903f02660522026c04d029a04cc8018ee70f26040407690ec809b3ae47db8133200643f40568145029e417c88480af009902b675c8fb721fa04cc80192cb01b6417c056804d221223e40779106809b0134208946d0ee204e43c080fd21f508a61148cd28ae31294165454b81ca03ac81f932d200512de09e900281d3142c07442198a9640820bac54b223503a61a280e929ca04140fb883f0a0a05d420181a10a1e27d44fb89ff13da27cc10c89ee85fb10bc5a34175868a03a4914957103ee20fc0d081db00ee539c28595a904aa09fa074c1090a1603a2084c29902124c92074c077068a07dca4a82fd107e48a40ed860f0e0a12dc8ac817501d112de03b834503ee525417e860f021600841c9840881d30bf413f80d3015255a40a1839301d1128e0f5826f077912865a2842d16a9124e1aa86e689171abc3ac43978d660e5a23dc05730bd0be617c95790de11116318873c883f128c22484a100ae134420f85d707ca1c74288439f907a1f642b243978c4206ec8e84389872e036a13bc6f70da9073e249848b20a5061e1ee863703d25b52089d60d04ee134c25b40bd90ce1fbc21e8683070e1194077845e814332a41c489f51952155466d86b70e8a1a34380850f014214e429980bd231618142b8834f06a2061c9ba8445073d02f60508ca90aaa336c35b87450d1a143c28985330aaa336c6638c831e363352050cca90aaa336c3a2850f0d6e58e4c28868d25f24f649b985d106aa604c38e832f06a2141c2be80bd14d6073c08980a119a9044e5ca8b3504862b5a05ed2f90ba21adc38080bd0ae24abc0c3811308f50e262aa8cdb0d1a1d1435b83890692141c28780ff231628bc50385d11b6e28da1c4c3652751017e38281f7063e0c848c694bb00be164a1a3c3470c1a07dc174829127ee59ec1a68389033e4632376c60d2c2d10d635d84348b9755141b2866706925a8a2dfd7ed1785158666385611cce5fec2df85cb1aee14346cf97c30e51172ebfd80030a1e1ca443991ff0b9635648e18d028b974a5c2e545bf99b2000c64b8cdd1c5a32a22b0ccd9169e16fc73385608b973564287842d1a251586286850f1952158464145bf86160dbc7338287310a172c43a88730b7e35ec3978da30a161bb2397c9b50d5e304a376d7eb1a7912a63768c8b0a1a08742838c7f0952145464044a998fe1a9c286821d0952141c640866f10b6222c64286a70cde216c21d86950c0a419c63c880f0fd615343ee872781ca4882392c359051a153c343884710ea477a38bcda11909035e63f86ed19061ab428e8bb9191248c443a87f901ae4882376c50d18f919be261866e8dcf03dc791449d893a) (q (ReplayFast.packedGroup 6 0x3a8c0818cef0b2e02aca7b84e701aa120457286871965040e19797cb24260f04a0d94bb031223343728579291220fc28840898be2153c30d88251de25994646937d19dd006e2f9853b0c5e03d4bf183550d6e5d9404886fd0e0209c400d86450ca20a0c3268287051e0a3456d8b310c3607c4174831d305621a43cc87a3106202240888bc5166223a42828d95178229b41f083e3066a21040cd885481130f64c1588670ff21fbc43488191662000c5de853b2eca2b6c474862f0e0202242828bc10cd22efc05b8a6d0ac61ea41f640b78c1e0c7c0fc83fc81132ee40bc83dd306e2f0200dc09101ea09c42f9853b0c5e5f8c1aa86b72eca1bf40ff870100360224340816315a6432c199886710c21fbc8bf9511062629540f480b715de1404282983715d62b9c9818aec816f1a040928aeb016e26f45f18ae6811317cc29d862f2fc60d5435b976503fe02243428ad3033215a408140898a761adcbb2862f2fc60d5413885f303fe02240928163acd20664c1e41258a1610c457340898a761adcbb2862f2fc60d5404485f30dfa07fc304982b10ce21848bf810315e6187c05b4103acd2066475140b795b62bac56985e315e902262f981ff0c5e1c041f78501031a179c388808f307a07a40928f8515e5006e04880f504e214ec31797e306aa1adcbb286fd03fe1c040018309011e02dc434886700361414c1b984d00023dfc2278673020e14143f782e90a7618bcbf1835524c61adcbb2870106965bcc08194fd12520bdc24181630d0225140bc86b50cf6248c1db87ad1d56136c044816c82f32ee45df93031779058e3db8cbb178a32ac35a974505de5bdc670410387de1654372857905a25a040c8822b2e1a24bc0bc40b78006312c9c4891f14fe0ec4655408f83da0cd42b4831280371c0435b853b2eca498c31797e306aa0c2400182e90be61bf4081982b10ce21848bf808f003e006c149831d08a602dc5368a55278e60f4544832f036902de149834b2d02067c16880b70dca506a081c0030be619043418681123e2bac53f8ca71956186c0f88ef11b2a31f2047c7010d6e14ecbb2862f2fc60d5418480030dfa60ac43387ef020619cc04788e915b62ef45e08a6d0c3607c41a59709178a26f49468bb907b2183c18f81f917e606f45df415581d64c8a047c53b3056218491388670e021adcbb2862f2fc60d5418480030dfa4f1c1e2808f0d6a25143ef8cc8811f19cc29d862f2fc60d5435b976524c6023cbe58a8102360d2c4aa8deb0dca5c02047cccb12662a2465e93cf17e603dc04783f100e23ec2081c53b3056219c38086b72eca18bcbf183550612000c17486fd063a0dbc9e383c5072a251435a810302c632b2081c70105d20c7414a853b2eca18bc6848155153237ec5408e1507b6040c047807100c1058e14a8ccb12662a2465e89bd1bf6321c307831f03f20f6c48283bb02c659021e2c0030c5e187c4998a8907634f2c9cf8d950fb50e566648ce102aa32ec1c5c6b50fbd0dbe40d8a6d022223a46fd8003177a0a543078d95063e2f140fc83db15322f1cba28ed7177e0e143f4430980060ba42f984390c860c74c26982b02760a4c434886122fe0c245de843d17810c26412864f0dfa0c245758ca70c3607c493388368613192c21d843d15de32dc54197cb199617b40dd91f10b2a4f2c66442718be614ec31797e306aa498c35b97650dfa2f0c578828d11be2d3c0018ca90d0660f4197982b10ce09c421c843d309a331a138cbc3278e335c30f8cd5128a1ad465c81b5a426170ca0d4123adae5cfc24040f5812207fc07a8123051a215c66e85b319b60d541b385f30cf22bc4c1e800306dd048e5e180f58a761d449b98123179a2f2c07a8bc682471d4497180010a764dcc42b836702462bec67c8cc319de06ec2cd84c721c249b48a441238ea24b8c29d885706ce0d5404881ff0be64dcc0da8add19da048c4d6800316a506d60da8cc121e22bb20dac5f3051a00049b981b515f2237c0dd8b57014a0c2404f85ad04e23444247914886134f2c9cf859524da483c13890e3092a437a052c0a5016b09ec011409183fe14ec048875126e64b8c61b8bb1186a30c40da8c2881230c2442b836706aa07fc35b8c3717622b8c0488a75016a30bc1c583950862308a1cad2ed073a1654c1f8c30871717cc5718bb1184e187ca7c8c3105ab21a43d19720816b09bc0f581ff176230dc31786811262158c618409183fe0c2442b8367186e2ec431787010716308c1f2860f063e07d4048966d097a5f2cb2a8c2f185630a41d48515087e1ad49c488670ff2132424b409183fe2b8c61b8bb11862024461786812cca116441040918c5e183c38083e5063e07d40fc853b130607fc48186b701220e64347939f043606ac1c980211aba02d416a409183fe2ec43598551186e2cec282850b050a22a46158091184d0e2e2188308825f0ba40fc812f07b50e2635981bb0f7504be05a812e861307fc61642fd866625ea176c3230a2a318a07ac6793056371c433880901ea5c72121c10502dd07fe1b2885683f72d2c5df82fb198107861ca8306837f21640df83cd091224fc61b8cb3191a33d457d81e10dfa130c000838f179a0a3435a955519ce187c6778551037607ecb79827b258e4334121832f016d07ee42c81a316b230dc6598afb179a26cc35a8646837f) (ReplayFast.packedGroup 6 0xd54006800f11860044459842f11790046040862f0a5e14d429d806f117a10c4458400f8f3a1e1c1f9400d9a1200c40158035006e08ac0068707001e1b0c2da8011118623042cd80ad228a103c43e80291165004601a8d09006e003c36185b5005624dc13280ad0482070a007c937045622b4441800d120607c430d85f30e0e00a449d83552e6e1adc76e8923124e06fc2a8891b0dee169a006c179001a24dc07f8979048e2252006c17904563424007800d0022004c01a80370d8616d413882651ace09ce040853b1125099668482650b3625bc123888e84e300c401588b3118e241c040862f0a5e14d429d850d0336144c03788b9116e22d445f934f116109961aa802f00562372130c96b13ea091e29d808082f3091c49b893f01ff0d546848035006e24ec35b873d0ba2143407f819b0d2e16c40bc4247926e34241308035006e1b0c2da824684c31b0c4e089c50a1a261421793e0848f00c4015859b11d602b2115c3550e0200cc017802b006a09843ce87870c622ddc18f421b806600d492f8278838700ac0568031005e103c86f419bb0260044009918b0d2a0d4428796a680d3070c383874d033601a4299888280d301a4441406f806200ac037853e80d3066c0e1853911d21c1c0148d0900d2246a0dac2850fbd01a60da821b00d22654217898e8437267421789a2836b270421789ae80d324ac1d586b5085e10ac03481b512ad0766c1486a30ce9070e0e18937125610c428789168387066c4e489b90e9a1cc4018802b085e10c44bc857312bd06fe6848932836b142c0da41bd805600c4210891a836b26542618988833700ac018842117a624da0b1c163220106662a192130a81063628b92d682f31adc3a294348117506c1eb921303b21b04315972702f201142109313011624b20bcd41b0c561104b1282750cba107a0b1c40f1f69057613d8aa3004501ee014853b30a601ec0ae85cb04b50576286802880f7058c014850d02ba14ec317979500f6614c21884fa82c714ec0bc80292eee01ec1b3827b06ca0004c29850702c505e60bc809306ce14ecc0d9647074105e6014827b000201ec29d98530a0e172c0b1c50d014217742f284190d3e51d41378f7e82bb00a40a0c50d014104ee5e4807b0221040e2a488e480f7143c0144055adf24e7a014c01b179201ecbb18055003632bc57b813b03fe006c02a807b2ec614ec317922f306e33340148681256210f49c488671866096c146812f278e040c6754029827607fc29d807b2ec6015400d802904b6580c1aa8af70c5e48bc35f8c33195e2134146878f16aa338c0808a8a825f4cac386402980f65d8c02a801b03fe096c57b862f0a76260c1f2813b03fe01ecc1b92b12c060d54bb186bf00aa006c3808089010200a43298c711b4e382c14681f1087a04ba014c029186632bcc198a8a8277006c67a412f8c421acc0dd95eb278e0ea43d0842880f7006c67a805510ae0d9c03d853b26e61d4430f801b03fe04bc5db8c5b18a231ac63886b505da130c6c4936b10ce31043fc83e523820ea4c32412f80aa006c6578cbf00aa215c1b3807b0a764dcc3a8861f00362f2421d828d0d6a2514671407b90ae0d9c1aa8055003607fc6198bc9195e33d465f8af719d61bf41468dd10d0610ec240884d027625142ca8b5515164f2c6714055803607fc6198bc919ea0a3403d8ce30a02333402a8265197d015602a853b025e367203dc05500f65d246ce407b8a7601549b9801b028233d40ff8c330c5e32fc03d867919e659b41ce8cd91516322419a85c10a02333203dcc3317922bdc1ab828d19ea1d44b36839d02f101560ff801b18662f240a08af706ae0a3467a853b19d601ecc2892e319e632fc33c816300aa165404f92ed02ba05e654e8a8b066a60f202ac28d0dfa120493b843f01ee0154666416397922d5416682fc82bb24dc748407b80362f2467586b302821fd40ff8c3315ee0d5c0f8828d19ea24dc29d88570ea2058c65f807b24d60bd419983350f6a2d54545875b1d224e24671407b88162f240bc83a90c420d5c0f8853b092a108403d815d048e01543cf8ccd1b1606262858c8882f31acc310835703e2160c41088290f7e1d6c3af8837200a091c8e782730eea51b20b1c62110de233406a83a90711050629d94d306ce37c2097c3c1119904961a5807504360b4c6fd83e6824702241e0931281eb050413f409185d2357418e4089af96484c1db81c3093500a61f28983025e3e1200dc01b0112339c0488bcd051a03d466e853b0c5e5f8c1aa86b72eca1bf4380812507ca260c2828607063e33440b18001198610fc28a8123258e00a2091c68f15f62f3449f850b1b2a59b46598b5919de1a2c091402984f644142618cb300064bb4014916682c72bec0f88bcd127e1bf4ba48cef0f6606ec097827b151e4b1c2fb9721105a433c3cf84e5282904be00b81f903ea235c60f412580362902044c0f50036337429d862f2fc60d5435b976524c602440ff840b0e0202242808505306e041c0df8cc2811304942f8855f0a9e2bec0f88bcd051a24fc66e86fd19a2022466186b5087e211c4198d1f104a3234b32898319de128c1de8a8f04da04bc3e0832f1d4504be03b83b70ffa08b40fa95731532086c09741258d0e1a24659800316b1022666885f115f607c430d8bcd051a1bf404487c31f0e))))) (q (q (q (ReplayFast.packedGroup 6 0xf1443991ff05160f4e9ff84ed07ba31f21e2c6170e46490c3578bc6851f0a3c2a188ee840b185c51193a5040a5cb443b85950ed10dc61a8800500ca1bfc43281f70c1a08d40ed94bd24910666002850d021200ec03283510dfe219406994c903ee183411a81db005e02a40a1810504da033c07483710b661d3ca3982d9248e011c0cc83550a2611ac43b8819086201e464285f10d910d36223834c80cb00140848351078a539403283cf806a4c32032c00500765df40748064878b0014286803b0a0e042407480cf2efa03dc1e2827900c90f161aa89f513e63c8c4f741998a0e14341a885b30e9e0664a1080230242532423b804686b732a46fc89771a7d033e00280e919be033c647400586b6001401d850f077b323c2188cde8763176c5e74389886231f20dbc03b086206da1adc3510a1a00ec19481b7024710c42d940cf886200ea044c0cf18fa2b9c641843d06b60222067c617268a17d41ce80cf0d5e0d641c491f73072144c5788cb913ea048c0f883a1a2a6335a1cec43119510e268aa887323fe1c7c10984e9087a31f41b7cca908563242044c519239a3c42002c50706de00141c483510c1a00ec30b850d073a0f74218842d268a32a421e89f50df232e45a78c970d160a1c0448bc319ae45549e38874873b143c01d86170a1a31f421e8c83168a14643458dbf17710e5628c85251a050e26287803b05173204144c431198d00162838c2b0a1a309c287803b05e600141b783890512143c01d8617051630c435591f718450a2ea0d85950b3e308c40e89f6800b0dbc1c4828906a21834287803b0c2e0014618808905e50a26287803b0c2e035c1ee93450862315a002c43d0aa21aac92191f710ea21cc59e89b523fe0a2414593ff000a13a21c4c51918590dbe1b7803b0a1a16cc218850f19150dbe283850d06de1b0c38f8160853f10c414f437186a254da1b7c6c30a1a179401d850d06a21a8c36186170e3e16cc3a7966130721464287918b0e2d0da62878c22807700ec66c402583ca0092016c02d21221514849434d93d627dc4f9898113dd0d2e2838cd2859b143c647429f8a1e31f20dbc50f09f505865de8c272dca32c20a6c0d7191d00ee0a6803b0a1a0d44194976b04b500ee2868caf28960d2c287803b2386322201dc1610076512c1a5850f029a0d4464488030c1a0f74999842b2daa1304b3081f903ea33cc35d80691939058601d944b0696143c22e82cc8077512c1a5850f02c2122401d8c3b05990586287944b19c60d440b0834b0a1a33dc6448cbf23861aec40288792486167467541618e9e462c671403ba89610f41a5850f06a2122416691c3100200ec67986a720ce338a01dcce303ae130c306803b16aa470c40084c30df61a2c96a8d79070a03140b08b8519d61b8c372829f036d00ee0f7939f018a00ea1a5c5071b5e33da0c2c28100d10226909941b048e0224a5d818500ea08d21a3c51b1bda14546eb42cd81ae35520a6d44b28160b34679814d18350b360a6940b06a20ca42878c8919ee1264790414da8160d4430686ff03ee0b3467986cb0a1e0d1c07b812b10ca08d40ed8c892da6201443c8cf70a1e143428c8f2124860d54675942d270e1ae40a64347859a33cc28786cb281659ec2ba835517920d1c6aa85c916d10d1e7908a4c859b0d4430686c3059a03dcb3d857529ca515c074874f0e663224132842b19390b36a0582cd068e515a166c6c30e9e0bbc0748bc90d520b346448b1b26425b4a1a3d40b0d860d1cb30850d06a21bfc1a6850f2316491c090812b0e7e0d8c432830329920b3426f8de0868f1c7c3a792470926515a194c74503ad0c2635c859c85fb0ba414880370fe50bd61d496ab2c1a17fc42541a98b5606a4b22408b8782022a092c3710ae9003600681248123003404840b7801a02da074c00d01d10bbe006834685db00341ed4295801a156a147c00d0d35080e00682028137003404d4281801a235a04ec00d013909fe006878284f300343954275801a0ca205dc00d017509ce0068b6084e300347954265801a11b2130c00d08c1091e006889e84570034755421b801a168a10cc00d1d05070e0068e7a837f003473240c3801a030a0dec00d1c81066e006836882fb003470e4179801a37ea0bac00d1b29040e0068d5c81ff00344d840ad801a352a040c00d189101be0068c4680d3003460f404d801a3042022c00d17e500de0068bb4806b00345304033801a28f2018c00d145500860068020805f0034022402d8a9205d2015c2192335004e0819086802340d486f849121c1003e28e984f109d0036006894300d224dc0078011127e1814286819a802324ac0068943126e17cc00886830d0a247c00188ce801f24ac49785f1001e24fc34080118022249c2828431122d0046017851924064f3422d891b12461aac9098932801f24bc495800f06a2143428781d7123e245cbb6893a801f00cc018802f005600d414080231e1e25745e9400d80d2003c006801104e625ca008c1bd005a004c008402d8a6a14e44444013806605f429c8001006605f4018802d009a14ec825913112ca44d2008c00104c2011c441853b1235003e47b8936801b24dc0088355001a34240078035006e16d4017802b202a2372007c3550d6e1cf4007862f1a12223c444887f0376070a007c00f24be086c78780228023) (q (ReplayFast.packedGroup 6 0x141a8800d059e067c4aa802b0a1e00f40318bdd01ea1acc6a7805102d103d6002850f0a1a00f463e85070056018c699843d0df60d4400682cf03563524343803b0be2153c69f82d30506067c0c88955102620d440a88050aca5da42cb8d0f00a2353a031c50f007a320c002850f0a1a00f463e850706a200ec00689550b020b4c16781ab033e018c1418191177201c634385f10df21abc1298c3d22aa21dc40d85650ace16542cb8221085e506c680406398fa199c69a8bd91a561abc6ec8d05141205e429b8eff0c7d00f60028351001a0b3c0cf81ab05a6255401d85070a1e143401e861700c610c43338ca91816376c35782c523ee27d46b985131dfe05e431f4063807600f430b800506a20034167819f032216044aa85070a1a10c46548c2d2876399c40a85af242a1ca48aa829b181a01461e797ca807b0014306981300561d3c015850d196a00ec30683510a1a00142878507005600b4006858105a60b3c0c881ab007a334c0c88112807b0a0c6548c6f1bc630541ad8df90dfa10f40c387e301ee153c34380511066018c0a189f509821acc115972d0b4a3802006c0050c1a604c01585070a1a00f40c881ab033e57a400680f500e2044466f8cb519a6044e03e8ce8822300ac306800530261d3c01d860d000a604c283850d0dfe1b9427a8045086202a66548c2d01521abc3558c0118163034c33941b053502a673391df10ee206ca1d842d1ae63bfc4fa4071807600143069813005600f400680f5035657a40cf819106a200b4283850f05d2143437f8c7d01521be40888439008a112c2268071015a044c5eb8c3f1a6a1abc39241138aba1be463e811317aa30f43928d2a822701c428c923110e647fc1e984e901ee0f640a18fb124ae08ac1cd94c8822331f417b831d09ea1a842d9811113c22f6c6218d831a89044605f89251a6103d60fb931f02160a543a740a98a1e00ac647400d8056141c28780a9001a035c69386c5012d00360028507005600f40d580a9026a288cb3e81910a1a003403280cf194e14546cc40cfaa1201f402884c31b8101962a78ca918de30546e68db528761a1c37e86b5051a5b3a006c0050a0e00ac30680a9144659f401e81ab026a0194af4819f03220d4401d98130a1a1bfc30b8c5f019e32a42d98e6728761b9440a800d0b5e051a067c6f90a9e147428c8ca7056a2fd4a1d868709ea1abc14688150872204a054c0a90c1a143401d80050a1e141cc09802b06a200f40c881ab011201946a895e9033e0ba437f84310952035c37286d11a92120c0068d4f0b2e4144071901e801b17541db862b1bd6003405d94068153143401d80050a1e141c015803d032206ac03a80899952025c66383dd30ce022203ac43100e9025e06b8d3e811337e4c2a8dc280eb31f406b84c31a4d01962868005007a06ac0c8802b0a0e143c01d805f8fda05a452280d7086210b465498671ad900f6002850f00760d4416b8467052600f41e780b2807b001401f860d30260d440f7803d0056141c287803b0a1a017c2188c7d086204446478c23190a360c640405f8056141c287803b0a1a30b466f8c83198e0f74044403f800a00ac52c402d80561834002981306a2069401682cf05fe1d3a016c03f000a143c3068043034a0d44015850730260ba4286813d0266032c11a96fb045a430c0f982ed03c60b44a87967f0e9e4f2c3788673074e135c1c183c71e321c64b2b8258805700142868351065216cc17781b6800b1834002806500560d4407481f70212141c01d802d022e04ac11a805f012e02ca02fc62906761af41b1805f2976105a016c60d000a0194015862906761af408485070a1a0d4437f922b26e61d0c389802d10ca47cc038812b297653941328377130d00b631486bd01d207dc08480f500ea02a40698235028652ec02f822f2426046a015c00500ca0d4419483030a1a16ccbb581f70c1a00acb3c8235026e04ac08b96df2992137c016402b800a01941a88329060614342d9976b03ee1bfc06797812f0a0cac090812b024e2194a6484df005a144cacf802b01da3782067c00500ca46440fb810906a2183437f865f0ce60a5c38e80cf022608bc085812b00422194092922b0c6209e44b0826a824b00141a886ff02562194090860d0e3a01942868329060616ccbb594c911f6137c1bc833b0e6200b2089c60d0a1a0d4403283290076001407496ab0b665dac08b8405086212a2016c4230059033e03280052ed60d4419480e90a0e00ec28686ff297a076c432806306990196089807100ca00140748109007614341a8812b264a5394a2b80210e9e033ca6491cb0366005c0f183a72e5a061453940cf800a044c095857506aa00eca2b874f021201c41a894e500424c9433986670cbe0194092807500c6033c30b80e90a0e143430691f302ce035c0cc80170b3a051c43b87e1104a06841c296150b2a10c41fd80b30bb200d49a28dc505ea0e0a0d0c5f508020f741444199a97a57a40ef8a732e59059ea7280210ce6199c0b383a5030b0f1c0594167802e167414081850c6a474c1be84b502ce12ea089c065019e001407481f70212141c01d850d06a2183437f8865046a09b4a6481db01a600bc054814301ee041408581990d1a075c1b881a10866492498c83090cce044c06b85f50409044e34681db051e1b8cb0a81130a26) (ReplayFast.packedGroup 6 0x4272040c2c7060101e60a292ca8093104c0244075800631f2038c6170c323642037c27b30b207545d4406782320202032d1dd0b1e1c8a01dc6070075017e317840280b3031c26684628017002c02c805f01d230e2005c00b00ca018a030c6fb115d002e03280591872017c0748cfd0bf201845ad8cb500de03dc00580671551002e07b85f9066e002c1ef8ca280df01846518b5b196a018467e806f0abe2e8c2fc86550e162184913972b311e2804c2485952d265cd432f8283133e0bdc23d8cc480df157c5d185f90caa1c2c430922715525da4562406787be1954005406199fa1bec2af8cb5174610f45ad805f00c2459443388691036019cc248595179e1b74bdb40679646512460e40618e0a0f44548405996b633dc030830b196a157c5d1805f07f20194c018a91050e10f42a786fb00ce45fc409951100b21e5c3cc87af10d21234a1f82e518410166033917f2a2210f42a782870df6204c0f68215118a01643b587cd06be0b944cf8cfc80cf065414387ab018e0ada032c50f00bd018e3a6815c80c3001467e8b5b19ee32d42fc82870666157c5d1870b10c2153c43389b50d4221a4436805f1402018c8bf8333050e17e403b8005040e0fe42a786fb15fa07c44d096692ffe221c651835501f203ec6f8806500c2064c0c0970d0eae33c42ca8c1880cb1d8c0358f89027e04e47a780eb1ecd018e2af8cb5174617e4199870b10c2489c02f8a0100ee001466f82072ed21d3465183d1012638d45578e4c80bf32d402f8063000a33f2031cc8f017a4e22030c3e107c61d4a02cc0670662012c1f1805880bf323c65a805f1522065403e8cde80bf2e6c5b784311759016621e81ed050e0c543e2880509dd0156286803f807e32ba028c27b00461dbc53f403f853e32a201dc3e508ad00b601580951bbd00ae28c89f480331364096400d8cfa1abc37c825305b62782002c60d06a20014006813d007a032c01598130a0e143c174803b0a1a00640f983cf280e08d413680bb032206ac163874f007e0144016839c80a30014306800d027a0d4400c81f3046a06ac065803d079e00ec2878a44807f31f401f8bd91a56352468288bb1a6900fe63e826d005b17c40b4805f09a61aec3788595073e1b2200cc60d06a20014006813d007a049cb3d80cb005a00ac287803b00aa06440d5803f05da008405680590c2e019403880510d761074a64801918da01841ec8c850a9e17c457f82f31a3621dc8aa872917ae147c5e84051800a143c286807118fa01540d5819100b201943068351001a04f401e81272cf6032c283803b0b6601bc351966100c604c421780511a0901c601d850d0246001402a81ab03220164032800d01960d44306813d007e02b4136803d0042143c28681272cf6141c01d86bb0032291430b84311952174c0544059800a003406583510c1a04f401f80ad007a00842878127005a00aca648c6d00b205a201fc00500aa06ac0c8800d024e59ec09e802b0a0e143c286835100e200fc03a841d2cfe07a437694c9074e01e462281f1160901e65529123062231bc6298c6900fa31ca03ac071000a01540d5860d06a2003409e803d024e59ec062802b0a0e143c01d850d00ea00640b440758d761ae404b4071801a001402a82c103560644093967b0a0e143c174803b0a1a1bfc032844b063a1a8436086bb0b6610c4031cc7d00f201bcb3081d90262018a037cbdb1a8a310c146807080c7146405f4055805a18341a88005001a04f401e81c9024e59ec0658133018a00ac28398130a1e00ec28686ff046a08b400481e903f20bb4136806300320ebc037867300aa01141bf82d12aee14f42c982f702da025c0d7841d2cfe1ec44fa8a0f1e42035a037c50d000a003406586ff06a21834c09813d045a018c16581330a1e00ec01e801900120ebc11a82ed03f25bec093967b0056141c3a7841d2cfe532403a837b00de0e9c9e581010b2a144c20e816915fe0bccc42856110ee10c421788251a0e49145e8406f85d24e7c037838280eb55dc3f6853d09ae05ac899807513e901be1e492d930be09a412c40638cce1994a8784f52d9100f60fa96e680330014306800d024e59ec065813d018a00b401585073026143c01d850d06a21bfc01e8063003202240f485e10226033c04b8065032201bc1bf83b3059616c426b83eb0e9d01be11680f502210196037806481eb532411640cf80320f1c1dd83a72ef601040348934812f033c65480971bc603d46fc411385d24f2c0d5939f22ba16a4116960d022331b410140cf886231f4a8480ce81eb18dc3f88464819f31f45ee8d491a6631146a78b050d0e0a3437d859709010226002860d001a04f4015850f00760d4437f8235032206ac27b804500ca10c40a6406f8a1e00ec21880d680cb0034abb80050266049c01585070a1e00ec28680892cfe144c0b78a2280c71834002800d019600d4093813d005a0d4401080ad2fc23ec201ec0cf05da01ba006c02b000a141c287803b0a1a0d4400689550b020b3c16981910356067c333803d00c6185c06b8065086232a40448c2d28763a1c5118e67102a0f3c77f85af0206051c067c62b1531019606b813508620222031c03d06a2001400682cf035600ec015850f029a018c2188df880c71434002850f0a0e00ac1a8800d059e064401e814d0b0201940678cb4807b))) (q (ReplayFast.packedGroup 6 0x4c6cb30816d0a32016a0b6c6c315de08a436f867082d759849b44167820a2ffa0b1ca7504de2b8a03fc5071505016e351867f13c2598404b82a300fe171402d41478c46051a0abc66d0045002e0058ce882a709ec3e3802280e70234039414f91c6058a0a5c6b10c75051e0f683df0df254448a8925510e64a220a2c63127de002209ec021008a0afa065c0cb004504de0018b3a826b000c5a641318bc2072c5d08230825b18c48ea410382060b4204dc2e905720c72020c5a5008218b4363809b076a071c0104129acc219f43518519012e10f44f082831bfa0bdc16987eb2e2901fe33f86a30df2146421e90b30fa2193c328807e824b0ffc43b924282470b1432480608243153c1c383dd0bf607b421e86fd16e60654094881530ce1c84415411bacfa03a208bcafd242a045c57a8adb0d5e47743118ae915e2147428c8aed2b3a2bba08bd88515ed044e66a8c8330ce331a088c1050191043e22a805482130d94064410185220b446d8818f0216011207ec443196e146466240ed82ea32aa064c9fb0586017a056c6a3087a4bfcb46405f93ea017c4f5843113f5017e28280ed13de032407e8101021227b429a90072c06017c9fe89ff06aa02b44e989d513f6277c34189f905aa4f5a084c9ef13ea27ccbb4880510d6143c4ff8c4b13f504064f98a0113ea143c4ff98430d5e277a07ec0c913de27cc21e89f501da27f4490867d01fa280401586a30d9a37f4428890081fb27f44fa89fb085e27b429a9603015a017c9fe835513f2274c4ea984113bd03264f789f3087a27d407689f1098614544fd80fd13fa136433e86a70202277c28789ff18960e04982894113f21fdc42980c8820327f44f889f5140215043a7812c81fb27ec4fa89f313e2145407e8a010d5a4dfc08040fd81fa27b41f289f513e627c4261843d0c5e04244ff868318964d8c99141098e0a182c5a1866306360c7a07ec42f13e903b64fd80ed13de28044f280fd13e6277c8aa88730eb6312c28189fe81fb28044fa80fd0203143c4ff40fd93ca1a0c98889de81db27d44f780ed0a1e14144f989ff1896218491388670d06279437e843d031a27b429a80ad13f261cc4ef40ed8a1e27d44f884c313fe1a0c62588670fde35e428289f30a2a03ac92840e18fd61fbc2d7886726d90306208840d1f8102fe6f6800b1c1d027eab881b0806304dc0184089806a115a018c031021e0862018c09f011200c405f874d03ee08b4082967d29ca0cac77081b103be035a04fc0ed03ee02fc26e80310112027c08f83c305621d3406090a90a22042416e847901c22892076c1f7017e1374018808901fa1442060d6010849027e0fb85a1045a0304af4832b011200c426e80bf05621d34af48105021e144407682d9030655e4150809e81db043c382869101fa049c1508487097e1e14b6081c1046e33aa060c089018203b401880bf020a1d3408840ed845a07dca72967b065606c40ef972c8183022401881f7017e1d340a996da813f1ae41d64089806207dc0448667064a027cb3e83550d4208cc2f785a1140227dc4fd849d13f9027e11685a105b207dc04486670656137405f82b10182027c0ef94b918b256e4080409f818200c40fb80bf0e92044c11685a105b20224333832b0562041408780ed013e4f2472440c183ee022433393c48113044c018822d032202fc15885a10112030416c86990b5a1d2489089192e1a055a060d67b024e045a044c2b10b4208b4382859502361a642c682d903060ba4b3d83ad01820dfc044411b8b42027a08bc5a1045a0ac4089895b05b21a642d68031017e045c076c749224203b48124117845a1684158811312b60b6434c809e8203195c0878510806300c435b81010227430c1834111808e27d2080c1f70062199c1958101024e256a080c2b1020200c435e86b706ca08b491594bb0b420442018c2b1017e1cec0188750822316b404f842309f24352018c1f7045a168415883c3017e137408081110656043c089922b29761cec37296c10db60d9438280310a22067c34e885d24de4b14267825882270ac40fb822d0b4202fc26e810102220d940c8856b03ee0cac382810f0a221a4418e84690de100c6382810f0216144401886910639044639d836506420a6414894bd2bd2077c3a887932e5a050c23c80d282035f249ca40fb8e8e012207cc6ad087e37f4430870f0b7216f49a240f589861ab428c91850cb61fdc2e2952681df1adc2f540af84f602ba071c3532912012206fcc3304ae33da06bc65f0a5501663458058819f1bf444340cb832e32fa063c50f095102de33580b6817f1c1443240bd8fce07fa05dc19b01d102c60459538815b0f0404586c1253d02a637d83168133565c04c40978df6094a04ac03304c102260858020810b021417040798d761bba024c049209201e4071901280f304cc84e804901ca4122024c049213a0254024909d012e012484e8f0d01e203ac88980db202501260249129026602a2024c07920c602b425791270912022489580b102963efcb11917700921dc489283730eca04dc23a8f8929d25bf2058cf0d01be4cb41749013016223d431c40b18dc218e2056c0dd0162404c78680ed2226078437086d709050226044814f11f24cb489480a981de404a04bc0eb08f2404a044c4b3011255da04ac0f322510226255912901e6) (q (ReplayFast.packedGroup 6 0x2b0a07ac0050c21038e0028cb2819700145564029800a032406580290e99032e282811e818f10bc57b40c385320082060c0050e9902be0028cdc815b001466840ab800a33e202cc5b300a60ccca0688670fde10ec02c40a987be02aa050c3df22ca21a4430949d04ed021e00283f680fb001432c8cfc80ab0014071404d800a330a01fc03f009a3dcc1058f68809b084410790ae807f42fc877820d1f0100de0028028805700143a680ae801709ec0ab4005835e0014a0580050056002c28780030711002e0059480805700146548003021d001628780050329003613d80ca800b015401580a1000a1154218825a800b001400680a10056015401f8f150d7e021c01b819100fa0482006c0a100aa00ac002800d311d00de174834305220eb401b81010099021e22a8086814301540158005001a028400282e908aa015401f87450d6e604c2e8860525f2144c78d8cbb0e8a604c2e882ab00bd02862188cf6801b00fc218800d069e04a4679400d886210f4b46880510f21464790884f0d7232fc1aa871f037e037a002c00b0056028428c805508aa00345ab80a916a210c40cb80048153146422e400d8a323c84b30800d266602b459b40a188aa04340c0805e8057043c22a8055007e32e40508bc308aa16cc1a78cd907ba10f42838cdf0c2e1abc0158c2d00da2384054953310ee4552054c54f0aa23354ba48cd680571aec0de80ff020a0d540158d96810f1814061405599060304647808700aa00fc63f86fb184607b464485f70c2e048c0648c7b0a6e02a45dc85992e920d649888877190e19043d188312e420f648f78ae681533224642854f0d0e02a45dc40c1810e0154005803f18fe1d148038b45184631eca4b834f0a2e4a5c8c58c89100a321430c878a810f015422a84fa80ab002c5a2803f18fe01540438c8f00aa115410e83490252322a043c29105d20d2435f8437009a00dc0858127020201144ad819d060d004e043801280ab115401f8c7f00162d140de810500bd00160028cea804f1fdc3fc91ff10ea210c2e28890800b0014013403f8a0e00fc663850f19060f7466c805530aa337a02ac141007f143c01f800b01822d1201fc50d0326143c244803f00aa1d140a692f7100a21e40638caf309e32d2063d2f7100a21e428a84c3266610c467b8ce30d5a03d4c1c800f0b3e0ea4309972e80ab064c28782e90912106402a80c725ee049440086052a3225b2063c50f0912031c64441258a2a049202ac389195d00fe286803f069e462c0c985150a1e12242618055029a049699981218862338a089c3652729043e0058b4e804f1ae4013410d80162d6a060d3df169d019e03397c0814f309404bcae906ae2eea03fc74b0d7e5f5a030c0c11f85016e3018cd28017002c02ac50f000a032403d811e804f18140c7960d0565002e064800b0696002c002807f00aa061c005c50d00160154002802714fe32bc1988ef31779009e0058055000a009c5428cd90662185c2df402780aa002c013809700c20cc428c843d0d160a1c0c1822300b633aa04bc0610662146421e868b050e3bcc1118bc700b70a1c28c8331021a016c002829d1b962f140cd824715b5018634580050331009e0058055000a009c5428a7f0d160662013c4e10426002c02a82870616016c002829d03da0cc4053810f0d1610f40308cd5192e33641ef85f7127a051c66b802715bd018600284e10426043c0f6806119c632642fb86170245018600284e10426043c21e81ed0306088c08680970c92044c31180610bee2f22089cae9004e326a087c1ed195632bc64885f7024a0434656802715d5029e0f6854f0bfa029c2878c8318fa322463d861700c1029e090836e8017143467b82cd053a001402d800b00aa029c6518dcb19e2061465a843d0d162a442fb81ed050e1bf41ee83b080ab016c3468005053a044c5488c390a0e0d2408281672e6a143c6698bcf00aa043c57e8c8f19ee1bec142868b087a002c0f5861b0aae0f7446985db2c1a4d84678411380b61a34002829d022606540cf8a8519aa30b41a4810502ce5cd4287850d19b22f0c4698af119062a5cb0681eb06ba0f749b083a0833f0a7402d8113032a1a340028519033e06841a4810502ce5cd4287850d00aa234c345843d2c1a4d845978dbf177210c45e441a1986610c41b44113822606560c998108227157c00284e1022614642918213150a30b465c8349020a059cb9a8bc32f962bc42be8cd919ae0cf40f5835d072d044e2af81af032a044c0d781950d12068402a82850d5e025a0d7c005150a143c53d84311515069629b8c288327064c283843119990686287805530ce2ee20cfcc2f0a0e0d2408297350a1e33245e2805515e61564642419b979228b45df4199a62229b2089c5070a1e044c02a41978c3a1aac8fb80548327141c2dd418f8b3e1644aba91da830f0cc4a2585071de62f02053c00515220cc465a843d0df61a2c66f805b053a5da440188010f3215b4548859f004e33dc8ed80a715f9001e003858c830b184c30a8a9519e1060e1ac966322c6204202dc50f00b6322c4b68cda80b7032402d8181800a01ec287811e817b02f403d4179887e1a9c2a89351119105b62178b3e82c33dec57b405b82da4e5c28386c306320b2428c805b0a1a05820b6d3970a0e032433f86c3053a14341a480550b66) (ReplayFast.packedGroup 6 0x32401b817102de026c35b804f003d026e01b819929a6565c00f404380164c7200fd5770285004600882030d6e1cf43178c930022080c65f8011040610bc65c4011813604c407781410d6e111492d89c3002206ec26490e0802304c400883ab0d6e1cf43178bba8023026c35b844524b6270c021813101de050439e862f085e007c86f91410376130c0088bde803f1adc222814104061cf4317801e8087026c35b844524b6270c09880ef0282080c39e862f003e004464e83ab2282437c26181bb17e1007e92d945f07960f2400f8043299207341b6409b8d6e032476e82030e7a18bc00084c1026232740a58ccc80231adc348814104061cf42f085d1088a496c38089c30906072c04d80230476004204dc6910dd661a40f294c9239609ec98c92d9273e06ac237809b046904c607786b70e7a18bc92d8ceb085e326a077d25b19ae050410186b70e7a18bc30993d90a26111492d814d0306055c00083ab02f244c4077859510e2209c41187e5107a0fb407f81310c7a16f420a824124da437a098c62f0ba208ec11f90df1f92127c09840efa28a03bc2cb819482f3080c0c180010d6e1cf431785d1088a496ca2f83cb0792535400f81f50de65ad40ca859711b9053635b873d0c5e047c10186b70e7a18bc2858ca9087605342ca817902fe073c260814b0a0a377a0e7c6b10d6e03bc3758df505d225145cb8285181d05fe35b873d0c5e080c2858ca9029a05e42ca868308764f6428980010be6165c07795490a0a376a0bcc5951aee00042cb80ef1ae5053635b873d0c5e4f643808c970d061bdc43881d110421d6c9c4858b30560a0c6ef8df509e23c920a0c2030d6e1cf4317844524b608140008141029a2c9c58585f302f221c441091ff0eb610b458197af29f22c7427e8ca882f316542cb80ef164905060a0842f0409050635b844502f22b8c101820500021cf4317861327b2496c3808b0f02822b54174817f014e120c0e5d30b2261050600082070d6215440a085f30d6e1c0414390cb0d0a161c43487df087620945848b070afe14cc34884e3039d05e6101820500021adc39e862f0c2617849ec8513088a496c0e5980b085e05045848b0f0be6081c0bc883b0c7a5dac59f417982821d6c0bc88a9065e403c56a42078b2a165c0778b0c8397072c9ec42058d6e111457b4203a7b214e406441dda9ba580c35f97a881a3032408380ac819b17cc197805700f21bcc33b85951c1220e4364407ba3d22faa016c02d149901ae644818f11fa323a025c199004500560938f5f21020b1c8378211045a0a7482c804b150a034400a810d07f201aca57876b0f960bdc74f8e9b032229fc54183390d0610f4185830f061a243c53687cf0d5e1ad45488a810a7201ec843851714f9005684082c7045a3d7c837821101a22a1415e82e91d4229fc0668a810986421400a8266819b0ba421a84731272033200ac4850dd215dc00a408183ba02020ffc6a30df210ecbad96b905be21120f0c1e1015d00360cc800d098e02920fbc00300a907a6148938703d24922018d257006107d62d48391170907ce1528c4a83e30ba407386f0816f113401980b683bf05945a641d981ca0bc207cc52301f1038634180e108c506d68b286850d6a06d20bcd1ff0eb608920a2c145056102d63b080ae801707c435e86b70d42002c66d80b50cf227d405e97731146335c64b81df19b102d6057800b801605e433389df079a02f405a8105287207640c3417980165dac4ef40b583e20f3405e86928017032400586b7003b0d940828199003902160cc80a4801702d439b872d0016144c33393e70a1614040648667285a07c435e86b70d420414bb98327065a0c0c19787b30d9e021443380d50ff220240bc84c70fae48e45a6417996ae0a1434287df199d002e39687370a2602d40f886bd0d6e1afc350866709b250b49f38179001602f40829773064e0cb4181889d065e1ecc386808510ce218406a87f9244e48843bc8ca7223a5ebc26541798e6e1adc35f84d90e5a0f34bd2830311e6108c88e40b58192041405a87370cce0c9c35b8179015502d606486b706ca497c0cc8149016905e635e8181030e07c41a0810f0cfe0a1406483cd017a02b40a386fb02f107c635e86b70d7e199c0f88cbd198219e40f98a8103ea2bb4bc0832f260e219c404834103f65c7465f41f58d7e07cc35b8239001907ce33383450227044c06441f18d7e0132006c199001907ae341851f08b500a601486ea83d302ec12a922883c709344fa41e199aa2d3cc248a84816b067c05a41df8c3254ea0edc1d70249076656d8bbb1782189c53641d7828e10bc05741cb8a0a28fa03fc16f01910016002807e81f7001407d4071800a01c2031c00500c5006e002801a834700140d14165800a05920e4c005123105260028148838f001415641c1800a21620dfc005071d06de00294888367001411e41b1800a29020d7c0051b39068600297d6833f0014963419d800a4ac20cdc00524e106660028750832f00143a34195800a37da0c9c00519cd06460028a8e831f00146464187800a2f320c2c00515f5060e0028e04830300146774167800a30da0abc0051af505360028b2a828f00146504141800a2c4a094c00519f904960028cf482430014568410f800a2d62086c0050a21042e0028aba8203001455340ff800a)))) (q (q (ReplayFast.packedGroup 6 0x2f400485f3001a186cbb9976b020a08040cc8061138e14e4bca801d2ca20cbc34b85d10bc2177c196865f05060a9c2c2973d08e21c2c43488190c7a16549cd985f04be1e6c52282f7133d01860308cb9169e325c5428cc70a420282030c42f19262eec53e8c95036a2d1a02fc009019202f40eb4011830e312c5de400d801a0424008400d801a003ebb580c8801b0184004805f000208e4042800f004609bc2be8e11001a0c0caa58a6c80c308e403080670012003c011816d0af9019e05e80c880c30a4419f811280bf092c0644043885e051a01fc1e901d1001e3338006806b19f40b54031a70e027a017c1a303bd00b61b1812c804b201cb5e401f8a2a19ba007c00b036500260648009001d007629c9795003a18a443d813f138d003e012800f019200fc0188cf3008633dc0928679088200b401792ef0e12007c113811b191100be017886710c220242d7986d006a0abc6078d77020a48740278b2911565a4c2c491d6806b049433c802f0a3242cc92185b919d6013c5f587d7098200d2016c02f172e146401688610b5e42cc9218b7519d6013e29b80b0805b04949d9802c808733cc3518e19183900fe01880c9007e0d040928cf30cf2558457b8cf71792242c0c4403f806233cc157803f05cd00c6007803119ee110435d83ad19b200fe017812501be142c4d28c888063003c01880c1255500d601781250a32480c38488610b5e490c6759723193900c600780c12b1e2202007c00f0191007e00f8124801f003c004c037001232bc28581ac801f32fc0608cd9005e13841a38125087e00c46c592e723c24ba497587f70cee1a046798ce319ee1f4c00786130e2900c60048189195d00b6004802d16fd00be6668501004900b62858b68804b0024657401f8a162a72004c45500be007c6668cd9004a0024092868304fa33da012c037003e0024185812519b21a0c22a86f7199a32745e4825b087a5da41468801100a4f1c4358ceb131a2a2c012833302ca17a46c48ce2804b5034092401f803e112466c984d0049007e66c8cbf003e33dc01b8025993a10ac2828c88803f3364261843b024a147435680e101d625c2004c12519b21a0c22a8009065e017c619801f19ee0094666809d04fe14b464e8cbf2f9e00ba012c125003e33dc0d38cd8803f049466c8c3308aa017c01b83cd193a333428b899b0c025dac54540098192007c01f8008803f002400f812519b21a0c3868861244e00dc0214009801203dc092868301821c34024886710c200c461980250182013c0928cd90d060d140ac8152804b336401a8513005a0d1cb9896930cbe199c3398daf0182049434186f71bda30742a98bad087a512402b807919d612e43758e7710ba009201ac5af244e049434184550dee007cb9880351bda30742a98bad017e10f4a24977d03cd00d6b4982970a120d84382924319d618b403091d71156091c01a81d509aa616406e8eac80c33364021cccd2ed23272018c00901ee0c8c6198703024a1a0c38688610b5e0304024803103fa007cb49806706c2142413a82970a620fd4021850502d1010e0928cd90d061c3443085af248633ac316831f0bde010c35789631939010e03d8bfc8063115402f8031009e01841398355281e20445704031aa5e45a408f4009824a1a0c00483230062007c02180c10e1a012443085af18660464835853109e647ac030ccd9009e01843128891197d018658c91e91621013e1a280628087007c004803f879a00dc2828a6a8063032400481250d061c3443085af1866070403382750a6233dc65f91e9193900266668031024a336422a803f13d214a4430922709d64ffc514800927fa00b201fc125087a3364341803f0e1a218491393ff031a5ab4289851907b205248f78d8c807f049466c86830e1a218491384eb27fe316c28c976318ed00c622a805f199a10f40928cd90d0600c43868861244e4ffc0c68519189a00dc63b403188aa043408d843d024a3364341870d10c2489c9ff818d0a32018c01b8c9c805f1414035401f88aa017a00ac3450061002619181e2800b1afcb018743005e17843188249000a0024a6e8015003e174407b805f02e635ac2528d8f007e01840218af11786497c1ab8c2c80871afcb018743005e018431880c7020a0b8c2178357186500fe35f87430c62177cb0194dd192e32745dd8c9b15d232440a3925f2cd617cc0dd80a7192a5fd42a4907c80131afcb01874329ba00541248005003e18c4093812b05620024a6481dd007e161425a865d0746244c0f793190de100fe09594e7021a041c965402f809e00fa00fc12710f5005600a80c9003e09742e8803702e25d8c12494dd000a233404c811e802b010c00f953d033a032412e8613049200dc0b897632b2e05bc06c86bf29ba1c0404d80d3021a00542d9802f007e076c66c8bc319ae325c6168af1198e2b1c19e80a8802b007ca9e80c9006e05c4bb1959702de026c08680d901a6092435f825d00861c04002802f002a00fe0a280a3056100be2e881a9073200bc04194e704360e4c07386e502050056acb827b01de005404084f717922bdc6198357007d0206acb827b002a13dc01f842f014d005633984a5002a02040f894e6802b0b4423e88850a8e005405c841a81df29d40c88a8714aa2a0c58a8a7c8137032400f803702e25d8cacb8142803f) (q (ReplayFast.packedGroup 6 0x497c04796930cce197c0c797510096023463e86831c12219c4048869103208042f9826d2632593c36485952d76035c9ad85b3111a239c2c481eb163622ac685408d831e01ec1aa80252ea2497c025808f0a0201c4136808d0b2a098a046c1050402497cba8964f2d2607f4c2383e90ba2175c0058115011a5bfcbb3408f80f61c7c38d407b80f6021663e8003031e17cc2808c8319022d145dc8685091501c638f80c1004a008c96891d700e1020e968802280f701ec06480818a26063c34180250102320404e832f2cb22ee2040c18f0d061464b748bd680f707cc0c74079872a34a428f8d0080e3063c64081c518f500965dc8c23031e00946278b44804b2ee46118359031e009463e86832dd20022025cb4504a2063a00ec071016a01e40db80c9001a065c0048085005609ec025801d02ba09bc3ea809d0a5a14745404079836e4c6c0644071800a06da00ec0050e9e0074015815300c6029428c87d480df1c04318838c80d7141400480678026047a030c3891951017630b86af00ca032202cc059000a179202cc05900ba01842d984cb00ce0bac5f086d910ce1fe435385152442039499140678db221ac3ae88670ff2355c353843f0a2a395a030c42f0b65017602c80c9035e5d8c2d9805d085e1b6443488251ab60bac1c08be880bb00140df40598192006c64f842f19b500be199802e80ab051c216818e803b0074027d67d0191007600e800880730034064401d800a623c027801d00aa00e4b748bca80ab00e4027801d0a4d014e1aa925f13ad013e07481b080835df4064403986aa497c064403789fe064a014c00100a9004e00d80c8800303240008013005200dc02080c100710106060800d04f617cc1aa815d004609bc536955b10e61d6ca7c800300a100e613d8163004500de014801300020d540648361018207dc61c8bb1060a309a018cc2d184e23f4614402980260324014836102cd00a6000802a802700c40d8830b00020304064803103ee0d5401b850501820c2c057812901c606fc0c380ad0d5e556c14685191e224c4443a875d0ff61a1c3db8013032600a402686070732153429b81a9045612b201bc505061603040fb8037024203fc0658a6d020222ec085403780e217dc0f680af0252038c0a38123015900c60008031152200040188355011e0a345e740318c2e0d5402e80030be60d54536955b10e61d6ca7c8a7e805303c40ec40138a3a1c9c8b640018192006c0eb835501920d9c01880050036000400180131952325c66386830be610f4aa494f910d21e8c2088a85048a2bc2009c42f184a2eec53e98331921000600185330d6e0d9c13d801b05d2041c0e9850502fa00049de802902a216547eb801319221a0ca49861b15fd004e2f9814f2e323eb441d80130eb632a49a18c82806309ec00280c9003602140cc802303ee2cfc2179550805b1a0c62593571af10096001800880331ab42918685114100566698c2b189e2f02007c0150392007421180250dbe228c00c88ed000a003c484812f0276085c21780088033072400a8423004a1b7c00e8005001e1c3443092272ec600dc0fd97af042d0056211988f0032072400e80250dbe00b4446984b240a4bbc0fd821710c2110402785af114614649218014805b142c00c40258a0200663bc81c90032108c0128107079a014c0d1940d10c245fc44d805903f65d8ca9e8ed311d900960e4801d0dbe00642118005001e1c34430917f00a6009444d81fb0d7e5d8c29c88ed1da60682012c7790392014c02c889a80330064012988f0ef2108c083802d22d214c466d819703f6136428e91c4805b0724c47821719b624340f58008803300943bc801927c2085c215850511190066012988f032e108c3bc855507de14c469d801903f50096c47877903921b7c486984327c1007633c8208802b2d4c5e382fb19d9003e0e481650666226a006c00d2ea200340078aef04e60072007c00515fa00240c28ad3020a00348ac8a55066e185c56d86af22c22bc2006c00500120d540c2811710e61d6c00688a915a500360c285f3000653e45754005800a0034018834527d207f40a48631000a032403797630a12003c08280dd2f19003e9f48199019207f40a48005001200c434b815f02f64c7ca1c93192e59002e14b80c2800b03240028061001602f400a400b80120d94030800f0d2e5dac08282012ee602f4005863127d207f401680392ec61424a1c8199011a55d432f802105f2009402080f503161654033406180c218c4064810528721424004836300621a5c32f82012f26025405e80bb27d2066403385952e5a4c6442e926f143200e2033c1e1008610bc5a38a7d30923262030c067000a007202fc24f2342577a018c00502225b7c06480bd003b0584578401595fe0022007c0050012019c08896df15fd001611c8005001b003c13d4005800a003400e976b0f2600541a28735006204748ac401d8012007413782390afa032405e85ce800b0424005805f2baa002400e826f047200142e7857c800b017c030976b068a00149dd405f80c20074064800904de08e405e83cd0a72056c02f832f2ed600242be819f15062a047238a7c80bf0024a2c93c300bd0186030824301910186004801d04de08e406480bd079a14e4bb9976b00bf15f40cf8a83150229f415d8a5c803b017c0648365079a) (ReplayFast.packedGroup 6 0xc02c86b7004a003c2f981750026390c0648861244e10bc0148ae9004a0044721842f002e21848bf8074805301bcbb180708027325c6548cd51332087c0648513002500961858011005e000c0128017192210bc6544025861600440178335001e17cc21e94f910c2489c014861907be06340128a8502ea3352014c861244e007400b801109c20c2c017800300b21adc19a800f0be629f40ba8c990a9e00a41ec80cf229e2ba42899765019100a600b8011066a29f4197830b005e003c3078077007a1a0c00b800f09c200740018c9700de2ba40ba8c990c1e21a4412801100b21adc3808bbb051a0e2cb328c93193618a4b2a831f016e0efc0fc8090803b005c0088055192e0044a20801c804b1bdc4348861251a489c18896ac803b004401480178192006c1858011002e0074015802500c600c4662802d82aa00b2018c093001e14dca38402b89c2006c06081f7001e00440438cb516be03e4013853719490076064801b01820c2c00b81f7003a32a200bc00f002e2dec00ec0c90036337c00885f329f221842d791551785005e064801f003a0094270801b005603f428980111896219c3f78869103610f4341800f0c1e01dc06083e508124df41c28cf1006a117c99f8cfb098233a40238399002e08aa015c0111896219c3f78683001e183c03b801b004e14dc6628a49070a5e42012c0110d06032400d800f2f76146498880270a6e2efa00ec01b001e004400e8519004e14dc6528d150d0203b42f3401f8a16003a00ed7b9001f019c007401595e22ebc5e14013aeca2bc2007c013004a004400f83bd005600441de8015002600940078a830f2a1464542400f80060ef400e800f0c2e004c01280110be600dc09a8685006100de008879507ba615428c8cb88063331c4538cb6801f003c00180c11102563c955401d877a0054009802500220dd419b87950a322d3a007c003002a003c1818031003a03ea018c199027204fc84b80eb201500a602a8cde802b0ef40148013002200c400a8011005200c401287950a322d3c5e1806d11a900c6008801f00260094001802b994e2d7c3ca4029809e01040088013077a00a43428b4d00462d3a014c011002600940148bc100462f0a014c90b0071007e22a810d0027004c03583bc80270094216850100c20094008934310c216bc0098449003e00a4c2680c880532eec8aa8c24803f5f4c02e8bba80270044012934310c216bc30b85010192004c47e86ad00ca477c73380308027009406480110d06324c5df971712162bb2008c1b10a0a142c0568011009a004c09480af309e21e4356801f01c500460578011002604a428c80368023012c00981290056032402480ad015e03047888187100a00440218029227214dc0e34011802604a4008804301c63c8c2e480f7037a043a015c02b006f02b402480c88057004c094861700561c8c3578186805702bc43991ff10ea0d54025801302521be4021802b01c610f48e181c7030e066c01286af0076511c01b810e8097004c09480c900960d5492f819a809702bc0648049015a004c09485191e220304402804301c63c840e380250a6e046c79d913907a20daa024c505020e45a405940138026075a008c011000a06fc0248011802202bc021c43100a5004602180110099010e07180ab015e04a4351804b10ea202495c86a50b2a0604a0d8042809725d44b380ad028e03448b44011825216cc05580e3098a122433e81990a3a613c26c887510e63cc43fc88090eb607fc00840498a16012a013c0c1004e012406088988093451c09980f32151009e060850b1e76009c09990a901ca415407880db223d009e2608049018214142858027204601e46528ca700aa022c65686ab08b6190c07586cc80f3030481184c10be653e4435875d01d61532024c0c100f20124282850b0be6334c65a8055087a1a0c62593052fea0f94433880d01ee1fbc03d84c10a9a118c0bb80c5028601dc203815d08ae01f203dc50b196a0304266914680f3030409c813f0da5009e03c8489004d01e6282850b19a623f465340278182009c8a3804702660ee2013c0790a161dec260807b196a11fc15486ad004e03dc34085e70d9a48e4655817701aa05d4000807e80f701e4285805507ca1a0cbdd8c4b10ce1fbc52483851cbe18cca73807700c501e62858ca5198a610c3578bbe80ab10bc03c84e104260154651407989c2084c03c8c911946610c3578bba80f317cc901899b196901d65d78bba80e30f64028c8431925008e0388005018201d413d806300a2008c28c81f301920034137877680eb001403a4071800a01c403ac03f08620092038c00500c6146402ac79500a7142c0124015802a2d32025c0c900360152012c009004a032400d8660804b323c0048025031e185c2f9808d00ea0324082805300f60d548ac82712f4a070c289804b1ae231fa029c079031e185c012871f018201c404180531902609404240718e3e030403c80c9031e023403a85f30c2e009498d977d2dd60cbc82e954f00e21abc356826d26322f6c0668c7e80f300940648105011a1c7c03c80c101020d548ac820101ea020c2848088810303240408084810709ec04140758d0601d40dc408d8192063c03d8355004a5d4492f804b011a31f43418e0910c216bc047807100ba2ee2047c02500f61c7c060810506aa))) (q (ReplayFast.packedGroup 4 0x36282800e800700540098c2d002a003c001850b0b65000e007850b002a32a400c80c9020a000c00885e70d76005c00a800f0dee10f4625944110ce21842d7801d0a262f0cb74921d06aa0034100973326361424039804500420a0c02b8069096a4f1c1df8c9a803b4dfc3578bc28007006400186bb05fa0322001c003002a16ca00cc00f002e00740748011002a32e405a8019169d00760088017002a000c65c97bb1951005e0028cdf002b003c00880c9002a001408d81050046015403991d71156024c31997330a120d841f281d530b205c455e80070a6e017a00ac0c9085e004c0078011184a005400d8c390a324f340d28026802b00443418685026e309a009c015085e009400885f3002a1c3c0648013003a005c5a38287005600a400b809680571a14bb18c9307162eea014c013002e2d1c1438025002217cc00a870f10c245fc91380c9003a37bc1898ae90b9a5d8c0284015802e325c00f80c9003a005c00884e100b21adc00985e7004a17cc654870b13322184289917f2eca0052009c01300522a140088017003a009400180130052325c2f981ed000232a4721899910d2144c1ff94dd19ad00a60148017000600442178c9101920074bb1802d192500a600b80250022390c217886122fe2ba45d78c748027007400b801109c2) (q (ReplayFast.packedGroup 2 0x17cc6698a830c2e2f043578375169a1a148b2954f26ba21a41aa82291036080403997330a1200cc32f800b2e1e3324591915f2832332c1c285950c5a04f4003875480030004ba84013801a001401f800e801b003c282800d0006016c001800d19a6004400f8ca70d0616da006c003001a0324663801b21b5) (ReplayFast.packedGroup 0 0x240078505001a004c0648001020a0014001800f0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40145 : (runProg 6 (evenMask 217) (s40145,get4 s40145 0) p40145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h12 h15 h32 h40 h64 h78 h91 h96 h110 h112 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u3 := (R u12 (R u4 Z145 4) 12)
  have u2 := (R u12 (R u4 Z149 4) 12)
  have u8 := (R u12 (R u4 Z152 4) 12)
  have u20 := (R u12 (R u4 Z155 4) 12)
  have u36 := (R u12 (R u4 Z156 4) 12)
  have u76 := (R u12 Z546 12)
  have u14 := (R u78 Z652 78)
  have u104 := (R u40 Z2030 40)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40145 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3737,Z7113,(R u1 Z14 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z4990 u15 15) u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1949 u46 46),(R (R Z5481 u91 91) u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2762 53),(R Z5846 u112 112),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z304 u3 3) u8 8),(R (R (R Z4070 u15 15) u32 32) u96 96),Z7424,(R (R Z304 u3 3) u8 8)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5118 u32 32) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u110 Z2180 110),(R (R Z5590 u32 32) u96 96),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u57 Z2951 57),Z6202,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4370 u32 32) u96 96),Z7670,(R u78 Z626 78)⟩,⟨(R (R (R Z1441 u76 76) u91 91) u96 96),Z5248,(R (R (R Z1441 u76 76) u91 91) u96 96),(R (R (R Z1441 u76 76) u91 91) u96 96)⟩,⟨(R u110 (R u78 Z2381 78) 110),Z5655,(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6538,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z833,Z4566,Z833,Z833⟩,⟨(R u65 Z1703 65),Z5379,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,Z5741,Z2635,Z2635⟩,⟨Z3443,Z6839,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3786,(R Z7166 u64 64),(R u65 Z34 65)⟩,⟨Z1114,(R Z5019 u15 15),Z1114,Z1114⟩,⟨(R Z2025 u104 104),(R Z5508 u91 91),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u53 Z2819 53),Z5970,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4174 u120 120),Z7459,(R u68 Z365 68)⟩,⟨Z1290,Z5136,Z1290,Z1290⟩,⟨Z2216,(R (R Z5606 u32 32) u96 96),Z2216,Z2216⟩,⟨Z2999,Z6304,Z2999,Z2999⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z4434 u32 32) u96 96),(R Z7732 u64 64),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1485,Z5289,Z1485,Z1485⟩,⟨Z2412,(R Z5676 u120 120),Z2412,Z2412⟩,⟨Z3228,(R Z6626 u64 64),Z3228,Z3228⟩⟩,⟨⟨Z897,(R Z4634 u120 120),Z897,Z897⟩,⟨Z1761,Z5405,Z1761,Z1761⟩,⟨Z2695,(R Z5771 u112 112),Z2695,Z2695⟩,⟨Z3539,(R Z6900 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3830,Z7238,(R u68 Z170 68)⟩,⟨Z1146,(R Z5042 u15 15),Z1146,Z1146⟩,⟨(R u121 Z2112 121),(R Z5528 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2916 57),Z6070,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4236,Z7526,(R u65 Z431 65)⟩,⟨Z1322,(R (R Z5174 u112 112) u120 120),Z1322,Z1322⟩,⟨Z2242,(R (R Z5622 u32 32) u96 96),Z2242,Z2242⟩,⟨(R u121 Z3039 121),Z6366,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z4466 u32 32) u96 96),(R Z7826 u64 64),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u78 Z1532 78),Z5332,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2450 u112 112),Z5693,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3261,Z6732,Z3261,Z3261⟩⟩,⟨⟨Z944,(R Z4696 u120 120),Z944,Z944⟩,⟨Z1808,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1808,Z1808⟩,⟨(R u53 Z2726 53),Z5795,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3593,Z7002,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z225,Z3873,Z7351,Z225⟩,⟨Z1176,Z5077,Z1176,Z1176⟩,⟨(R Z2158 u46 46),Z5560,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2935 121),Z6134,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4310,(R Z7626 u64 64),(R Z545 u91 91)⟩,⟨Z1346,(R (R Z5218 u91 91) u120 120),Z1346,Z1346⟩,⟨Z2295,(R (R Z5638 u32 32) u96 96),Z2295,Z2295⟩,⟨Z3094,Z6474,Z3094,Z3094⟩⟩,⟨⟨Z747,Z4512,Z747,Z747⟩,⟨Z1593,Z5354,Z1593,Z1593⟩,⟨Z2576,Z5715,Z2576,Z2576⟩,⟨Z3341,Z6782,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4954 u15 15) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1888 53),(R Z5455 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2745 117),(R Z5821 u112 112),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3675,Z7071,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z7126,(R u65 Z22 65)⟩,⟨Z1078,(R Z4996 u15 15),Z1078,Z1078⟩,⟨(R Z1973 u104 104),(R Z5486 u91 91),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2786 117),(R Z5850 u112 112),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z316,(R Z4080 u15 15),Z7432,Z316⟩,⟨(R u57 Z1244 57),(R (R Z5122 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,(R (R (R Z5594 u32 32) u96 96) u120 120),Z2189,Z2189⟩,⟨(R u57 Z2955 57),Z6226,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4386,(R Z7686 u64 64),(R u78 Z631 78)⟩,⟨(R (R Z1446 u76 76) u96 96),Z5260,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨(R u110 Z2391 110),(R Z5659 u120 120),(R u110 Z2391 110),(R u110 Z2391 110)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6565 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4576 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1734 u2 2) u36 36),(R Z5386 u120 120),(R (R Z1734 u2 2) u36 36),(R (R Z1734 u2 2) u36 36)⟩,⟨Z2658,(R Z5747 u120 120),Z2658,Z2658⟩,⟨Z3477,(R Z6847 u64 64),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3792,Z7190,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1118,(R (R Z5025 u15 15) u120 120),Z1118,Z1118⟩,⟨Z2029,(R (R Z5512 u32 32) u96 96),Z2029,Z2029⟩,⟨(R u117 Z2843 117),Z5994,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4194 u91 91),(R Z7487 u64 64),(R u68 Z377 68)⟩,⟨Z1296,Z5147,Z1296,Z1296⟩,⟨Z2221,(R (R (R Z5610 u32 32) u96 96) u112 112),Z2221,Z2221⟩,⟨(R u57 Z3003 57),Z6314,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4442 u32 32) u96 96) u112 112),(R Z7762 u64 64),(R u78 Z686 78)⟩,⟨Z1497,(R (R Z5294 u112 112) u120 120),Z1497,Z1497⟩,⟨Z2438,(R Z5680 u112 112),Z2438,Z2438⟩,⟨(R Z3235 u64 64),(R Z6649 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z905,(R Z4650 u112 112),Z905,Z905⟩,⟨Z1765,(R Z5412 u120 120),Z1765,Z1765⟩,⟨Z2706,Z5776,Z2706,Z2706⟩,⟨Z3550,Z6939,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3839,(R Z7256 u64 64),(R u1 Z176 1)⟩,⟨Z1157,(R (R Z5051 u15 15) u120 120),Z1157,Z1157⟩,⟨(R u121 Z2121 121),(R Z5535 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2920 57),(R Z6097 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z465 u2 2) u14 14),(R Z4254 u91 91),(R Z7566 u64 64),(R (R Z465 u2 2) u14 14)⟩,⟨Z1329,Z5182,Z1329,Z1329⟩,⟨(R u12 Z2249 12),(R (R Z5626 u32 32) u96 96),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3074 u64 64),Z6390,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z735,Z4476,(R Z7848 u64 64),Z735⟩,⟨(R u78 Z1536 78),(R (R Z5342 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u40 Z2463 40),Z5697,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨(R (R Z3312 u96 96) u120 120),Z6743,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R Z964 u91 91),(R Z4716 u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1816,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1816,Z1816⟩,⟨(R u53 Z2731 53),(R Z5799 u112 112),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3602,(R Z7021 u64 64),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R Z251 u2 2) u8 8),Z3877,(R Z7376 u64 64),(R (R Z251 u2 2) u8 8)⟩,⟨Z1180,Z5085,Z1180,Z1180⟩,⟨(R u110 Z2163 110),Z5565,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u121 Z2939 121),Z6158,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R (R (R Z4320 u32 32) u91 91) u96 96),Z7635,(R u12 (R u4 Z555 4) 12)⟩,⟨Z1352,(R (R Z5236 u32 32) u96 96),Z1352,Z1352⟩,⟨(R Z2316 u46 46),(R (R Z5642 u32 32) u96 96),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3098,Z6494,Z3098,Z3098⟩⟩,⟨⟨Z751,(R Z4526 u112 112),Z751,Z751⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5359 u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2598,Z5722,Z2598,Z2598⟩,⟨Z3376,Z6797,Z3376,Z3376⟩⟩,⟨⟨Z1023,(R (R Z4975 u15 15) u120 120),Z1023,Z1023⟩,⟨(R u117 Z1905 117),(R Z5459 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2750 117),Z5827,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3696,Z7080,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,Z7135,(R u65 Z26 65)⟩,⟨Z1093,(R Z5004 u15 15),Z1093,Z1093⟩,⟨(R u40 Z1986 40),(R (R Z5491 u91 91) u112 112),(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R Z2805 u120 120),Z5862,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z323,(R (R Z4106 u15 15) u120 120),Z7439,Z323⟩,⟨(R u121 Z1268 121),(R (R Z5126 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,(R (R Z5598 u32 32) u96 96),Z2198,Z2198⟩,⟨(R u121 Z2975 121),Z6274,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z637,Z4410,Z7695,Z637⟩,⟨Z1455,(R Z5264 u120 120),Z1455,Z1455⟩,⟨(R (R u110 Z2395 110) u112 112),Z5664,(R (R u110 Z2395 110) u112 112),(R (R u110 Z2395 110) u112 112)⟩,⟨(R Z3183 u46 46),Z6582,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z864,Z4600,Z864,Z864⟩,⟨Z1741,Z5394,Z1741,Z1741⟩,⟨Z2663,Z5752,Z2663,Z2663⟩,⟨Z3501,Z6885,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3806,(R Z7201 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1125,(R Z5031 u15 15),Z1125,Z1125⟩,⟨(R u40 Z2044 40),(R (R Z5516 u32 32) u96 96),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u117 Z2847 117),Z6022,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4208,Z7507,(R u65 Z415 65)⟩,⟨Z1305,Z5157,Z1305,Z1305⟩,⟨Z2225,(R (R Z5614 u32 32) u96 96),Z2225,Z2225⟩,⟨(R u57 Z3013 57),Z6338,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4450 u32 32) u96 96),(R Z7781 u64 64),(R u78 Z690 78)⟩,⟨Z1505,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1505,Z1505⟩,⟨Z2442,Z5684,Z2442,Z2442⟩,⟨Z3245,(R Z6685 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z914,(R (R Z4658 u112 112) u120 120),Z914,Z914⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R (R Z5418 u32 32) u91 91) u96 96),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R Z2715 u120 120),(R Z5783 u120 120),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3568,Z6972,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3858,Z7285,(R u65 Z206 65)⟩,⟨Z1162,(R Z5058 u91 91),Z1162,Z1162⟩,⟨(R u121 Z2128 121),(R Z5547 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),Z6106,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z485 78),Z4266,(R Z7577 u64 64),(R u78 Z485 78)⟩,⟨Z1336,Z5192,Z1336,Z1336⟩,⟨Z2271,(R (R Z5630 u32 32) u96 96),Z2271,Z2271⟩,⟨Z3085,Z6410,Z3085,Z3085⟩⟩,⟨⟨Z739,(R Z4488 u112 112),Z739,Z739⟩,⟨(R u78 Z1546 78),(R (R Z5346 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5702 u120 120),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z6752,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z969 u91 91),Z4732,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1854 68),(R Z5443 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),(R Z5807 u120 120),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3620,Z7041,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3881,Z7400,(R u78 Z262 78)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u32 32),(R (R Z5095 u91 91) u112 112),(R (R (R Z1207 u8 8) u20 20) u32 32),(R (R (R Z1207 u8 8) u20 20) u32 32)⟩,⟨(R u110 Z2169 110),(R Z5573 u120 120),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u121 Z2943 121),(R Z6168 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u12 (R u4 Z563 4) 12),(R Z4330 u91 91),Z7644,(R u12 (R u4 Z563 4) 12)⟩,⟨Z1364,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1364,Z1364⟩,⟨(R u110 Z2322 110),(R (R Z5646 u32 32) u96 96),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3102,Z6502,Z3102,Z3102⟩⟩,⟨⟨Z755,(R Z4538 u120 120),Z755,Z755⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5366 u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2607,Z5731,Z2607,Z2607⟩,⟨Z3384,Z6819,Z3384,Z3384⟩⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z4982 u15 15) u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),(R (R Z5469 u91 91) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2754 53),Z5837,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3712,Z7095,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3778,(R Z7151 u64 64),(R u65 Z30 65)⟩,⟨Z1104,(R Z5012 u15 15),Z1104,Z1104⟩,⟨Z2018,(R (R Z5503 u91 91) u120 120),Z2018,Z2018⟩,⟨(R u53 Z2809 53),(R Z5870 u120 120),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z330,(R (R Z4140 u32 32) u96 96),Z7444,Z330⟩,⟨(R u121 Z1280 121),Z5132,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2211,(R (R Z5602 u32 32) u96 96),Z2211,Z2211⟩,⟨(R u121 Z2979 121),Z6298,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z641,(R (R Z4426 u32 32) u96 96),(R Z7717 u64 64),Z641⟩,⟨Z1474,(R Z5281 u120 120),Z1474,Z1474⟩,⟨Z2404,Z5670,Z2404,Z2404⟩,⟨(R u110 Z3203 110),Z6610,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R (R Z887 u2 2) u20 20),Z4614,(R (R Z887 u2 2) u20 20),(R (R Z887 u2 2) u20 20)⟩,⟨Z1750,(R Z5401 u112 112),Z1750,Z1750⟩,⟨Z2668,Z5760,Z2668,Z2668⟩,⟨Z3531,Z6893,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3826,Z7228,(R u68 Z164 68)⟩,⟨Z1129,(R (R Z5037 u15 15) u112 112),Z1129,Z1129⟩,⟨Z2083,(R (R Z5520 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u40 Z2869 40),Z6038,(R u40 Z2869 40),(R u40 Z2869 40)⟩⟩,⟨⟨(R u65 Z424 65),Z4224,Z7514,(R u65 Z424 65)⟩,⟨Z1315,(R Z5168 u120 120),Z1315,Z1315⟩,⟨Z2238,(R (R (R Z5618 u32 32) u96 96) u112 112),Z2238,Z2238⟩,⟨(R u121 Z3027 121),Z6350,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z4458 u32 32) u96 96),(R Z7795 u64 64),(R u110 (R u78 Z694 78) 110)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5323 u91 91) u120 120),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2446,(R (R Z5689 u112 112) u120 120),Z2446,Z2446⟩,⟨Z3257,(R Z6706 u64 64),Z3257,Z3257⟩⟩,⟨⟨Z930,(R Z4668 u112 112),Z930,Z930⟩,⟨Z1799,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1799,Z1799⟩,⟨(R u53 Z2721 53),Z5791,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3577,Z6989,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3862,Z7295,(R u65 Z213 65)⟩,⟨Z1167,Z5071,Z1167,Z1167⟩,⟨Z2140,Z5553,Z2140,Z2140⟩,⟨(R u121 Z2931 121),Z6122,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z532,Z4292,(R Z7596 u64 64),Z532⟩,⟨Z1340,(R Z5204 u120 120),Z1340,Z1340⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3090,Z6450,Z3090,Z3090⟩⟩,⟨⟨Z743,Z4502,Z743,Z743⟩,⟨Z1566,(R (R Z5350 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5710 u112 112),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3325,Z6771,Z3325,Z3325⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4929 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,(R Z5448 u91 91),Z1871,Z1871⟩,⟨(R u117 Z2741 117),Z5814,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3641,(R Z7052 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z277,Z3885,(R Z7410 u64 64),Z277⟩,⟨(R Z1229 u96 96),Z5114,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u110 Z2175 110),Z5584,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u57 Z2947 57),Z6190,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z618,(R Z4346 u91 91),Z7650,Z618⟩,⟨(R u12 Z1397 12),(R (R Z5244 u32 32) u96 96),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2334,(R (R Z5650 u32 32) u96 96),Z2334,Z2334⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6528,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R (R (R Z782 u8 8) u14 14) u15 15) u32 32),Z4548,(R (R (R (R Z782 u8 8) u14 14) u15 15) u32 32),(R (R (R (R Z782 u8 8) u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1692 65),Z5374,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z5735 u112 112),Z2611,Z2611⟩,⟨Z3412,(R Z6828 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u117 Z1059 117),(R (R (R Z4986 u15 15) u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,(R Z5475 u91 91),Z1924,Z1924⟩,⟨(R u53 Z2758 53),(R Z5842 u112 112),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3719,Z7107,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3738,(R Z7117 u64 64),(R u1 Z16 1)⟩,⟨(R u117 Z1069 117),(R Z4991 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u110 Z1959 110),(R Z5482 u91 91),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u53 Z2763 53),(R (R Z5847 u112 112) u120 120),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z309,(R (R (R Z4072 u15 15) u32 32) u96 96),Z7426,Z309⟩,⟨Z1235,(R (R Z5119 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u110 Z2181 110),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u57 Z2952 57),Z6206,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4372 u32 32) u96 96),(R Z7672 u64 64),(R u78 Z627 78)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z5251 u112 112),(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R u110 Z2382 110),(R Z5656 u112 112),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6550,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4570,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z5381,Z1706,Z1706⟩,⟨Z2639,Z5742,Z2639,Z2639⟩,⟨Z3446,Z6840,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3787,(R Z7171 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1115,(R Z5021 u15 15),Z1115,Z1115⟩,⟨(R Z2026 u104 104),(R (R Z5509 u32 32) u96 96),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2820 53),Z5974,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4176 u120 120),(R Z7460 u64 64),(R u68 Z366 68)⟩,⟨Z1291,Z5137,Z1291,Z1291⟩,⟨Z2217,(R (R Z5607 u32 32) u96 96),Z2217,Z2217⟩,⟨(R u57 Z3000 57),Z6305,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4436 u32 32) u96 96),Z7733,(R u78 Z683 78)⟩,⟨Z1487,Z5290,Z1487,Z1487⟩,⟨Z2413,Z5677,Z2413,Z2413⟩,⟨(R Z3232 u64 64),Z6634,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z899,(R Z4636 u120 120),Z899,Z899⟩,⟨Z1762,Z5407,Z1762,Z1762⟩,⟨Z2696,(R Z5772 u112 112),Z2696,Z2696⟩,⟨Z3540,Z6909,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3833,Z7246,(R u68 Z173 68)⟩,⟨Z1151,(R (R Z5043 u15 15) u120 120),Z1151,Z1151⟩,⟨(R u121 Z2115 121),Z5529,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2917 57),Z6074,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z436,(R Z4240 u120 120),Z7528,Z436⟩,⟨Z1325,(R Z5176 u112 112),Z1325,Z1325⟩,⟨Z2243,(R (R Z5623 u32 32) u96 96),Z2243,Z2243⟩,⟨Z3052,Z6370,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4468 u32 32) u96 96),(R Z7831 u64 64),(R u78 Z699 78)⟩,⟨Z1533,(R Z5336 u120 120),Z1533,Z1533⟩,⟨(R Z2451 u112 112),(R Z5694 u120 120),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3263,Z6736,Z3263,Z3263⟩⟩,⟨⟨Z947,Z4698,Z947,Z947⟩,⟨Z1813,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1813,Z1813⟩,⟨(R u53 Z2727 53),(R Z5796 u112 112),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3594,Z7006,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z228,Z3874,(R Z7361 u64 64),Z228⟩,⟨Z1177,Z5078,Z1177,Z1177⟩,⟨(R Z2159 u46 46),(R Z5562 u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2936 121),Z6138,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),Z4312,(R Z7631 u64 64),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1347,(R (R Z5222 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2308,(R (R (R Z5639 u32 32) u96 96) u120 120),Z2308,Z2308⟩,⟨Z3095,Z6486,Z3095,Z3095⟩⟩,⟨⟨Z748,Z4518,Z748,Z748⟩,⟨Z1594,(R Z5356 u112 112),Z1594,Z1594⟩,⟨Z2581,Z5717,Z2581,Z2581⟩,⟨Z3372,Z6783,Z3372,Z3372⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z4958 u15 15) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1891 53),(R Z5456 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2747 117),(R Z5822 u112 112),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3677,Z7072,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R Z7127 u64 64),(R u65 Z23 65)⟩,⟨Z1087,(R Z4997 u15 15),Z1087,Z1087⟩,⟨Z1977,(R (R Z5488 u91 91) u112 112),Z1977,Z1977⟩,⟨(R u117 Z2787 117),(R Z5853 u120 120),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z317,(R Z4090 u15 15),(R Z7433 u64 64),Z317⟩,⟨(R u57 Z1245 57),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2191,(R (R Z5595 u32 32) u96 96),Z2191,Z2191⟩,⟨(R u57 Z2956 57),(R Z6232 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4394 u112 112),(R Z7687 u64 64),(R u78 Z633 78)⟩,⟨Z1447,(R Z5261 u112 112),Z1447,Z1447⟩,⟨(R u110 (R u78 Z2392 78) 110),Z5660,(R u110 (R u78 Z2392 78) 110),(R u110 (R u78 Z2392 78) 110)⟩,⟨(R Z3180 u64 64),(R Z6566 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4590,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1735 u2 2) u36 36),Z5389,(R (R Z1735 u2 2) u36 36),(R (R Z1735 u2 2) u36 36)⟩,⟨Z2659,(R Z5748 u120 120),Z2659,Z2659⟩,⟨Z3486,Z6848,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3801,Z7191,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1121,(R Z5026 u15 15),Z1121,Z1121⟩,⟨(R u40 Z2032 40),(R (R Z5513 u32 32) u96 96),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u117 Z2844 117),Z5998,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4202 u32 32) u96 96),(R Z7488 u64 64),(R Z384 u104 104)⟩,⟨Z1299,(R Z5153 u120 120),Z1299,Z1299⟩,⟨Z2222,(R (R Z5611 u32 32) u96 96),Z2222,Z2222⟩,⟨(R u57 Z3010 57),Z6318,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z7767 u64 64),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1498,(R Z5296 u112 112),Z1498,Z1498⟩,⟨Z2439,Z5681,Z2439,Z2439⟩,⟨Z3237,Z6677,Z3237,Z3237⟩⟩,⟨⟨Z908,(R Z4652 u112 112),Z908,Z908⟩,⟨Z1782,(R Z5413 u120 120),Z1782,Z1782⟩,⟨Z2707,(R Z5779 u120 120),Z2707,Z2707⟩,⟨Z3563,(R Z6945 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3840,(R Z7264 u64 64),(R u1 Z180 1)⟩,⟨Z1158,(R (R Z5052 u15 15) u120 120),Z1158,Z1158⟩,⟨(R u121 Z2123 121),Z5536,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),(R Z6098 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4256 u91 91),Z7568,(R u78 Z472 78)⟩,⟨Z1330,(R Z5183 u120 120),Z1330,Z1330⟩,⟨Z2254,(R (R Z5627 u32 32) u96 96),Z2254,Z2254⟩,⟨(R Z3075 u64 64),Z6394,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z736,Z4478,(R Z7852 u64 64),Z736⟩,⟨(R u78 Z1543 78),(R (R Z5343 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u40 Z2472 40),(R Z5698 u120 120),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨(R (R Z3313 u96 96) u112 112),Z6745,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z966,(R Z4718 u120 120),Z966,Z966⟩,⟨Z1817,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1817,Z1817⟩,⟨(R u53 Z2732 53),(R Z5800 u112 112),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3603,(R Z7035 u64 64),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),Z3878,(R Z7396 u64 64),(R (R Z253 u2 2) u14 14)⟩,⟨Z1181,(R Z5088 u91 91),Z1181,Z1181⟩,⟨Z2164,(R (R Z5568 u112 112) u120 120),Z2164,Z2164⟩,⟨(R u121 Z2940 121),Z6162,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R Z4322 u91 91),Z7641,(R u12 (R u4 Z557 4) 12)⟩,⟨Z1353,(R (R Z5237 u32 32) u96 96),Z1353,Z1353⟩,⟨(R Z2318 u46 46),(R (R (R Z5643 u32 32) u96 96) u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3099,Z6497,Z3099,Z3099⟩⟩,⟨⟨Z752,(R Z4528 u112 112),Z752,Z752⟩,⟨(R (R Z1601 u91 91) u96 96),Z5360,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2599,Z5724,Z2599,Z2599⟩,⟨Z3378,Z6801,Z3378,Z3378⟩⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z4979 u15 15) u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),(R (R Z5460 u91 91) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),(R Z5833 u120 120),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3707,(R Z7081 u64 64),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R Z7136 u64 64),(R u65 Z27 65)⟩,⟨Z1098,(R (R Z5005 u15 15) u112 112),Z1098,Z1098⟩,⟨Z1995,(R (R Z5492 u91 91) u112 112),Z1995,Z1995⟩,⟨Z2806,(R Z5864 u120 120),Z2806,Z2806⟩⟩,⟨⟨Z327,(R (R Z4108 u15 15) u120 120),Z7441,Z327⟩,⟨(R u121 Z1270 121),Z5127,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2204,(R (R Z5599 u32 32) u96 96),Z2204,Z2204⟩,⟨(R u121 Z2976 121),Z6286,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z638,Z4420,(R Z7696 u64 64),Z638⟩,⟨Z1469,Z5266,Z1469,Z1469⟩,⟨Z2401,(R Z5665 u112 112),Z2401,Z2401⟩,⟨(R u110 Z3196 110),Z6594,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨Z873,(R Z4606 u120 120),Z873,Z873⟩,⟨Z1744,Z5396,Z1744,Z1744⟩,⟨Z2665,Z5753,Z2665,Z2665⟩,⟨Z3506,Z6889,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3808,Z7213,(R u68 Z160 68)⟩,⟨Z1126,(R (R Z5032 u15 15) u120 120),Z1126,Z1126⟩,⟨(R u40 (R (R Z2052 u8 8) u36 36) 40),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u40 (R (R Z2052 u8 8) u36 36) 40),(R u40 (R (R Z2052 u8 8) u36 36) 40)⟩,⟨(R u117 Z2848 117),(R Z6026 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4212,Z7509,(R u65 Z418 65)⟩,⟨Z1310,(R Z5158 u112 112),Z1310,Z1310⟩,⟨Z2233,(R (R Z5615 u32 32) u96 96),Z2233,Z2233⟩,⟨(R u57 Z3014 57),Z6342,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4452 u32 32) u96 96),Z7788,(R u110 (R u78 Z691 78) 110)⟩,⟨Z1507,(R Z5319 u91 91),Z1507,Z1507⟩,⟨Z2443,Z5686,Z2443,Z2443⟩,⟨Z3246,(R Z6686 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z915,(R (R Z4660 u112 112) u120 120),Z915,Z915⟩,⟨Z1792,(R (R Z5424 u91 91) u112 112),Z1792,Z1792⟩,⟨Z2716,(R Z5785 u120 120),Z2716,Z2716⟩,⟨Z3572,Z6975,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3859,(R Z7286 u64 64),(R u65 Z207 65)⟩,⟨Z1163,Z5059,Z1163,Z1163⟩,⟨Z2131,Z5550,Z2131,Z2131⟩,⟨(R u57 Z2928 57),Z6110,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z490 u76 76),Z4268,Z7578,(R Z490 u76 76)⟩,⟨Z1337,(R (R Z5195 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2276,(R (R Z5631 u32 32) u96 96),Z2276,Z2276⟩,⟨Z3086,Z6414,Z3086,Z3086⟩⟩,⟨⟨Z740,Z4490,Z740,Z740⟩,⟨(R Z1548 u96 96),(R (R Z5347 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5703 u120 120),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3317,Z6759,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4908 u15 15) u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),(R Z5445 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),(R Z5811 u120 120),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3633,Z7042,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3882,Z7401,(R u78 Z263 78)⟩,⟨(R (R (R Z1208 u8 8) u20 20) u32 32),(R Z5101 u91 91),(R (R (R Z1208 u8 8) u20 20) u32 32),(R (R (R Z1208 u8 8) u20 20) u32 32)⟩,⟨Z2171,Z5576,Z2171,Z2171⟩,⟨(R u121 Z2944 121),Z6174,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R Z4334 u91 91),Z7645,(R u12 (R u4 Z564 4) 12)⟩,⟨Z1365,(R (R Z5241 u32 32) u96 96),Z1365,Z1365⟩,⟨(R u110 Z2323 110),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3103,Z6513,Z3103,Z3103⟩⟩,⟨⟨Z756,(R Z4540 u120 120),Z756,Z756⟩,⟨Z1659,Z5368,Z1659,Z1659⟩,⟨Z2608,(R Z5732 u112 112),Z2608,Z2608⟩,⟨Z3385,Z6820,Z3385,Z3385⟩⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z4983 u15 15) u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),(R Z5470 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2755 53),(R Z5838 u112 112),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3713,Z7097,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3780,Z7155,(R u65 Z31 65)⟩,⟨Z1105,(R (R Z5014 u15 15) u112 112),Z1105,Z1105⟩,⟨Z2021,(R (R Z5504 u91 91) u120 120),Z2021,Z2021⟩,⟨(R u53 Z2810 53),(R Z5871 u120 120),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z332,Z4142,Z7451,Z332⟩,⟨(R Z1282 u91 91),Z5133,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2212,(R (R Z5603 u32 32) u96 96),Z2212,Z2212⟩,⟨(R u121 Z2980 121),Z6301,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z651,(R (R Z4428 u32 32) u96 96),Z7724,Z651⟩,⟨Z1475,Z5283,Z1475,Z1475⟩,⟨Z2406,Z5672,Z2406,Z2406⟩,⟨(R u110 Z3204 110),Z6618,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R (R Z888 u2 2) u20 20),(R Z4622 u112 112),(R (R Z888 u2 2) u20 20),(R (R Z888 u2 2) u20 20)⟩,⟨Z1752,(R Z5402 u112 112),Z1752,Z1752⟩,⟨Z2671,(R Z5761 u112 112),Z2671,Z2671⟩,⟨Z3534,Z6894,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3827,Z7230,(R u68 Z166 68)⟩,⟨Z1134,(R (R (R Z5038 u15 15) u112 112) u120 120),Z1134,Z1134⟩,⟨(R u57 Z2086 57),Z5521,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u40 Z2878 40),Z6042,(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4226 u112 112),Z7517,(R u65 Z427 65)⟩,⟨Z1316,Z5170,Z1316,Z1316⟩,⟨Z2239,(R (R Z5619 u32 32) u96 96),Z2239,Z2239⟩,⟨(R u121 Z3028 121),Z6354,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4460 u32 32) u96 96),(R Z7796 u64 64),(R u78 Z695 78)⟩,⟨(R Z1525 u14 14),(R (R Z5327 u32 32) u96 96),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2447,(R Z5690 u112 112),Z2447,Z2447⟩,⟨Z3258,(R Z6708 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z935,(R Z4672 u112 112),Z935,Z935⟩,⟨Z1802,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1802,Z1802⟩,⟨(R u53 Z2722 53),(R Z5792 u120 120),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3579,Z6990,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3863,(R Z7306 u64 64),(R u65 Z214 65)⟩,⟨Z1169,Z5072,Z1169,Z1169⟩,⟨Z2145,(R Z5555 u120 120),Z2145,Z2145⟩,⟨(R u121 Z2932 121),Z6126,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4296,Z7602,(R (R Z540 u76 76) u91 91)⟩,⟨Z1342,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1342,Z1342⟩,⟨(R Z2292 u76 76),(R (R (R Z5635 u32 32) u96 96) u112 112),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3091,Z6454,Z3091,Z3091⟩⟩,⟨⟨Z744,Z4504,Z744,Z744⟩,⟨Z1568,(R (R Z5351 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5712,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3331,(R Z6778 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4933 u15 15) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R Z5451 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),(R Z5817 u112 112),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3644,(R Z7067 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z281,Z3886,Z7412,Z281⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5115 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2176,(R (R Z5587 u32 32) u96 96),Z2176,Z2176⟩,⟨(R u57 Z2948 57),Z6194,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z619,(R (R Z4354 u91 91) u120 120),(R Z7651 u64 64),Z619⟩,⟨Z1398,(R (R Z5245 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2347,(R (R Z5651 u32 32) u96 96),Z2347,Z2347⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6530 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z786 78),Z4554,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u65 Z1694 65),(R Z5375 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z5736 u112 112),Z2613,Z2613⟩,⟨Z3415,Z6831,Z3415,Z3415⟩⟩,⟨⟨(R u117 Z1062 117),(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u40 Z1925 40),(R Z5476 u91 91),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u53 Z2759 53),(R (R Z5843 u112 112) u120 120),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3722,Z7108,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3739,Z7118,(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1070,(R Z4992 u15 15),Z1070,Z1070⟩,⟨(R u110 Z1968 110),(R Z5483 u91 91),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2784 117),(R (R Z5848 u112 112) u120 120),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z310,(R Z4074 u15 15),Z7429,Z310⟩,⟨(R u57 Z1239 57),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2182,(R (R Z5592 u32 32) u96 96),Z2182,Z2182⟩,⟨(R u57 Z2953 57),Z6214,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4374,Z7679,(R u78 Z628 78)⟩,⟨(R (R Z1444 u76 76) u91 91),Z5257,(R (R Z1444 u76 76) u91 91),(R (R Z1444 u76 76) u91 91)⟩,⟨(R u110 (R u78 Z2383 78) 110),Z5657,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6558,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4572,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5382,Z1712,Z1712⟩,⟨Z2646,(R Z5743 u120 120),Z2646,Z2646⟩,⟨Z3470,Z6843,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3789,(R Z7172 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1116,(R (R Z5022 u15 15) u112 112),Z1116,Z1116⟩,⟨(R Z2027 u104 104),(R (R Z5510 u32 32) u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u53 Z2821 53),Z5982,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4186,(R Z7467 u64 64),(R u68 Z371 68)⟩,⟨Z1293,(R Z5141 u112 112),Z1293,Z1293⟩,⟨Z2219,(R (R Z5608 u32 32) u96 96),Z2219,Z2219⟩,⟨(R u57 Z3001 57),Z6306,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4438 u32 32) u96 96),(R Z7747 u64 64),(R u78 Z684 78)⟩,⟨Z1495,(R Z5292 u112 112),Z1495,Z1495⟩,⟨Z2415,Z5678,Z2415,Z2415⟩,⟨(R Z3233 u64 64),Z6642,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z901,Z4638,Z901,Z901⟩,⟨Z1763,(R Z5408 u120 120),Z1763,Z1763⟩,⟨Z2700,(R Z5773 u112 112),Z2700,Z2700⟩,⟨Z3543,(R Z6916 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u76 76),Z3835,(R Z7247 u64 64),(R (R u68 Z174 68) u76 76)⟩,⟨Z1153,(R Z5044 u15 15),Z1153,Z1153⟩,⟨(R u121 Z2117 121),Z5531,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2918 57),Z6082,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z440,Z4242,Z7529,Z440⟩,⟨Z1326,(R Z5177 u112 112),Z1326,Z1326⟩,⟨Z2245,(R (R Z5624 u32 32) u96 96),Z2245,Z2245⟩,⟨Z3072,Z6374,Z3072,Z3072⟩⟩,⟨⟨Z732,Z4470,(R Z7832 u64 64),Z732⟩,⟨(R u78 Z1534 78),(R (R Z5340 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u40 Z2459 40),Z5695,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3291,Z6738,Z3291,Z3291⟩⟩,⟨⟨Z950,Z4704,Z950,Z950⟩,⟨Z1814,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1814,Z1814⟩,⟨(R u53 Z2728 53),(R Z5797 u112 112),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3595,(R Z7008 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R (R Z249 u2 2) u8 8) u14 14),Z3875,Z7362,(R (R (R Z249 u2 2) u8 8) u14 14)⟩,⟨Z1178,(R Z5081 u112 112),Z1178,Z1178⟩,⟨(R Z2161 u46 46),Z5563,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2937 121),Z6142,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z4314 u91 91),(R Z7632 u64 64),(R u12 (R u4 Z551 4) 12)⟩,⟨Z1348,(R Z5228 u112 112),Z1348,Z1348⟩,⟨Z2310,(R (R Z5640 u32 32) u96 96),Z2310,Z2310⟩,⟨Z3096,(R Z6490 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z749,Z4520,Z749,Z749⟩,⟨Z1595,Z5357,Z1595,Z1595⟩,⟨Z2582,(R Z5718 u112 112),Z2582,Z2582⟩,⟨Z3373,Z6784,Z3373,Z3373⟩⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z4966 u15 15) u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1900 117),(R (R Z5457 u91 91) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2748 117),Z5823,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3686,Z7077,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,Z7128,(R u65 Z24 65)⟩,⟨Z1088,(R Z4999 u15 15),Z1088,Z1088⟩,⟨(R u40 Z1982 40),(R (R Z5489 u91 91) u112 112),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u117 Z2788 117),Z5856,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z321,(R (R Z4094 u15 15) u112 112),Z7434,Z321⟩,⟨(R u57 Z1248 57),(R (R Z5124 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,(R (R Z5596 u32 32) u96 96),Z2194,Z2194⟩,⟨(R u121 Z2973 121),Z6234,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4398,Z7688,(R u78 Z634 78)⟩,⟨Z1450,Z5262,Z1450,Z1450⟩,⟨(R u110 (R u78 Z2393 78) 110),Z5661,(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6568 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4594 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1738 u2 2) u36 36),(R Z5390 u112 112),(R (R Z1738 u2 2) u36 36),(R (R Z1738 u2 2) u36 36)⟩,⟨Z2660,(R Z5749 u120 120),Z2660,Z2660⟩,⟨Z3491,(R Z6882 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3803,Z7197,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1123,(R Z5028 u15 15),Z1123,Z1123⟩,⟨(R u40 Z2033 40),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u117 Z2845 117),Z6010,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z387,(R (R Z4204 u32 32) u96 96),Z7502,Z387⟩,⟨Z1300,Z5155,Z1300,Z1300⟩,⟨Z2223,(R (R Z5612 u32 32) u96 96),Z2223,Z2223⟩,⟨(R u57 Z3011 57),Z6322,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z4446 u32 32) u96 96),(R Z7768 u64 64),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1499,(R Z5297 u112 112),Z1499,Z1499⟩,⟨Z2440,Z5682,Z2440,Z2440⟩,⟨Z3243,Z6678,Z3243,Z3243⟩⟩,⟨⟨Z911,(R Z4654 u112 112),Z911,Z911⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z5414 u120 120),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R Z2713 u120 120),Z5780,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3564,(R Z6958 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3841,(R Z7271 u64 64),(R u1 Z186 1)⟩,⟨Z1160,(R (R Z5053 u15 15) u120 120),Z1160,Z1160⟩,⟨(R u121 Z2125 121),(R Z5538 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),(R Z6100 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4262 u32 32) u96 96),Z7573,(R u78 Z473 78)⟩,⟨Z1331,Z5184,Z1331,Z1331⟩,⟨(R u12 Z2255 12),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3083,(R Z6398 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z737,Z4480,Z737,Z737⟩,⟨Z1544,(R (R Z5344 u32 32) u96 96),Z1544,Z1544⟩,⟨(R (R Z2477 u46 46) u64 64),Z5699,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z6746,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z967 u91 91),(R Z4720 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1848 68),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),(R Z5801 u112 112),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3611,(R Z7036 u64 64),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R (R (R Z254 u2 2) u8 8) u14 14),Z3879,(R Z7397 u64 64),(R (R (R Z254 u2 2) u8 8) u14 14)⟩,⟨Z1182,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1182,Z1182⟩,⟨Z2166,(R Z5570 u112 112),Z2166,Z2166⟩,⟨(R u121 Z2941 121),Z6164,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u12 (R u4 Z560 4) 12),(R Z4324 u91 91),(R Z7642 u64 64),(R u12 (R u4 Z560 4) 12)⟩,⟨Z1358,(R (R Z5238 u32 32) u96 96),Z1358,Z1358⟩,⟨(R Z2319 u46 46),(R (R Z5644 u32 32) u96 96),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3100,Z6498,Z3100,Z3100⟩⟩,⟨⟨Z753,Z4530,Z753,Z753⟩,⟨(R (R Z1602 u91 91) u96 96),Z5361,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2600,(R Z5725 u112 112),Z2600,Z2600⟩,⟨Z3380,Z6803,Z3380,Z3380⟩⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z4980 u15 15) u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),(R Z5464 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2752 117),(R Z5834 u120 120),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3708,Z7093,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3775,Z7143,(R u65 Z28 65)⟩,⟨Z1101,(R Z5006 u15 15),Z1101,Z1101⟩,⟨Z2003,(R (R Z5493 u91 91) u112 112),Z2003,Z2003⟩,⟨(R u53 Z2807 53),Z5866,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z328,(R Z4116 u15 15),Z7442,Z328⟩,⟨(R u121 Z1271 121),Z5129,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,(R (R Z5600 u32 32) u96 96),Z2207,Z2207⟩,⟨(R u121 Z2977 121),(R Z6289 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z639,(R (R Z4422 u32 32) u96 96),Z7703,Z639⟩,⟨Z1472,Z5268,Z1472,Z1472⟩,⟨Z2402,Z5667,Z2402,Z2402⟩,⟨Z3197,(R Z6597 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z882,(R Z4608 u120 120),Z882,Z882⟩,⟨Z1746,(R Z5398 u112 112),Z1746,Z1746⟩,⟨Z2666,(R Z5757 u120 120),Z2666,Z2666⟩,⟨Z3528,Z6891,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3809,(R Z7226 u64 64),(R u68 Z162 68)⟩,⟨Z1127,(R Z5035 u15 15),Z1127,Z1127⟩,⟨(R u40 (R (R Z2053 u8 8) u36 36) 40),(R (R Z5518 u32 32) u96 96),(R u40 (R (R Z2053 u8 8) u36 36) 40),(R u40 (R (R Z2053 u8 8) u36 36) 40)⟩,⟨(R Z2857 u120 120),(R Z6028 u64 64),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4216,Z7510,(R u65 Z421 65)⟩,⟨Z1311,Z5164,Z1311,Z1311⟩,⟨Z2236,(R (R Z5616 u32 32) u96 96),Z2236,Z2236⟩,⟨(R u57 Z3015 57),(R Z6346 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4454 u32 32) u96 96) u120 120),(R Z7790 u64 64),(R u78 Z692 78)⟩,⟨Z1509,(R (R Z5320 u91 91) u112 112),Z1509,Z1509⟩,⟨Z2444,(R Z5687 u112 112),Z2444,Z2444⟩,⟨Z3247,(R Z6688 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z916,(R Z4662 u112 112),Z916,Z916⟩,⟨Z1794,(R Z5425 u91 91),Z1794,Z1794⟩,⟨(R Z2717 u120 120),(R Z5789 u112 112),(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3574,Z6979,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3860,(R Z7291 u64 64),(R u65 Z208 65)⟩,⟨Z1164,(R (R Z5060 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2136,Z5551,Z2136,Z2136⟩,⟨(R u57 Z2929 57),Z6114,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z493,Z4274,Z7586,Z493⟩,⟨Z1338,Z5197,Z1338,Z1338⟩,⟨Z2282,(R (R (R Z5632 u32 32) u96 96) u112 112),Z2282,Z2282⟩,⟨Z3087,Z6418,Z3087,Z3087⟩⟩,⟨⟨Z741,(R Z4498 u120 120),Z741,Z741⟩,⟨Z1553,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5704 u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3321,(R Z6763 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4924 u15 15) u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),(R Z5446 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2739 117),(R Z5812 u120 120),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3635,Z7048,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u78 Z268 78),Z3883,Z7402,(R u78 Z268 78)⟩,⟨Z1209,(R (R Z5102 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u110 Z2173 110),(R Z5582 u120 120),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u121 Z2945 121),Z6182,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u12 (R u4 Z566 4) 12),(R (R Z4342 u91 91) u112 112),Z7647,(R u12 (R u4 Z566 4) 12)⟩,⟨Z1367,(R (R Z5242 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u110 Z2325 110),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3104,Z6514,Z3104,Z3104⟩⟩,⟨⟨Z757,Z4542,Z757,Z757⟩,⟨(R u1 Z1663 1),(R Z5369 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,(R Z5733 u112 112),Z2609,Z2609⟩,⟨Z3388,Z6824,Z3388,Z3388⟩⟩,⟨⟨(R u117 Z1056 117),(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1917 117),(R Z5473 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2756 53),(R (R Z5839 u112 112) u120 120),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3716,Z7105,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3782,(R Z7157 u64 64),(R u65 Z32 65)⟩,⟨Z1108,(R (R Z5017 u15 15) u120 120),Z1108,Z1108⟩,⟨Z2023,(R (R Z5505 u91 91) u120 120),Z2023,Z2023⟩,⟨(R u53 Z2817 53),Z5954,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z333,(R Z4162 u112 112),(R Z7452 u64 64),Z333⟩,⟨Z1288,(R Z5134 u120 120),Z1288,Z1288⟩,⟨Z2213,(R (R (R Z5604 u32 32) u96 96) u120 120),Z2213,Z2213⟩,⟨(R u121 Z2981 121),Z6302,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4430 u32 32) u96 96),(R Z7726 u64 64),(R u78 Z680 78)⟩,⟨Z1476,(R Z5285 u112 112),Z1476,Z1476⟩,⟨Z2407,Z5674,Z2407,Z2407⟩,⟨Z3206,Z6622,Z3206,Z3206⟩⟩,⟨⟨Z892,(R Z4624 u112 112),Z892,Z892⟩,⟨Z1755,Z5403,Z1755,Z1755⟩,⟨Z2677,(R Z5764 u120 120),Z2677,Z2677⟩,⟨Z3536,Z6898,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3828,Z7233,(R u68 Z167 68)⟩,⟨Z1135,(R (R Z5039 u15 15) u112 112),Z1135,Z1135⟩,⟨(R u57 Z2089 57),Z5524,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2881 u64 64),Z6062,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4228 u112 112),Z7520,(R u65 Z428 65)⟩,⟨Z1317,Z5171,Z1317,Z1317⟩,⟨Z2240,(R (R Z5620 u32 32) u96 96),Z2240,Z2240⟩,⟨(R u121 Z3036 121),Z6358,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4462 u32 32) u96 96),(R Z7816 u64 64),(R u110 (R u78 Z696 78) 110)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5328,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R Z2448 u112 112),(R Z5691 u112 112),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3259,(R Z6710 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z4678 u120 120),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1803,(R (R (R Z5433 u32 32) u91 91) u96 96),Z1803,Z1803⟩,⟨(R u53 Z2724 53),Z5793,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3589,(R Z6991 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3866,Z7333,(R u65 Z218 65)⟩,⟨Z1172,(R (R Z5075 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2151,Z5557,Z2151,Z2151⟩,⟨(R u121 Z2933 121),Z6130,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4298 u120 120),(R Z7604 u64 64),(R (R Z543 u76 76) u91 91)⟩,⟨Z1343,(R Z5212 u91 91),Z1343,Z1343⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R (R Z5636 u32 32) u96 96) u112 112),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3092,Z6456,Z3092,Z3092⟩⟩,⟨⟨Z745,Z4506,Z745,Z745⟩,⟨Z1571,Z5352,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5713 u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3337,Z6779,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4939 u15 15) u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1879 53),(R Z5453 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2743 117),(R Z5818 u112 112),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3645,Z7068,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R (R Z302 u3 3) u8 8) u15 15),(R Z4056 u15 15),Z7414,(R (R (R Z302 u3 3) u8 8) u15 15)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5116 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2177,(R (R Z5588 u32 32) u96 96),Z2177,Z2177⟩,⟨(R u57 Z2949 57),Z6196,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4358 u91 91),(R Z7659 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨(R u12 Z1404 12),(R (R Z5246 u32 32) u96 96),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u110 Z2379 110),(R (R Z5652 u32 32) u96 96),(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6532 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z4556,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u65 Z1698 65),Z5376,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z5737 u112 112),Z2623,Z2623⟩,⟨Z3417,Z6836,Z3417,Z3417⟩⟩,⟨⟨(R u117 Z1064 117),(R (R (R Z4988 u15 15) u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,(R (R Z5477 u91 91) u120 120),Z1931,Z1931⟩,⟨(R u53 Z2760 53),(R Z5844 u112 112),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3733,Z7109,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3741,Z7123,(R u65 Z21 65)⟩,⟨Z1076,(R (R Z4995 u15 15) u112 112),Z1076,Z1076⟩,⟨(R u110 Z1970 110),(R (R Z5484 u91 91) u120 120),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u117 Z2785 117),(R (R Z5849 u112 112) u120 120),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z315,(R Z4078 u15 15),Z7431,Z315⟩,⟨(R u57 Z1242 57),(R (R Z5121 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2186,(R (R Z5593 u32 32) u96 96),Z2186,Z2186⟩,⟨(R u57 Z2954 57),Z6222,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4376,(R Z7681 u64 64),(R u78 Z629 78)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),Z5258,(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R (R Z1445 u76 76) u91 91) u96 96)⟩,⟨(R u110 (R u78 Z2384 78) 110),Z5658,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3158,Z6562,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z845 65),(R Z4574 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,(R Z5383 u112 112),Z1729,Z1729⟩,⟨Z2649,Z5745,Z2649,Z2649⟩,⟨Z3471,Z6845,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3791,(R Z7187 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1117,(R Z5023 u15 15),Z1117,Z1117⟩,⟨(R Z2028 u104 104),(R (R Z5511 u32 32) u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u53 Z2822 53),Z5990,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4188,(R Z7482 u64 64),(R u68 Z372 68)⟩,⟨Z1294,Z5146,Z1294,Z1294⟩,⟨Z2220,(R (R Z5609 u32 32) u96 96),Z2220,Z2220⟩,⟨(R u57 Z3002 57),Z6310,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z4440 u32 32) u96 96),(R Z7753 u64 64),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1496,(R Z5293 u112 112),Z1496,Z1496⟩,⟨Z2418,Z5679,Z2418,Z2418⟩,⟨(R Z3234 u64 64),Z6646,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z903,Z4642,Z903,Z903⟩,⟨Z1764,Z5409,Z1764,Z1764⟩,⟨Z2701,(R Z5775 u120 120),Z2701,Z2701⟩,⟨Z3546,(R Z6931 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z175,Z3837,Z7255,Z175⟩,⟨Z1155,(R Z5048 u15 15),Z1155,Z1155⟩,⟨(R u121 Z2119 121),Z5534,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2919 57),Z6090,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u12 Z456 12),Z4248,(R Z7530 u64 64),(R u12 Z456 12)⟩,⟨Z1328,(R Z5179 u120 120),Z1328,Z1328⟩,⟨Z2248,(R (R (R Z5625 u32 32) u96 96) u112 112),Z2248,Z2248⟩,⟨(R Z3073 u64 64),Z6382,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z734,Z4472,(R Z7847 u64 64),Z734⟩,⟨Z1535,(R (R Z5341 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2461,Z5696,Z2461,Z2461⟩,⟨(R (R Z3311 u112 112) u120 120),Z6739,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z956,(R Z4714 u120 120),Z956,Z956⟩,⟨Z1815,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R (R Z5798 u112 112) u120 120),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3596,(R Z7015 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R (R Z250 u2 2) u8 8) u14 14),Z3876,(R Z7369 u64 64),(R (R (R Z250 u2 2) u8 8) u14 14)⟩,⟨Z1179,Z5083,Z1179,Z1179⟩,⟨(R Z2162 u46 46),Z5564,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2938 121),Z6150,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u12 (R u4 Z554 4) 12),(R (R (R Z4318 u32 32) u91 91) u96 96),Z7633,(R u12 (R u4 Z554 4) 12)⟩,⟨Z1349,(R (R Z5235 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2313,(R (R Z5641 u32 32) u96 96),Z2313,Z2313⟩,⟨Z3097,(R Z6492 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z750,Z4522,Z750,Z750⟩,⟨Z1599,Z5358,Z1599,Z1599⟩,⟨Z2585,(R Z5721 u120 120),Z2585,Z2585⟩,⟨Z3375,(R Z6792 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z1018,(R Z4971 u15 15),Z1018,Z1018⟩,⟨(R u117 Z1903 117),(R Z5458 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),Z5825,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3689,Z7079,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,Z7132,(R u65 Z25 65)⟩,⟨Z1090,(R Z5002 u15 15),Z1090,Z1090⟩,⟨(R u40 Z1984 40),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u117 Z2789 117),(R Z5859 u120 120),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z322,(R Z4104 u15 15),Z7436,Z322⟩,⟨(R u57 Z1254 57),(R (R Z5125 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2196,(R (R Z5597 u32 32) u96 96),Z2196,Z2196⟩,⟨(R u121 Z2974 121),Z6262,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4406 u120 120),Z7692,(R u78 Z635 78)⟩,⟨Z1453,Z5263,Z1453,Z1453⟩,⟨(R u110 (R u78 Z2394 78) 110),Z5662,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6570,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z859,(R Z4596 u112 112),Z859,Z859⟩,⟨Z1740,(R Z5393 u120 120),Z1740,Z1740⟩,⟨Z2661,Z5750,Z2661,Z2661⟩,⟨Z3495,(R Z6883 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3805,Z7200,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1124,(R (R Z5029 u15 15) u112 112),Z1124,Z1124⟩,⟨(R u40 Z2038 40),(R (R Z5515 u32 32) u96 96),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u117 Z2846 117),Z6018,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4206,Z7503,(R u1 Z392 1)⟩,⟨Z1302,Z5156,Z1302,Z1302⟩,⟨Z2224,(R (R (R Z5613 u32 32) u96 96) u120 120),Z2224,Z2224⟩,⟨(R u57 Z3012 57),Z6330,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4448 u32 32) u96 96),Z7779,(R u78 Z689 78)⟩,⟨Z1500,(R Z5303 u120 120),Z1500,Z1500⟩,⟨Z2441,(R Z5683 u120 120),Z2441,Z2441⟩,⟨Z3244,Z6682,Z3244,Z3244⟩⟩,⟨⟨Z913,(R Z4656 u112 112),Z913,Z913⟩,⟨(R (R Z1788 u3 3) u36 36),Z5417,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R Z2714 u120 120),Z5781,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3566,(R Z6970 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3854,(R Z7277 u64 64),(R u65 Z202 65)⟩,⟨Z1161,(R Z5054 u15 15),Z1161,Z1161⟩,⟨(R u121 Z2126 121),(R Z5544 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),Z6102,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z476,(R (R Z4264 u32 32) u96 96),Z7575,Z476⟩,⟨Z1335,(R Z5189 u120 120),Z1335,Z1335⟩,⟨Z2270,(R (R Z5629 u32 32) u96 96),Z2270,Z2270⟩,⟨Z3084,Z6402,Z3084,Z3084⟩⟩,⟨⟨Z738,(R Z4486 u112 112),Z738,Z738⟩,⟨(R u78 Z1545 78),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5701,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z6747 u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z968 u91 91),Z4722,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1853 68),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),Z5806,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3613,Z7038,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u78 Z256 78),Z3880,Z7399,(R u78 Z256 78)⟩,⟨Z1186,(R Z5090 u91 91),Z1186,Z1186⟩,⟨(R u110 Z2167 110),(R Z5571 u112 112),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u121 Z2942 121),(R Z6166 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z4328 u91 91),Z7643,(R u12 (R u4 Z561 4) 12)⟩,⟨Z1363,(R (R Z5239 u32 32) u96 96),Z1363,Z1363⟩,⟨(R Z2320 u46 46),(R (R Z5645 u32 32) u96 96),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3101,Z6501,Z3101,Z3101⟩⟩,⟨⟨Z754,Z4536,Z754,Z754⟩,⟨(R Z1603 u96 96),Z5362,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2602,Z5730,Z2602,Z2602⟩,⟨Z3382,(R Z6805 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u53 Z1036 53),(R (R (R Z4981 u15 15) u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1911 117),(R (R Z5466 u91 91) u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2753,Z5835,Z2753,Z2753⟩,⟨Z3710,(R Z7094 u64 64),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3776,(R Z7144 u64 64),(R u65 Z29 65)⟩,⟨Z1103,(R (R Z5008 u15 15) u120 120),Z1103,Z1103⟩,⟨Z2014,(R Z5500 u91 91),Z2014,Z2014⟩,⟨(R u53 Z2808 53),(R Z5869 u120 120),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z329,(R (R Z4138 u32 32) u96 96),(R Z7443 u64 64),Z329⟩,⟨(R u121 Z1279 121),(R Z5131 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,(R (R (R Z5601 u32 32) u96 96) u112 112),Z2210,Z2210⟩,⟨(R u121 Z2978 121),Z6294,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z640,(R (R Z4424 u32 32) u96 96),(R Z7704 u64 64),Z640⟩,⟨Z1473,(R Z5270 u112 112),Z1473,Z1473⟩,⟨Z2403,Z5669,Z2403,Z2403⟩,⟨(R u110 Z3200 110),Z6602,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R (R Z885 u2 2) u20 20),Z4610,(R (R Z885 u2 2) u20 20),(R (R Z885 u2 2) u20 20)⟩,⟨Z1749,(R (R Z5399 u112 112) u120 120),Z1749,Z1749⟩,⟨Z2667,Z5759,Z2667,Z2667⟩,⟨Z3530,Z6892,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3823,Z7227,(R u68 Z163 68)⟩,⟨Z1128,(R (R Z5036 u15 15) u112 112),Z1128,Z1128⟩,⟨(R u40 (R (R Z2056 u8 8) u36 36) 40),(R (R Z5519 u32 32) u96 96),(R u40 (R (R Z2056 u8 8) u36 36) 40),(R u40 (R (R Z2056 u8 8) u36 36) 40)⟩,⟨(R u40 Z2865 40),Z6030,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u65 Z422 65),Z4220,(R Z7511 u64 64),(R u65 Z422 65)⟩,⟨Z1313,(R Z5165 u112 112),Z1313,Z1313⟩,⟨Z2237,(R (R Z5617 u32 32) u96 96),Z2237,Z2237⟩,⟨(R u121 Z3026 121),(R Z6348 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R (R Z4456 u32 32) u96 96) u120 120),Z7794,(R u110 (R u78 Z693 78) 110)⟩,⟨Z1518,(R Z5321 u91 91),Z1518,Z1518⟩,⟨Z2445,(R Z5688 u112 112),Z2445,Z2445⟩,⟨Z3256,Z6702,Z3256,Z3256⟩⟩,⟨⟨Z917,(R Z4666 u112 112),Z917,Z917⟩,⟨Z1797,(R (R Z5427 u91 91) u120 120),Z1797,Z1797⟩,⟨(R Z2718 u120 120),Z5790,(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3575,(R Z6981 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3861,(R Z7292 u64 64),(R u65 Z212 65)⟩,⟨Z1165,(R Z5066 u112 112),Z1165,Z1165⟩,⟨Z2138,(R Z5552 u112 112),Z2138,Z2138⟩,⟨(R u121 Z2930 121),Z6118,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u12 Z503 12),Z4290,(R Z7587 u64 64),(R u12 Z503 12)⟩,⟨Z1339,(R Z5201 u112 112),Z1339,Z1339⟩,⟨(R (R Z2290 u76 76) u112 112),(R (R (R Z5633 u32 32) u96 96) u112 112),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3088,Z6442,Z3088,Z3088⟩⟩,⟨⟨Z742,(R Z4500 u120 120),Z742,Z742⟩,⟨Z1564,(R (R Z5349 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5708,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3323,Z6770,Z3323,Z3323⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4925 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),(R (R Z5447 u91 91) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),(R Z5813 u120 120),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3637,Z7051,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3884,Z7406,(R u78 Z274 78)⟩,⟨Z1211,Z5104,Z1211,Z1211⟩,⟨(R u110 Z2174 110),(R Z5583 u120 120),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨Z2946,Z6185,Z2946,Z2946⟩⟩,⟨⟨Z599,(R (R Z4344 u91 91) u112 112),Z7649,Z599⟩,⟨Z1394,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1394,Z1394⟩,⟨(R u110 Z2328 110),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6526,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z758,Z4546,Z758,Z758⟩,⟨(R u65 Z1689 65),Z5371,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,(R (R Z5734 u112 112) u120 120),Z2610,Z2610⟩,⟨Z3390,Z6826,Z3390,Z3390⟩⟩,⟨⟨(R u117 Z1058 117),(R (R (R Z4985 u15 15) u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1919,(R (R Z5474 u91 91) u112 112),Z1919,Z1919⟩,⟨(R u53 Z2757 53),(R Z5841 u112 112),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3718,(R Z7106 u64 64),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3784,Z7165,(R u65 Z33 65)⟩,⟨Z1113,(R Z5018 u15 15),Z1113,Z1113⟩,⟨(R Z2024 u104 104),(R Z5506 u91 91),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u53 Z2818 53),Z5958,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4166,Z7453,(R u68 Z361 68)⟩,⟨Z1289,Z5135,Z1289,Z1289⟩,⟨Z2215,(R (R Z5605 u32 32) u96 96),Z2215,Z2215⟩,⟨(R u121 Z2982 121),Z6303,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4432 u32 32) u96 96),(R Z7731 u64 64),(R u78 Z681 78)⟩,⟨Z1479,(R Z5288 u120 120),Z1479,Z1479⟩,⟨Z2409,Z5675,Z2409,Z2409⟩,⟨Z3211,(R Z6625 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z895,Z4626,Z895,Z895⟩,⟨Z1760,(R Z5404 u120 120),Z1760,Z1760⟩,⟨Z2694,(R (R Z5770 u112 112) u120 120),Z2694,Z2694⟩,⟨Z3538,Z6899,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3829,(R Z7237 u64 64),(R u68 Z169 68)⟩,⟨Z1137,(R (R Z5041 u15 15) u112 112),Z1137,Z1137⟩,⟨(R u57 Z2095 57),(R Z5525 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2914 57),Z6066,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4232,Z7522,(R u65 Z430 65)⟩,⟨Z1319,(R Z5173 u112 112),Z1319,Z1319⟩,⟨Z2241,(R (R (R Z5621 u32 32) u96 96) u120 120),Z2241,Z2241⟩,⟨(R u121 Z3037 121),Z6362,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z4464 u32 32) u96 96),(R Z7817 u64 64),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1531,Z5329,Z1531,Z1531⟩,⟨(R Z2449 u112 112),(R Z5692 u112 112),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3260,(R Z6730 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z4682,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1805,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1805,Z1805⟩,⟨(R u53 Z2725 53),Z5794,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3591,(R Z7000 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3868,(R Z7342 u64 64),(R u65 Z219 65)⟩,⟨Z1174,Z5076,Z1174,Z1174⟩,⟨(R Z2157 u46 46),(R Z5559 u112 112),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2934 121),Z6132,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4306,(R Z7617 u64 64),(R (R Z544 u76 76) u91 91)⟩,⟨Z1344,(R (R Z5215 u91 91) u112 112),Z1344,Z1344⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R (R Z5637 u32 32) u96 96) u112 112),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3093,Z6462,Z3093,Z3093⟩⟩,⟨⟨Z746,Z4508,Z746,Z746⟩,⟨(R (R Z1578 u15 15) u32 32),Z5353,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2560,Z5714,Z2560,Z2560⟩,⟨Z3339,Z6781,Z3339,Z3339⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),(R Z5454 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2744 117),(R (R Z5819 u112 112) u120 120),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3651,Z7070,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R (R Z303 u3 3) u8 8) u15 15),(R (R Z4064 u15 15) u91 91),Z7423,(R (R (R Z303 u3 3) u8 8) u15 15)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5117 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2178,(R (R Z5589 u32 32) u96 96),Z2178,Z2178⟩,⟨(R u57 Z2950 57),Z6198,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4362 u91 91),(R Z7666 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨Z1435,Z5247,Z1435,Z1435⟩,⟨(R u110 Z2380 110),Z5653,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6534,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4564 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5378 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R Z5739 u120 120),Z2634,Z2634⟩,⟨Z3441,(R Z6838 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u117 Z1065 117),(R (R (R Z4989 u15 15) u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u40 Z1937 40),(R Z5479 u91 91),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u53 Z2761 53),(R Z5845 u112 112),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3735,Z7110,Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40145 ok40145)
