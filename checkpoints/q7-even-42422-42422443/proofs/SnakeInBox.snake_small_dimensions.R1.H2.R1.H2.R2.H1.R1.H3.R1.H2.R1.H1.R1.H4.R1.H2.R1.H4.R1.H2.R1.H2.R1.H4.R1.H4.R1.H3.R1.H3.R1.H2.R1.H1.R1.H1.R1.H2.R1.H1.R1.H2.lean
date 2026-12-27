import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s32268 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3195205) (lf 999913479773864006) (lf 548869)) (node (lf 127005338427555) (lf 9372062976718496792620) (lf 127005338427555) (lf 127005338427555)) (node (lf 13356277955) (lf 124804905271322) (lf 13356277955) (lf 13356277955)) (node (lf 2056429) (lf 13959397396) (lf 2056429) (lf 2056429))) (node (node (lf 1646745) (lf 3375481) (lf 1646745) (lf 1646745)) (node (lf 6936768500368374268044) (lf 1026919678603984948) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 124807858061382) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056437) (lf 1153043560464629782) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 12214919222) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 126458467762266) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 720654007852498958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007675) (lf 1153040262600785952) (lf 1007675) (lf 1007675))) (node (node (lf 52229017165847) (lf 1144013269854748702) (lf 52229017165847) (lf 52229017165847)) (node (lf 1116994424628641944) (lf 9372063007504822370404) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 107598678076773038304280644) (lf 1153025967741452302) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244303) (lf 936856486444302384) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597575) (lf 3178841) (lf 1153049062854688862) (lf 1597575)) (node (lf 3825606697) (lf 126455514972206) (lf 3825606697) (lf 3825606697)) (node (lf 1630279) (lf 846766896543399972) (lf 1630279) (lf 1630279)) (node (lf 7584194637) (lf 8191048005539336503318) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476885643) (lf 3408255) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510351) (lf 136351656640566) (lf 97318524510351) (lf 97318524510351)) (node (lf 123159329734856) (lf 17180680284) (lf 123159329734856) (lf 123159329734856)) (node (lf 16712114405) (lf 1153022670011826202) (lf 16712114405) (lf 16712114405))) (node (node (lf 10256632915856673923078) (lf 1105998) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1098981675520925874) (lf 15435956326) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332690034767) (lf 8191029986742780477454) (lf 53332690034767) (lf 53332690034767)) (node (lf 1153060609606975676) (lf 8560118002699601379364) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 53328528793625) (lf 17046683678) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015911211163) (lf 124803965747212) (lf 105015911211163) (lf 105015911211163)) (node (lf 108203214782563847118798886) (lf 828744798566531092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490079) (lf 1153049059767681072) (lf 3490079) (lf 3490079)))) (node (node (node (lf 122887) (lf 3408225) (lf 122887) (lf 122887)) (node (lf 3959791659) (lf 1144009971320356910) (lf 3959791659) (lf 3959791659)) (node (lf 14027399367) (lf 1022418282294476848) (lf 14027399367) (lf 14027399367)) (node (lf 7584211047) (lf 8560036930209727168534) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 125353386082334) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 126456320278586) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967054487) (lf 140746883760140) (lf 14967054487) (lf 14967054487)) (node (lf 2040055) (lf 6494001599448057430048) (lf 2040055) (lf 2040055))) (node (node (lf 14563877015) (lf 16644104312) (lf 14563877015) (lf 14563877015)) (node (lf 105015777091751) (lf 9298167931624653324364) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690051161) (lf 7010483402019495477262) (lf 53332690051161) (lf 53332690051161)) (node (lf 9445881521099734106302) (lf 6789194543922755797030) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12013838499) (lf 1135030259721961502) (lf 12013838499) (lf 12013838499)) (node (lf 12685107381) (lf 140754333843470) (lf 12685107381) (lf 12685107381)) (node (lf 62129454243881) (lf 999887084514967572) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326247) (lf 1153040264211398712) (lf 3326247) (lf 3326247)))) (node (node (node (lf 335897) (lf 3309929) (lf 335897) (lf 335897)) (node (lf 33538124898341) (lf 138550545711156) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980235) (lf 882808887701962812) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992432) (lf 936853186164539414) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731789) (lf 95666571952174) (lf 2214731789) (lf 2214731789)) (node (lf 97318457376912) (lf 125358016593996) (lf 97318457376912) (lf 97318457376912)) (node (lf 12691900407449987383320) (lf 8191183108030599725068) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136905775456473) (lf 8560118000500578123808) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805797005) (lf 136347495546887) (lf 10805797005) (lf 10805797005)) (node (lf 9076653869361651826838) (lf 1135043453861691470) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 141302345441441) (lf 7010555459613533536270) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260675) (lf 1044949473900167206) (lf 3260675) (lf 3260675))) (node (node (lf 125906229469349) (lf 11543363628) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216705567) (lf 138004279394324) (lf 69823216705567) (lf 69823216705567)) (node (lf 1049465172316979368) (lf 999900278654697492) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211577) (lf 1153040264479834172) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 118761215197272) (lf 155659)) (node (lf 8486285992611741450374) (lf 810743597954924590) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 1022418281220735008) (lf 1613893) (lf 1613893)) (node (lf 2056431) (lf 140751984590868) (lf 2056431) (lf 2056431))) (node (node (lf 1006739467) (lf 3473785) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 1035926877858742324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697860) (lf 15235416156) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023603) (lf 7010483408616565243930) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 1116992771199516679) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 139652607492186) (lf 33538661720085) (lf 33538661720085)) (node (lf 137453853434058) (lf 999877188910219278) (lf 137453853434058) (lf 137453853434058)) (node (lf 2056379) (lf 1153043561135718432) (lf 2056379) (lf 2056379))) (node (node (lf 17044242358287) (lf 1116992771199516702) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124558541550665770) (lf 1022395190134030348) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134705812644005) (lf 1153030365788028942) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227925) (lf 114361021202480) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3293529) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 139649654702126) (lf 11879653543) (lf 11879653543)) (node (lf 12027736546106405347334) (lf 1044959919126413348) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315693613) (lf 6493974572352735019030) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015240155279) (lf 9298077847537477845046) (lf 105015240155279) (lf 105015240155279)) (node (lf 123159329702032) (lf 140752723886174) (lf 123159329702032) (lf 123159329702032)) (node (lf 2072821) (lf 8560145018799807512602) (lf 2072821) (lf 2072821))) (node (node (lf 1677910037) (lf 15033171975) (lf 1677910037) (lf 1677910037)) (node (lf 1499191) (lf 16643981424) (lf 1499191) (lf 1499191)) (node (lf 53332689936415) (lf 6493947546356924235790) (lf 53332689936415) (lf 53332689936415)) (node (lf 14093884496544902529118) (lf 846766896073637924) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1297089471455674392) (lf 1117004865827602462) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 9224218816401005428890) (lf 140754333827084) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 135805189808295) (lf 999881586956746772) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277089) (lf 8560136028093227171896) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1171591) (lf 3514795) (lf 1171591) (lf 1171591)) (node (lf 11745468587) (lf 102266661453876) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 1044959919931719728) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 792716003963699222) (lf 8523735143) (lf 8523735143))) (node (node (lf 81604190059559036492267526) (lf 136348502523934) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62125695688745) (lf 139650460008506) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966907031) (lf 936836692818788364) (lf 14966907031) (lf 14966907031)) (node (lf 17114783927) (lf 6789194540624220913696) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 16912539772) (lf 1269787) (lf 1269787)) (node (lf 135802102669479) (lf 9298194953222417596492) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401457348696) (lf 8560009904213916385294) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304359002337) (lf 7010591501604692099110) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8338730055520019054755) (lf 1117019159478976542) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16980091067) (lf 124805575901204) (lf 16980091067) (lf 16980091067)) (node (lf 62129454227497) (lf 90166127788052) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457325) (lf 1153043562746331192) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187975) (lf 3457387) (lf 1187975) (lf 1187975)) (node (lf 33538124849165) (lf 8412634130898297126964) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 972880880249536572) (lf 1679437) (lf 1679437)) (node (lf 974965) (lf 1153025968278323222) (lf 974965) (lf 974965))) (node (node (lf 10805715087) (lf 12080685108) (lf 10805715087) (lf 10805715087)) (node (lf 3959857203) (lf 138552156323916) (lf 3959857203) (lf 3959857203)) (node (lf 1777817) (lf 1153024868095590412) (lf 1777817) (lf 1777817)) (node (lf 141303956185273) (lf 8191201133424225517600) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103364831690892) (lf 1026943869269082208) (lf 103364831690892) (lf 103364831690892)) (node (lf 66524279136281) (lf 9298167939321234718810) (lf 66524279136281) (lf 66524279136281)) (node (lf 1153045214564909216) (lf 7010591488410552565774) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178761) (lf 8560289140584953397286) (lf 3178761) (lf 3178761))) (node (node (lf 8412526037914533249156) (lf 11543642156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216607263) (lf 846759199962005526) (lf 69823216607263) (lf 69823216607263)) (node (lf 909421) (lf 1044938474622779412) (lf 909421) (lf 909421)) (node (lf 3359035) (lf 1153049060572987452) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 127557308317788) (lf 548899)) (node (lf 1384489) (lf 7527091332868290822190) (lf 1384489) (lf 1384489)) (node (lf 13490495683) (lf 138002669240352) (lf 13490495683) (lf 13490495683)) (node (lf 1859755) (lf 1044957166320730132) (lf 1859755) (lf 1859755))) (node (node (lf 1812062219) (lf 3391869) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994347) (lf 102266795671606) (lf 34637904994347) (lf 34637904994347)) (node (lf 1062963875027648652) (lf 127558584238184) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007157) (lf 6936714446720102334490) (lf 2007157) (lf 2007157))) (node (node (lf 10182836929063844724740) (lf 12483354682) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025196665124454420) (lf 136354475212896) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332555817037) (lf 5903633721598635327502) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020088513050675347548) (lf 936845490522554404) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 52228882915343) (lf 639006) (lf 52228882915343) (lf 52228882915343)) (node (lf 94905178124557991190806554) (lf 1022405085738827788) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9003074085041039229124) (lf 140751448162318) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162391) (lf 972874282710007856) (lf 3162391) (lf 3162391)))) (node (node (node (lf 106501) (lf 3440987) (lf 106501) (lf 106501)) (node (lf 12416524453) (lf 1026916379263615022) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 1022418281623388198) (lf 1646665) (lf 1646665)) (node (lf 16980484325) (lf 936836693489877014) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940491) (lf 245765) (lf 9731940491) (lf 9731940491)) (node (lf 105015105904783) (lf 9298140897932261146678) (lf 105015105904783) (lf 105015105904783)) (node (lf 16443449541) (lf 936826797213990924) (lf 16443449541) (lf 16443449541)) (node (lf 2007221) (lf 999883785980575770) (lf 2007221) (lf 2007221))) (node (node (lf 2214797333) (lf 15301927012) (lf 2214797333) (lf 2214797333)) (node (lf 31339772698647) (lf 139654620758136) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825364451359) (lf 693632414114856974) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457101795695841518534718) (lf 936856485638996004) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15100813465) (lf 136347495546910) (lf 15100813465) (lf 15100813465)) (node (lf 68723570860085) (lf 846754801915494414) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076843046387410583718) (lf 792718200033984532) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260709) (lf 8560145035292481929272) (lf 3260709) (lf 3260709)))) (node (node (node (lf 139271) (lf 3457381) (lf 139271) (lf 139271)) (node (lf 11745452195) (lf 112162266251316) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 1022420481854636088) (lf 15638143177) (lf 15638143177)) (node (lf 7449731119) (lf 7010591492808599076886) (lf 7449731119) (lf 7449731119))) (node (node (lf 783705509597364358) (lf 11543814188) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11215841098488869093392) (lf 9298167921729048674362) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122060287819926) (lf 8191093036038052151308) (lf 122060287819926) (lf 122060287819926)) (node (lf 2039929) (lf 792721501521838112) (lf 2039929) (lf 2039929))) (node (node (lf 10404368998033136959498) (lf 112159246368844) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 100617327796375) (lf 1135026961187029070) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025179345) (lf 8191093037137563779086) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304291885304) (lf 8560136018197622521894) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 88255274378863047984037892) (lf 95669054717996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091053) (lf 103360737280020) (lf 16980091053) (lf 16980091053)) (node (lf 108807456308923179341512744) (lf 1044926379994693652) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260721) (lf 8191210156016643063868) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1187973) (lf 3408241) (lf 1187973) (lf 1187973)) (node (lf 95119232770189) (lf 1035926877187457076) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285601153092) (lf 140750105632828) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 974947) (lf 1153030366324899862) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 98965106835508) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 15301640270) (lf 12148170915) (lf 12148170915)) (node (lf 16711950553) (lf 114358605283340) (lf 16711950553) (lf 16711950553)) (node (lf 9445854497302812360888) (lf 8191210140623480274976) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12617728140) (lf 1144050653250650119) (lf 12617728140) (lf 12617728140)) (node (lf 11511308765289750265880) (lf 9372081016405773746266) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 811075) (lf 1153022669206519822) (lf 811075) (lf 811075)) (node (lf 3293449) (lf 8560118009296671146032) (lf 3293449) (lf 3293449))) (node (node (lf 56628540203047) (lf 8043699245025388494892) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551833775) (lf 124804636835862) (lf 140200551833775) (lf 140200551833775)) (node (lf 909411) (lf 1044939574134423572) (lf 909411) (lf 909411)) (node (lf 3506491) (lf 140751448555582) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 140753059315816) (lf 1335429)) (node (lf 7046766631) (lf 11677581358) (lf 7046766631) (lf 7046766631)) (node (lf 13758963909) (lf 140754333990944) (lf 13758963909) (lf 13758963909)) (node (lf 9224444023323630321834) (lf 6493947550754970746902) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994319) (lf 119858981978166) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920488879339945998) (lf 17181573243) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389566565) (lf 7010591495007622332442) (lf 8389566565) (lf 8389566565))) (node (node (lf 30238650327059) (lf 1116994970222804999) (lf 30238650327059) (lf 30238650327059)) (node (lf 103916265447589) (lf 15301738596) (lf 103916265447589) (lf 103916265447589)) (node (lf 1567305453124927564) (lf 7010438366023221690382) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 114852565098911132447113276) (lf 6936804524210208047140) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 52231030431767) (lf 15435874334) (lf 52231030431767) (lf 52231030431767)) (node (lf 103916399648923) (lf 1022418279878557708) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003074083391570215076) (lf 8560289127390813863950) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293463) (lf 1044931877553274928) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1155205) (lf 3244381) (lf 1155205) (lf 1155205)) (node (lf 15637881001) (lf 8265123225404600696878) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 124808529756198) (lf 5973286981) (lf 5973286981)) (node (lf 16980484269) (lf 1153009475603660822) (lf 16980484269) (lf 16980484269))) (node (node (lf 11611021453) (lf 112159246352414) (lf 11611021453) (lf 11611021453)) (node (lf 7010555477762724118670) (lf 12482887738) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16376332484) (lf 114358604693516) (lf 16376332484) (lf 16376332484)) (node (lf 8523800679) (lf 7010501426313609642016) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972959257) (lf 1089648) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730988573316399126) (lf 1135019264605536332) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17114603743) (lf 6051252710184853962766) (lf 17114603743) (lf 17114603743)) (node (lf 141304358887647) (lf 1044949473765949476) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2617548835) (lf 119854284357662) (lf 2617548835) (lf 2617548835)) (node (lf 1423205656064114740) (lf 124804099964942) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 66527500755045) (lf 855771894291628052) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211559) (lf 114361558073400) (lf 3211559) (lf 3211559)))) (node (node (node (lf 204805) (lf 3457383) (lf 204805) (lf 204805)) (node (lf 12550758539) (lf 125356405981236) (lf 12550758539) (lf 12550758539)) (node (lf 6107553867) (lf 1044959920468590648) (lf 6107553867) (lf 6107553867)) (node (lf 62129856913457) (lf 1153022669743390742) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187857) (lf 94567060324396) (lf 1187857) (lf 1187857)) (node (lf 97318524526737) (lf 9372062984415078187066) (lf 97318524526737) (lf 97318524526737)) (node (lf 1777753) (lf 936845488911941644) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164280) (lf 7010591498306157215776) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627467) (lf 119855827861582) (lf 12550627467) (lf 12550627467)) (node (lf 7010591510958326464662) (lf 1144037459110920270) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025113761) (lf 936839991487938574) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304157634784) (lf 8191210143922015158310) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 125905692565667) (lf 100067101294636) (lf 125905692565667) (lf 125905692565667)) (node (lf 34638576148511) (lf 15235416084) (lf 34638576148511) (lf 34638576148511)) (node (lf 136904835899593) (lf 1044931877552914452) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424567) (lf 114361826508860) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253521) (lf 3539313) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 1144013269854961716) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124504285601103884) (lf 140750239850558) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 811059) (lf 140751448227862) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 1116991671687872519) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 16912449614) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 1153043559793541132) (lf 1794139) (lf 1794139)) (node (lf 9445854496202495295672) (lf 114359947460640) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 34636831121435) (lf 1116988373152940062) (lf 34636831121435) (lf 34636831121435)) (node (lf 833265998702641304) (lf 1035951067114553440) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1859779) (lf 1153024868229808142) (lf 1859779) (lf 1859779)) (node (lf 3244301) (lf 936853187909369904) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120685952352403462) (lf 1008900880974069804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139650796044462) (lf 140754333909014) (lf 139650796044462) (lf 139650796044462)) (node (lf 614443) (lf 114362497417236) (lf 614443) (lf 614443)) (node (lf 3309885) (lf 1153043563148984382) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 1044949476047650886) (lf 90119)) (node (lf 127005875298467) (lf 6715425586424339398702) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624713411) (lf 1044959918455324698) (lf 13624713411) (lf 13624713411)) (node (lf 1941707) (lf 122059750096916) (lf 1941707) (lf 1941707))) (node (node (lf 1646761) (lf 3408249) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486564) (lf 9150611980239078457396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 1022439174492110918) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 1153049058022850582) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 918834388602028086) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286629) (lf 14630649946) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825608357357895706) (lf 792711602964168718) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072827) (lf 999887084515459104) (lf 2072827) (lf 2072827))) (node (node (lf 34636831121423) (lf 837769590141796382) (lf 34636831121423) (lf 34636831121423)) (node (lf 1116994424494424216) (lf 9298276032309361573990) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 107598678076773038304280612) (lf 936856484162600974) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522835) (lf 1153029268558086192) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1204363) (lf 3211609) (lf 1204363) (lf 1204363)) (node (lf 7046832169) (lf 11677859886) (lf 7046832169) (lf 7046832169)) (node (lf 12027628456416746422278) (lf 1022420480512458788) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7584194605) (lf 8559982887014198624278) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624369291) (lf 3441023) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155303) (lf 138550679928886) (lf 105015240155303) (lf 105015240155303)) (node (lf 1008921229187940496) (lf 17181728860) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2040053) (lf 1153024869035114522) (lf 2040053) (lf 2040053))) (node (node (lf 12282159251) (lf 14630838362) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296319140) (lf 136354877866086) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825498701915) (lf 8559964868217642598414) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153060609606910140) (lf 1153022670682914852) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 53328528793617) (lf 981896874993221662) (lf 53328528793617) (lf 53328528793617)) (node (lf 9224227824150620029098) (lf 1022439170599796748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 131407277777095) (lf 855766396733407252) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178785) (lf 936852088934596664) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 3440993) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 100067638165556) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 846773493613166640) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 1153012774138593302) (lf 8523751535) (lf 8523751535))) (node (node (lf 43432789811215) (lf 126452897726494) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959233624260750) (lf 12483166266) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577667271) (lf 936831195260567564) (lf 16577667271) (lf 16577667271)) (node (lf 16712130743) (lf 6789149504627947126816) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416458905) (lf 16912449541) (lf 12416458905) (lf 12416458905)) (node (lf 105015777091735) (lf 8486529206778466173004) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690051105) (lf 936836692953006094) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445881521099733975230) (lf 8191147093527231856678) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11476983971) (lf 1144037459110920222) (lf 11476983971) (lf 11476983971)) (node (lf 139100906021045) (lf 124804636262420) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500754985) (lf 1044923081459761172) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375405) (lf 1044936275599786040) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598041) (lf 3342697) (lf 598041) (lf 598041)) (node (lf 33538393350181) (lf 139650057355316) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504387) (lf 891816086956720188) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792662171696) (lf 855766398747000854) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3288473613) (lf 1035923580867362862) (lf 3288473613) (lf 3288473613)) (node (lf 97318323159184) (lf 126457528238156) (lf 97318323159184) (lf 97318323159184)) (node (lf 1843417) (lf 8560117989505461846028) (lf 1843417) (lf 1843417)) (node (lf 136905775325369) (lf 1153022670414479392) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12684894363) (lf 138547525812302) (lf 12684894363) (lf 12684894363)) (node (lf 9076653868811560468630) (lf 1144050653250650190) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345375905) (lf 936845489046159374) (lf 141302345375905) (lf 141302345375905)) (node (lf 3416479) (lf 140751448358950) (lf 3416479) (lf 3416479))) (node (node (lf 125906229502117) (lf 119858310889516) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638307647519) (lf 17181728788) (lf 34638307647519) (lf 34638307647519)) (node (lf 9150634525732254580904) (lf 1044936275599491092) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227961) (lf 999902477678247996) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 999917878491463768) (lf 286731)) (node (lf 8486322021408760414342) (lf 9150395804158429397038) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953832472922519257092) (lf 846764697520144416) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958091) (lf 122052099670036) (lf 1958091) (lf 1958091))) (node (node (lf 1812045835) (lf 3187075) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 9150620987438333214772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936861435992506508) (lf 122059750137950) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056371) (lf 720660608948895770) (lf 2056371) (lf 2056371))) (node (node (lf 12013756563) (lf 12482723845) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 125359358771296) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 137453853434010) (lf 1044913185855012878) (lf 137453853434010) (lf 137453853434010)) (node (lf 2072701) (lf 1153049058693939232) (lf 2072701) (lf 2072701))) (node (node (lf 34636696870935) (lf 12482723870) (lf 34636696870935) (lf 34636696870935)) (node (lf 94905178124558541550665754) (lf 124803965157388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 128108474179749) (lf 114358739501070) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277077) (lf 999913478297468976) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3342681) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 8043699246124900122670) (lf 12416524455) (lf 12416524455)) (node (lf 15503794375) (lf 140752723410980) (lf 15503794375) (lf 15503794375)) (node (lf 8389501005) (lf 6789122477532624715798) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887797105876965343236) (lf 98965106622494) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131404458762415) (lf 100063074959414) (lf 131404458762415) (lf 131404458762415)) (node (lf 1008921229187940496) (lf 140754334498910) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16980549813) (lf 999913476821073946) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214797335) (lf 15033491552) (lf 2214797335) (lf 2214797335)) (node (lf 31339772796951) (lf 16912449648) (lf 31339772796951) (lf 31339772796951)) (node (lf 69825498701855) (lf 6789095451536813932558) (lf 69825498701855) (lf 69825498701855)) (node (lf 14093884496544902529086) (lf 1153024869706203172) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1297089471455674384) (lf 1135019264605519902) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 9224227823600260169882) (lf 124804099375118) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266394310) (lf 1044917583901540372) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178789) (lf 1153024871048380472) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1237127) (lf 3375461) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 837768491972378676) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 140752723509296) (lf 15638012101) (lf 15638012101)) (node (lf 7449927727) (lf 8191147084731138834454) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370651179753903570950) (lf 138547525812254) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 62125695688721) (lf 9150503897146556252218) (lf 62125695688721) (lf 62125695688721)) (node (lf 16577716375) (lf 1153009474932572172) (lf 16577716375) (lf 16577716375)) (node (lf 2023655) (lf 7010555469509138186272) (lf 2023655) (lf 2023655))) (node (node (lf 50031738740763) (lf 17046741118) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802102669463) (lf 9298276018015710412876) (lf 135802102669463) (lf 135802102669463)) (node (lf 12986944728738600517664) (lf 1153009475066789902) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 141304358969569) (lf 936849888703348774) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1351717) (lf 139646433361950) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 124805710135316) (lf 12685058221) (lf 12685058221)) (node (lf 66527500738601) (lf 1044925280483049492) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522861) (lf 1153049060304551992) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253511) (lf 3506539) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 9298077846437966217268) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 42336231399437) (lf 103360737542204) (lf 42336231399437) (lf 42336231399437)) (node (lf 958563) (lf 936856484699471894) (lf 958563) (lf 958563))) (node (node (lf 11879456911) (lf 12080021511) (lf 11879456911) (lf 11879456911)) (node (lf 3959873587) (lf 139651667968076) (lf 3959873587) (lf 3959873587)) (node (lf 16711950553) (lf 8560145011103226118156) (lf 16711950553) (lf 16711950553)) (node (lf 141303956054201) (lf 1153024869437767712) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10738679948) (lf 1026943869403299936) (lf 10738679948) (lf 10738679948)) (node (lf 66524279119913) (lf 9371954915616207143002) (lf 66524279119913) (lf 66524279119913)) (node (lf 1153045214162190496) (lf 936849887092736014) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3211529) (lf 1153043561538371622) (lf 3211529) (lf 3211529))) (node (node (lf 8412526040113556504708) (lf 136350985551916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911309487) (lf 1022425977131155478) (lf 105015911309487) (lf 105015911309487)) (node (lf 893027) (lf 140750105313300) (lf 893027) (lf 893027)) (node (lf 3391803) (lf 114361960726590) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 17181573212) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 102266258800686) (lf 2751782949) (lf 2751782949)) (node (lf 13758931139) (lf 1022439171941974048) (lf 13758931139) (lf 13758931139)) (node (lf 2056395) (lf 140752387293204) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349391) (lf 9150422830154240180278) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104501263) (lf 138004280246376) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389599349) (lf 8560036932408750424090) (lf 8389599349) (lf 8389599349))) (node (node (lf 1243022085866012676) (lf 918836587625283642) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 103916265447603) (lf 138553498501216) (lf 103916265447603) (lf 103916265447603)) (node (lf 68725987057755) (lf 6051207674188580175886) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020088513050675347516) (lf 792723700545093668) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 52231030431771) (lf 14630469662) (lf 52231030431771) (lf 52231030431771)) (node (lf 105016045559987) (lf 1022407284762116108) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003074085041039229092) (lf 1153040261392826382) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211543) (lf 8191327243009885143088) (lf 3211543) (lf 3211543)))) (node (node (node (lf 172037) (lf 3473755) (lf 172037) (lf 172037)) (node (lf 15637749925) (lf 1035923578652573742) (lf 15637749925) (lf 15637749925)) (node (lf 4899528773) (lf 846767996055027750) (lf 4899528773) (lf 4899528773)) (node (lf 15906676941) (lf 720658409925640214) (lf 15906676941) (lf 15906676941))) (node (node (lf 11610988683) (lf 1089566) (lf 11610988683) (lf 11610988683)) (node (lf 105015105872015) (lf 9298167919530025418806) (lf 105015105872015) (lf 105015105872015)) (node (lf 16376332484) (lf 1152999579327774732) (lf 16376332484) (lf 16376332484)) (node (lf 8523817079) (lf 1153049058291286042) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410069) (lf 15435874309) (lf 3825410069) (lf 3825410069)) (node (lf 34638307581975) (lf 139654889193596) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364353055) (lf 8191048001141289992206) (lf 69825364353055) (lf 69825364353055)) (node (lf 141304358953199) (lf 1153030367264423972) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15100813457) (lf 138546787237918) (lf 15100813457) (lf 15100813457)) (node (lf 68723570860077) (lf 1022425976594284558) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870067985174806694) (lf 114359544266772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 1153025970560024632) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204807) (lf 3506533) (lf 204807) (lf 204807)) (node (lf 12550791339) (lf 12080234548) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 114361558130744) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 936849887629606934) (lf 17114718439) (lf 17114718439))) (node (node (lf 79174434898054) (lf 11543085063) (lf 79174434898054) (lf 79174434898054)) (node (lf 11216124826914795094032) (lf 9150611983537613340730) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135254830153878) (lf 1153011673955860492) (lf 135254830153878) (lf 135254830153878)) (node (lf 66528306077753) (lf 8191147090228696973344) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10404369013426299748362) (lf 1026932874152804428) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 105015642742935) (lf 1144034160575987790) (lf 105015642742935) (lf 105015642742935)) (node (lf 141302345490649) (lf 1153011674090078222) (lf 141302345490649) (lf 141302345490649)) (node (lf 1157564759124410592) (lf 1153024869840420902) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 88255274414891845003001860) (lf 98967589650476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1135011022429913260) (lf 124807186710548) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108807751456828358694338600) (lf 828759092217905172) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309873) (lf 1153025970828460092) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253509) (lf 3441009) (lf 1253509) (lf 1253509)) (node (lf 103915728511141) (lf 98963563331636) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249052438445024641036) (lf 140754334220348) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 974931) (lf 114359276371990) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 981883683873701940) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 15435874382) (lf 12148170899) (lf 12148170899)) (node (lf 15101272217) (lf 999913475881549836) (lf 15101272217) (lf 15101272217)) (node (lf 9445854497302812229816) (lf 1153025968949411872) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12617777292) (lf 11543085086) (lf 12617777292) (lf 12617777292)) (node (lf 11511308765289616048152) (lf 8486529217773582450784) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 811043) (lf 7010609502809062080526) (lf 811043) (lf 811043)) (node (lf 3326217) (lf 1153022671488221232) (lf 3326217) (lf 3326217))) (node (node (lf 88858040197222780681601030) (lf 8265060173910305767468) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015844192430) (lf 1022439171270885398) (lf 105015844192430) (lf 105015844192430)) (node (lf 909387) (lf 140750239547412) (lf 909387) (lf 909387)) (node (lf 3522875) (lf 1153040264614051902) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 1153049062452035672) (lf 1138823)) (node (lf 3288670245) (lf 119858445107246) (lf 3288670245) (lf 3288670245)) (node (lf 15369576645) (lf 1022408385884373028) (lf 15369576645) (lf 15369576645)) (node (lf 1941613) (lf 7010456384819777716246) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 3539325) (lf 10403045515) (lf 10403045515)) (node (lf 34637770743823) (lf 123157516910646) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644899552838074382) (lf 17181925584) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566517) (lf 936849887898042394) (lf 8389566517) (lf 8389566517))) (node (node (lf 84022336846697872777953286) (lf 13691297868) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702591025317) (lf 136354743648356) (lf 134702591025317) (lf 134702591025317)) (node (lf 1567320846489067610) (lf 7305586271203111387150) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141304224653501) (lf 936849888569131044) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 52231030431759) (lf 917534) (lf 52231030431759) (lf 52231030431759)) (node (lf 103916399583387) (lf 846753702403866636) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892455) (lf 1153043559927758862) (lf 1892455) (lf 1892455)) (node (lf 3162395) (lf 140749300269104) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1351813) (lf 3342685) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 9298140893534214635566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028805) (lf 1022435873809694758) (lf 7047028805) (lf 7047028805)) (node (lf 15906480301) (lf 6936714444521079078934) (lf 15906480301) (lf 15906480301))) (node (node (lf 13758505101) (lf 9060335646) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715651750) (lf 119859250413626) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1999044) (lf 972854491231715340) (lf 1999044) (lf 1999044)) (node (lf 8523800631) (lf 936838893184253984) (lf 8523800631) (lf 8523800631))) (node (node (lf 5973155865) (lf 1106032) (lf 5973155865) (lf 5973155865)) (node (lf 105015777091763) (lf 9150566957436944203852) (lf 105015777091763) (lf 105015777091763)) (node (lf 17114587355) (lf 6493974567954688507918) (lf 17114587355) (lf 17114587355)) (node (lf 141304358887615) (lf 140751448342564) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2886000675) (lf 1135026961187029022) (lf 2886000675) (lf 2886000675)) (node (lf 1423205656064114732) (lf 1022439170734014478) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 57731273498665) (lf 114359946969108) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227943) (lf 999913478834339896) (lf 3227943) (lf 3227943)))) (node (node (node (lf 204817) (lf 3178857) (lf 204817) (lf 204817)) (node (lf 6862972516324592599178) (lf 126455917625396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107521091) (lf 1130531062167699512) (lf 6107521091) (lf 6107521091)) (node (lf 62129722695729) (lf 936852086652895254) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1140973581) (lf 11677319173) (lf 1140973581) (lf 1140973581)) (node (lf 797232803100295312) (lf 13690847308) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1549291054346862616) (lf 8560081960708442816524) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 13872496543863466033208) (lf 936849888300695584) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14698111115) (lf 123154362794062) (lf 14698111115) (lf 14698111115)) (node (lf 9076653869361651925158) (lf 1117018059967332430) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345490593) (lf 8191102044336818536462) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162371) (lf 8560145025396877279270) (lf 3162371) (lf 3162371))) (node (node (lf 125906229436579) (lf 102266124582956) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216705591) (lf 16846028820) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904835899561) (lf 140749299908628) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473719) (lf 999913479102775356) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384593) (lf 3391859) (lf 1384593) (lf 1384593)) (node (lf 130304007577741) (lf 9371927873127721943092) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 140752723623998) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 999881586957320214) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252850316) (lf 1135006071204577332) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 17046683726) (lf 12550824099) (lf 12550824099)) (node (lf 52233044189211) (lf 1153049057351761932) (lf 52233044189211) (lf 52233044189211)) (node (lf 1024123) (lf 999913477223727136) (lf 1024123) (lf 1024123))) (node (node (lf 52229017165851) (lf 837768490630152222) (lf 52229017165851) (lf 52229017165851)) (node (lf 1116994424628740264) (lf 9150621013826612281444) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1859747) (lf 936853185627668494) (lf 1859747) (lf 1859747)) (node (lf 3260685) (lf 8191210149419573297200) (lf 3260685) (lf 3260685))) (node (node (lf 127005338443943) (lf 8265123224305089069100) (lf 127005338443943) (lf 127005338443943)) (node (lf 139650796011694) (lf 846761398985261082) (lf 139650796011694) (lf 139650796011694)) (node (lf 109412288176133264657432618) (lf 1044943972181000212) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3350935) (lf 1153049060707205182) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 140751448621126) (lf 155655)) (node (lf 127005875364007) (lf 98967723868206) (lf 127005875364007) (lf 127005875364007)) (node (lf 13624729795) (lf 1022408385615937568) (lf 13624729795) (lf 13624729795)) (node (lf 1941675) (lf 127557308317716) (lf 1941675) (lf 1941675))) (node (node (lf 7379454317793767374980) (lf 3424633) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 9298185932829023305780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 124809066971224) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007219) (lf 6493974574551758274586) (lf 2007219) (lf 2007219))) (node (node (lf 82814444134824463330082835) (lf 100064618463286) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33538930286613) (lf 136354072559706) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584816600607743361050) (lf 855761998686879758) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089211) (lf 140748226527264) (lf 2089211) (lf 2089211))) (node (node (lf 52229017165839) (lf 12214255646) (lf 52229017165839) (lf 52229017165839)) (node (lf 1531963) (lf 9372081032898448162936) (lf 1531963) (lf 1531963)) (node (lf 107598678076771388835266596) (lf 1153029266276384782) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178773) (lf 936857585955946544) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3227993) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 136351119769646) (lf 7046897705) (lf 7046897705)) (node (lf 98531217785703672605851654) (lf 114360215953444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501029) (lf 1153006177068728342) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 139650191573046) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912656949392) (lf 17181925468) (lf 114912656949392) (lf 114912656949392)) (node (lf 16712114357) (lf 936853186432974874) (lf 16712114357) (lf 16712114357))) (node (node (lf 819738705199775878) (lf 15033171973) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1098981675319574692) (lf 138553901154406) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332690034719) (lf 1153003977508569102) (lf 53332690034719) (lf 53332690034719)) (node (lf 1139548161054703804) (lf 7010609514903689986084) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1297054836638023696) (lf 1008918473160097822) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 9224227824150620029082) (lf 1044959917515800588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407277777063) (lf 114359275798548) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211553) (lf 846777891189915704) (lf 3211553) (lf 3211553)))) (node (node (node (lf 319495) (lf 3473761) (lf 319495) (lf 319495)) (node (lf 3959775267) (lf 819754093462863924) (lf 3959775267) (lf 3959775267)) (node (lf 15638012103) (lf 124808529838128) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 7010555464011580047382) (lf 7584211023) (lf 7584211023))) (node (node (lf 43432789794827) (lf 8926396446) (lf 43432789794827) (lf 43432789794827)) (node (lf 1450033) (lf 136351925076026) (lf 1450033) (lf 1450033)) (node (lf 14564253847) (lf 8559964867118130970636) (lf 14564253847) (lf 14564253847)) (node (lf 17114783975) (lf 936839992695898144) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563942553) (lf 16912523388) (lf 14563942553) (lf 14563942553)) (node (lf 135802505339063) (lf 9150611993433217990732) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690018337) (lf 720654011879129102) (lf 53332690018337) (lf 53332690018337)) (node (lf 9408965512754617893054) (lf 8560081975002093977638) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12013854883) (lf 1035953265466703902) (lf 12013854883) (lf 12013854883)) (node (lf 12685107373) (lf 124804904730644) (lf 12685107373) (lf 12685107373)) (node (lf 66528037642341) (lf 140748226035732) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391789) (lf 140749837140024) (lf 3391789) (lf 3391789)))) (node (node (node (lf 598057) (lf 3359083) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 8043699249423435006004) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 114361826566204) (lf 14698504331) (lf 14698504331)) (node (lf 1657386792662138928) (lf 8191210135125922136086) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3288604689) (lf 1116988373152940039) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 13691125836) (lf 1466419) (lf 1466419)) (node (lf 1777865) (lf 1153022669072302092) (lf 1777865) (lf 1777865)) (node (lf 141303956283577) (lf 7010609512704666730528) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12684845197) (lf 1008926172358901850) (lf 12684845197) (lf 12684845197)) (node (lf 1515577) (lf 1144052852273938510) (lf 1515577) (lf 1515577)) (node (lf 1153045214564909264) (lf 8191147080333092323342) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3514795) (lf 1044926379995136038) (lf 3514795) (lf 3514795))) (node (node (lf 6641602578041397330052) (lf 123156845821996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216672815) (lf 17181925396) (lf 69823216672815) (lf 69823216672815)) (node (lf 1117020816129196200) (lf 140749836845076) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3277113) (lf 140750105575484) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 140751985573976) (lf 548875)) (node (lf 8486322024707362447494) (lf 9371756733043346669614) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 11953940559313576148996) (lf 1022425977802244128) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958059) (lf 127550328897556) (lf 1958059) (lf 1958059))) (node (node (lf 2885787659) (lf 3219847) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 9371981916323250487348) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697804) (lf 124809469624414) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859763) (lf 8191075029336124031002) (lf 1859763) (lf 1859763))) (node (node (lf 97866870866067) (lf 12483338298) (lf 97866870866067) (lf 97866870866067)) (node (lf 93091568025198314593337364) (lf 126458870415456) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 137453651968154) (lf 140747017977870) (lf 137453651968154) (lf 137453651968154)) (node (lf 68727329235005) (lf 7010555471708161441828) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 52228882915351) (lf 1116994970222805022) (lf 52228882915351) (lf 52228882915351)) (node (lf 94905178124558541550600218) (lf 1022399588180606988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 130307497435301) (lf 999913476015767566) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293461) (lf 1044949474571255856) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 8265060175009817395246) (lf 15637749927) (lf 15637749927)) (node (lf 15503777987) (lf 140754334023716) (lf 15503777987) (lf 15503777987)) (node (lf 8389500973) (lf 7010483406417541988374) (lf 8389500973) (lf 8389500973))) (node (node (lf 9887797121270128132100) (lf 100064618266654) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403519221903) (lf 1116992771199713334) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586627) (lf 140754334580840) (lf 6107586627) (lf 6107586627)) (node (lf 2007269) (lf 1044949473094860826) (lf 2007269) (lf 2007269))) (node (node (lf 3825410071) (lf 15301910628) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930791) (lf 17046683760) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825364451407) (lf 7010456380421731205134) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902398014) (lf 855774095328395300) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10625756950164884619280) (lf 123151745400862) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1548349) (lf 1022405085873045518) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266394278) (lf 140747554865172) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195173) (lf 936853188446240824) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 8412553066105004310580) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 140754334122032) (lf 14564335817) (lf 14564335817)) (node (lf 8523735119) (lf 8560081966206000955414) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370723237347941498886) (lf 783720902222528556) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695672361) (lf 102262098214970) (lf 62125695672361) (lf 62125695672361)) (node (lf 16577519767) (lf 6493992581253686394892) (lf 16577519767) (lf 16577519767)) (node (lf 16577781943) (lf 936845490254118944) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738707987) (lf 17046757502) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642841255) (lf 9372062994310682837068) (lf 105015642841255) (lf 105015642841255)) (node (lf 1585320401457348640) (lf 6493992582353198022670) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 141304224751841) (lf 8560118003799113007142) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 55528894341157) (lf 1144050653250650142) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971885) (lf 124806381305876) (lf 139100905971885) (lf 139100905971885)) (node (lf 66528037642313) (lf 792724797103849492) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211569) (lf 936853188714676284) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384583) (lf 3285391) (lf 1384583) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 9371864822732938641460) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59929625468997) (lf 999902478013808700) (lf 59929625468997) (lf 59929625468997)) (node (lf 958547) (lf 936857584211116054) (lf 958547) (lf 958547))) (node (node (lf 14026940559) (lf 12080701492) (lf 14026940559) (lf 14026940559)) (node (lf 12282405043) (lf 14630469710) (lf 12282405043) (lf 12282405043)) (node (lf 15101272217) (lf 1153025967607234572) (lf 15101272217) (lf 15101272217)) (node (lf 136904835801273) (lf 936853186835628064) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12617777306) (lf 1117019159478976519) (lf 12617777306) (lf 12617777306)) (node (lf 66524279119897) (lf 9298185953719744233562) (lf 66524279119897) (lf 66524279119897)) (node (lf 827491) (lf 8191183109130111352846) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 1153049059096592422) (lf 3227913) (lf 3227913))) (node (node (lf 8412526040113757855876) (lf 138550008840236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 140200551866551) (lf 124808529625110) (lf 140200551866551) (lf 140200551866551)) (node (lf 893003) (lf 114361960480788) (lf 893003) (lf 893003)) (node (lf 3440955) (lf 999913479236993086) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1044957173300133982) (lf 1138821)) (node (lf 3288670247) (lf 9150422825756193669166) (lf 3288670247) (lf 3288670247)) (node (lf 125907840311491) (lf 1044959918857977888) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056363) (lf 140753058463764) (lf 2056363) (lf 2056363))) (node (node (lf 10403029131) (lf 3441021) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 112162400469046) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920488879339946054) (lf 17181573219) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8121131109) (lf 936845489851465754) (lf 8121131109) (lf 8121131109))) (node (node (lf 1243022086067363844) (lf 102263641718842) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 101716973740197) (lf 139653010145376) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725718605901) (lf 6493929531958414721038) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050675216444) (lf 8560081973902582349860) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 34636696838159) (lf 15033171998) (lf 34636696838159) (lf 34636696838159)) (node (lf 105016045559979) (lf 1022408384273760268) (lf 105016045559979) (lf 105016045559979)) (node (lf 8707908163813707907236) (lf 999877188910809102) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227927) (lf 1153040263674527792) (lf 3227927) (lf 3227927)))) (node (node (node (lf 303109) (lf 3490139) (lf 303109) (lf 303109)) (node (lf 12416589993) (lf 95665028448302) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 1022425978204897318) (lf 5973286983) (lf 5973286983)) (node (lf 15906676909) (lf 8191075027137100775446) (lf 15906676909) (lf 15906676909))) (node (node (lf 13758472331) (lf 245767) (lf 13758472331) (lf 13758472331)) (node (lf 131403384938639) (lf 9298276005921082507318) (lf 131403384938639) (lf 131403384938639)) (node (lf 1769668) (lf 720652908340871180) (lf 1769668) (lf 1769668)) (node (lf 8121147495) (lf 6493992592248802672672) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893717) (lf 15435874311) (lf 5972893717) (lf 5972893717)) (node (lf 93696104730989123407855654) (lf 112157702864972) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101321435) (lf 8559982882616152113166) (lf 15101321435) (lf 15101321435)) (node (lf 141304358953183) (lf 114360215896100) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 123156108083344) (lf 139646433083422) (lf 123156108083344) (lf 123156108083344)) (node (lf 68723570810925) (lf 114358739558414) (lf 68723570810925) (lf 68723570810925)) (node (lf 1908841) (lf 1044919782924828692) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 8560172056890246201400) (lf 3326245) (lf 3326245)))) (node (node (node (lf 335879) (lf 3359079) (lf 335879) (lf 335879)) (node (lf 11745452171) (lf 119858847760436) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 124808529903672) (lf 5302231115) (lf 5302231115)) (node (lf 16040911023) (lf 8191183113528157863958) (lf 16040911023) (lf 16040911023))) (node (node (lf 95667176464518) (lf 11543830572) (lf 95667176464518) (lf 95667176464518)) (node (lf 11216124826914660876304) (lf 1135009369001164858) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135254427353238) (lf 8560036924712169029644) (lf 135254427353238) (lf 135254427353238)) (node (lf 66527500640313) (lf 8560081971703559094304) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627475) (lf 1117004866700378188) (lf 12550627475) (lf 12550627475)) (node (lf 135802505322647) (lf 1035951066443415630) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025179297) (lf 6494001589552452780046) (lf 123710025179297) (lf 123710025179297)) (node (lf 141304291885280) (lf 936853187238281254) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 88255274414894044227608580) (lf 810742496161595436) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1564735) (lf 124807857881108) (lf 1564735) (lf 1564735)) (node (lf 136904835916005) (lf 855780690384781332) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424565) (lf 1153029269363392572) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384581) (lf 3457393) (lf 1384581) (lf 1384581)) (node (lf 97318390243469) (lf 1116991671688085556) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124496039062568972) (lf 114361960783934) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974899) (lf 999913476552638486) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 1008905281637974068) (lf 11879587985) (lf 11879587985)) (node (lf 12550856883) (lf 917582) (lf 12550856883) (lf 12550856883)) (node (lf 16711885001) (lf 1044949472155336716) (lf 16711885001) (lf 16711885001)) (node (lf 9187586568371679461560) (lf 936857584882204704) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 18144022454295) (lf 11677319198) (lf 18144022454295) (lf 18144022454295)) (node (lf 136901614297269) (lf 1026943867859796064) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876195) (lf 846754801445732366) (lf 1876195) (lf 1876195)) (node (lf 3178765) (lf 936852088397725744) (lf 3178765) (lf 3178765))) (node (node (lf 88859811084653856798556166) (lf 9150503889449974857772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1144019321196298414) (lf 1044959918186889238) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 909355) (lf 114362363183124) (lf 909355) (lf 909355)) (node (lf 3244349) (lf 999903577189875774) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 140752387293276) (lf 1204359)) (node (lf 3825541157) (lf 123156980039726) (lf 3825541157) (lf 3825541157)) (node (lf 15369609413) (lf 1022413883442593828) (lf 15369609413) (lf 15369609413)) (node (lf 7584194661) (lf 936833394954944534) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 125356540198966) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085556937) (lf 124809468690524) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852564533) (lf 8191183115727181119514) (lf 7852564533) (lf 7852564533))) (node (node (lf 10256524826167014998022) (lf 13691314252) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 846777897163571364) (lf 138553766936676) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1567320846489067596) (lf 936831195394785294) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 1153060609606975724) (lf 828752497564123172) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 86441664369572064459407374) (lf 16643981342) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911276715) (lf 1022425976460066828) (lf 105015911276715) (lf 105015911276715)) (node (lf 57731273252903) (lf 1153049057485979662) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195163) (lf 8560289146082511536176) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1613957) (lf 3318163) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 8486511175887282241582) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 1044959919260631078) (lf 7047159881) (lf 7047159881)) (node (lf 1135037413527748780) (lf 936838892513165334) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13758734477) (lf 119855827861534) (lf 13758734477) (lf 13758734477)) (node (lf 8781442908838841073806) (lf 123157785346106) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14967054535) (lf 999876089398591500) (lf 14967054535) (lf 14967054535)) (node (lf 17114800375) (lf 8191093047033168429088) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805780631) (lf 16644087928) (lf 10805780631) (lf 10805780631)) (node (lf 101717107957927) (lf 9298140910026889052236) (lf 101717107957927) (lf 101717107957927)) (node (lf 139653010940122) (lf 6789122473134578204686) (lf 139653010940122) (lf 139653010940122)) (node (lf 141304358756543) (lf 8560289139485441769508) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11208532131) (lf 1144034160575987742) (lf 11208532131) (lf 11208532131)) (node (lf 1423205656064065580) (lf 1044959917650018318) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 66528037642343) (lf 972865486348091412) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260711) (lf 1044949475108126776) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335889) (lf 3211625) (lf 335889) (lf 335889)) (node (lf 1417261) (lf 12080513076) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 140752723574840) (lf 13758980291) (lf 13758980291)) (node (lf 1657386792662171752) (lf 8560136009401529499670) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 2214731791) (lf 11678031918) (lf 2214731791) (lf 2214731791)) (node (lf 97318457409704) (lf 119860458373196) (lf 97318457409704) (lf 97318457409704)) (node (lf 1549304248486395928) (lf 1153018271025725452) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 141303956299993) (lf 828750298540867616) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14698373275) (lf 125353386082382) (lf 14698373275) (lf 14698373275)) (node (lf 9076653869361651925142) (lf 1117019159478976590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345441489) (lf 1153012773601722382) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195139) (lf 114360350113830) (lf 3195139) (lf 3195139))) (node (node (lf 99517413531813) (lf 9150422824656682041388) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576082975) (lf 15234465812) (lf 34638576082975) (lf 34638576082975)) (node (lf 1117020816129425608) (lf 855785088431357972) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506487) (lf 1044949475376562236) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1646737) (lf 3424627) (lf 1646737) (lf 1646737)) (node (lf 103915460010125) (lf 8486511179185817124916) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 140754334236734) (lf 114912724082829) (lf 114912724082829)) (node (lf 111830139851395718072385586) (lf 140747555438614) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 12214255621) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 123159932829786) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905947) (lf 675618010907705358) (lf 52232909905947) (lf 52232909905947)) (node (lf 1040507) (lf 1044949473497514016) (lf 1040507) (lf 1040507))) (node (node (lf 18144022421519) (lf 12080021534) (lf 18144022421519) (lf 18144022421519)) (node (lf 1116994424628740248) (lf 9298194966416557129828) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1876069) (lf 855762000700489742) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 8560145030894435418160) (lf 3162383) (lf 3162383))) (node (node (lf 127005875314855) (lf 9298167914032467279916) (lf 127005875314855) (lf 127005875314855)) (node (lf 1597507) (lf 1022425977399590938) (lf 1597507) (lf 1597507)) (node (lf 1958125) (lf 140750776483860) (lf 1958125) (lf 1958125)) (node (lf 3547567) (lf 140751448604740) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286727) (lf 3293509) (lf 1153043563685855302) (lf 286727)) (node (lf 6715398561535624495238) (lf 8412526041208705155118) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1017924579749298371) (lf 1022413883174158368) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 1958115) (lf 17181573140) (lf 1958115) (lf 1958115))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 9371972909123995729972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 13959454812) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 6789122479731647971354) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 1008906381149601846) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 138553095848026) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825607806998102042) (lf 114358738911246) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056411) (lf 8560289137286418513952) (lf 2056411) (lf 2056411))) (node (node (lf 52231030448159) (lf 918834384642424862) (lf 52231030448159) (lf 52231030448159)) (node (lf 34638576050203) (lf 138001326563388) (lf 34638576050203) (lf 34638576050203)) (node (lf 130307766132933) (lf 936857583674245134) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195157) (lf 1153030368069730352) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 138550143057966) (lf 11342766245) (lf 11342766245)) (node (lf 12027736542807803314182) (lf 124808529739812) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693645) (lf 6125039690877872898070) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 9150503894947532996662) (lf 131403519221927) (lf 131403519221927)) (node (lf 123159329734800) (lf 1044959923018727518) (lf 123159329734800) (lf 123159329734800)) (node (lf 16980549861) (lf 8191210137324945391642) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 15033475168) (lf 1253401) (lf 1253401)) (node (lf 1098981675520925860) (lf 139653412798566) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 69825498701903) (lf 5903651735997144842254) (lf 69825498701903) (lf 69825498701903)) (node (lf 2089087) (lf 936852087592419364) (lf 2089087) (lf 2089087))) (node (node (lf 10625756950164884619280) (lf 112157702848542) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9224227824150619963546) (lf 140752723214348) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108608413863) (lf 82469546278932) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244321) (lf 8191201146618365050936) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (node (lf 3959775243) (lf 9297978767246163886132) (lf 3959775243) (lf 3959775243)) (node (lf 14027399365) (lf 124806381666352) (lf 14027399365) (lf 14027399365)) (node (lf 7584210991) (lf 936845489583030294) (lf 7584210991) (lf 7584210991))) (node (node (lf 43433863667727) (lf 9060614174) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695688749) (lf 138550948364346) (lf 62125695688749) (lf 62125695688749)) (node (lf 16577667223) (lf 1153003977374351372) (lf 16577667223) (lf 16577667223)) (node (lf 2089207) (lf 8560036935707285307424) (lf 2089207) (lf 2089207))) (node (node (lf 14564139161) (lf 16912449543) (lf 14564139161) (lf 14564139161)) (node (lf 101717107859607) (lf 9150621000632472748108) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555800609) (lf 8191075022739054264334) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304359002361) (lf 1153018272770555942) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 12013887651) (lf 1117018059967332382) (lf 12013887651) (lf 12013887651)) (node (lf 139100906021037) (lf 124805307432980) (lf 139100906021037) (lf 139100906021037)) (node (lf 62129454227529) (lf 114360215437332) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440941) (lf 8560289150480558047288) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79791760605869320014184452) (lf 3391851) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 8265060178308352278580) (lf 33538393350157) (lf 33538393350157)) (node (lf 981896882577490058) (lf 124808529936444) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1657386792527921200) (lf 8560145016600784257046) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 9731956877) (lf 12080021509) (lf 9731956877) (lf 9731956877)) (node (lf 3691421747) (lf 136353133035596) (lf 3691421747) (lf 3691421747)) (node (lf 2040025) (lf 936852085981806604) (lf 2040025) (lf 2040025)) (node (lf 141303956185305) (lf 846764697050382368) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12684894349) (lf 1117012562409111559) (lf 12684894349) (lf 12684894349)) (node (lf 66524279136309) (lf 8486511200076538052698) (lf 66524279136309) (lf 66524279136309)) (node (lf 1013431976446263456) (lf 1153018271159943182) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3383707) (lf 140748629180454) (lf 3383707) (lf 3383707))) (node (node (lf 8412490009117514285188) (lf 125355869110316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216672799) (lf 1022405086409916438) (lf 69823216672799) (lf 69823216672799)) (node (lf 1117020815994978472) (lf 114361826246676) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3309881) (lf 1153043563014766652) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 122059750096988) (lf 286739)) (node (lf 8486322024707295297670) (lf 100067235512366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940561512599404548) (lf 124808529707040) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1859787) (lf 17180622868) (lf 1859787) (lf 1859787))) (node (node (lf 5033271307) (lf 3375485) (lf 5033271307) (lf 5033271307)) (node (lf 26941189349415) (lf 1116991671688364084) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062962225558880396) (lf 138003609157726) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1126035163149254834) (lf 1153009475872096282) (lf 1126035163149254834) (lf 1126035163149254834))) (node (node (lf 1243006692703223812) (lf 12482723847) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93091568007182266614972436) (lf 15033303136) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1126021967331803290) (lf 5682272792713718054926) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68726792364093) (lf 7231916400593078714404) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 34636696870927) (lf 13690830878) (lf 34636696870927) (lf 34636696870927)) (node (lf 94905178115550791936065562) (lf 1022401787203895308) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 134705543946405) (lf 1044949472289554446) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326229) (lf 140751448440880) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 9298077843139431333934) (lf 11879653541) (lf 11879653541)) (node (lf 1035937878814244998) (lf 1022413883576811558) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315497005) (lf 7305631311597431685142) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887797121270329483268) (lf 102263641554974) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 96218744414351) (lf 9150566945342316298294) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107586579) (lf 6493893502061884063756) (lf 6107586579) (lf 6107586579)) (node (lf 16443547829) (lf 140751448260634) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893719) (lf 15301640199) (lf 5972893719) (lf 5972893719)) (node (lf 34638441930775) (lf 138555109113976) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232909873183) (lf 936833394418073614) (lf 52232909873183) (lf 52232909873183)) (node (lf 14093884496544365527102) (lf 8560145024297365651492) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1297089471455625232) (lf 7516831774) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 33539064504365) (lf 1022407284896333838) (lf 33539064504365) (lf 33539064504365)) (node (lf 8781695141208057757862) (lf 720660604922314772) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227941) (lf 855785090444673080) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (node (lf 11611234443) (lf 9150422829054728552500) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 846777891659677752) (lf 15638077641) (lf 15638077641)) (node (lf 8523735087) (lf 1153018271696814102) (lf 8523735087) (lf 8523735087))) (node (node (lf 96216999387275) (lf 11543085061) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695672337) (lf 1116994970222968890) (lf 62125695672337) (lf 62125695672337)) (node (lf 135254830153926) (lf 936838891842076684) (lf 135254830153926) (lf 135254830153926)) (node (lf 2023607) (lf 7969786161343779700768) (lf 2023607) (lf 2023607))) (node (node (lf 10404224882845061103626) (lf 112159112151116) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015642841239) (lf 1008926169741606990) (lf 105015642841239) (lf 105015642841239)) (node (lf 1585320401457315872) (lf 936838891976294414) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 1157564759124410592) (lf 1153022670817132582) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 88253503491431971867082756) (lf 1144052852273938462) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091061) (lf 124806918242324) (lf 16980091061) (lf 16980091061)) (node (lf 66528037642281) (lf 114360349671444) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244337) (lf 855787289467928636) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646727) (lf 3375473) (lf 1646727) (lf 1646727)) (node (lf 97318390292645) (lf 1026919677798498356) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458639373) (lf 1044938474623098940) (lf 51132458639373) (lf 51132458639373)) (node (lf 958515) (lf 891795195766030358) (lf 958515) (lf 958515))) (node (node (lf 10805715085) (lf 918833289090400308) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 15033172046) (lf 12550840499) (lf 12550840499)) (node (lf 15101272265) (lf 1153030365653811212) (lf 15101272265) (lf 15101272265)) (node (lf 9445854497302812360920) (lf 855771896305139744) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 103364831690892) (lf 138547391594608) (lf 103364831690892) (lf 103364831690892)) (node (lf 11511025036863824265240) (lf 9298276025712291807322) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 843875) (lf 8560117990604973473806) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 936849889374437424) (lf 3260681) (lf 3260681))) (node (node (lf 1368103) (lf 139649520484396) (lf 1368103) (lf 1368103)) (node (lf 140200551866543) (lf 138002669158422) (lf 140200551866543) (lf 140200551866543)) (node (lf 892971) (lf 104459779162132) (lf 892971) (lf 892971)) (node (lf 3473723) (lf 1044949475510779966) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 140752388227166) (lf 1204357)) (node (lf 3825541159) (lf 112161863598126) (lf 3825541159) (lf 3825541159)) (node (lf 15369543875) (lf 140752723378208) (lf 15369543875) (lf 15369543875)) (node (lf 1663147) (lf 5903651740395191353366) (lf 1663147) (lf 1663147))) (node (node (lf 11476770955) (lf 3473789) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 12214452278) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920480632667160590) (lf 17181728976) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8121131061) (lf 1153018271965249562) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237015) (lf 102263507779642) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 126459138850916) (lf 103915996995749) (lf 103915996995749)) (node (lf 68725987057741) (lf 6789077437138304417806) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020088513050138345532) (lf 1153018272636338212) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 52228882882575) (lf 15301640222) (lf 52228882882575) (lf 52228882882575)) (node (lf 105016045559963) (lf 1022413881831981068) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003056068993060733092) (lf 140747018567694) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277079) (lf 999895880608481328) (lf 3277079) (lf 3277079)))) (node (node (node (lf 565253) (lf 3539291) (lf 565253) (lf 565253)) (node (lf 15637815465) (lf 1116988373153202222) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 114360350171174) (lf 7047028807) (lf 7047028807)) (node (lf 16980484301) (lf 8560009908611962896406) (lf 16980484301) (lf 16980484301))) (node (node (lf 112711552835723) (lf 1105950) (lf 112711552835723) (lf 112711552835723)) (node (lf 131404458745999) (lf 112162668904506) (lf 131404458745999) (lf 131404458745999)) (node (lf 1999064) (lf 738667307118788620) (lf 1999064) (lf 1999064)) (node (lf 8121147447) (lf 6936714450018637217824) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825475609) (lf 15436144742) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855638) (lf 1117004865827618892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 140202833862875) (lf 1153006176531857422) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304358953151) (lf 999913477492162596) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1335331) (lf 1008926169741606942) (lf 1335331) (lf 1335331)) (node (lf 1423171021246464044) (lf 124808529559566) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 62129454243941) (lf 792721498568917012) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162407) (lf 936857586492817464) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598023) (lf 3424615) (lf 598023) (lf 598023)) (node (lf 12550758563) (lf 123157382692916) (lf 12550758563) (lf 12550758563)) (node (lf 6107537483) (lf 138002669436984) (lf 6107537483) (lf 6107537483)) (node (lf 17114718383) (lf 8560117995003019984918) (lf 17114718383) (lf 17114718383))) (node (node (lf 95667109314694) (lf 918828891043889196) (lf 95667109314694) (lf 95667109314694)) (node (lf 97318524526761) (lf 1144016568390123578) (lf 97318524526761) (lf 97318524526761)) (node (lf 135254830006422) (lf 7010555458514021908492) (lf 135254830006422) (lf 135254830006422)) (node (lf 13872496543863466164312) (lf 1153018272367902752) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14698111123) (lf 1117004866834595916) (lf 14698111123) (lf 14698111123)) (node (lf 135801968320663) (lf 1135030259721961550) (lf 135801968320663) (lf 135801968320663)) (node (lf 141302345490641) (lf 7305658328797149446158) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304291852512) (lf 855775194840023078) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 99517413499043) (lf 9150395803058917769260) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638576148527) (lf 13959454740) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608659625) (lf 114361020842004) (lf 128108608659625) (lf 128108608659625)) (node (lf 3408183) (lf 1153030368875036732) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646725) (lf 3482023) (lf 1646725) (lf 1646725)) (node (lf 130304007577765) (lf 1135006070466002996) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124504285601153036) (lf 124808529952830) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 811091) (lf 1044949472826425366) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 1026919677798285319) (lf 14027071633) (lf 14027071633)) (node (lf 12282388643) (lf 16643981390) (lf 12282388643) (lf 12282388643)) (node (lf 16711884953) (lf 140751448145932) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302006923448) (lf 972891879459455008) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 18144022454287) (lf 918829986595848222) (lf 18144022454287) (lf 18144022454287)) (node (lf 136901614280873) (lf 9298185957018279116896) (lf 136901614280873) (lf 136901614280873)) (node (lf 1892579) (lf 8191201123528620867598) (lf 1892579) (lf 1892579)) (node (lf 3195149) (lf 1153024870511509552) (lf 3195149) (lf 3195149))) (node (node (lf 88859811120682653817520134) (lf 9298077842039919706156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 139650796044470) (lf 140752723296278) (lf 139650796044470) (lf 139650796044470)) (node (lf 811051) (lf 140750642249748) (lf 811051) (lf 811051)) (node (lf 3277117) (lf 140750239793214) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 140753058463836) (lf 1335431)) (node (lf 7046766629) (lf 125356003328046) (lf 7046766629) (lf 7046766629)) (node (lf 8412634141899923931268) (lf 1022418281489170468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389533805) (lf 693636812161368086) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155307) (lf 12214730806) (lf 105015240155307) (lf 105015240155307)) (node (lf 123709085556881) (lf 127558583386204) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980582645) (lf 8560117997202043240474) (lf 16980582645) (lf 16980582645))) (node (node (lf 10256632912558071889926) (lf 1089614) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9002857885867424759972) (lf 139653278580836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826911) (lf 675618015605342222) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 8191183121224739258404) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1318945) (lf 16912449566) (lf 1318945) (lf 1318945)) (node (lf 105015911276699) (lf 124808529543180) (lf 105015911276699) (lf 105015911276699)) (node (lf 108203214782563847118798918) (lf 693636807732150292) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244315) (lf 1153043562209460272) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 9298167915131978907694) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 140754334040102) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 936839992024809494) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 123154362794014) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 125356808634426) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16577716441) (lf 1044912086343385100) (lf 16577716441) (lf 16577716441)) (node (lf 16712130791) (lf 1153011675298037792) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393367) (lf 16643981319) (lf 12416393367) (lf 12416393367)) (node (lf 101717107957911) (lf 1008918474234003532) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 6936696425724523053070) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106334) (lf 1153049058962374692) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11476967587) (lf 1035951066443415582) (lf 11476967587) (lf 11476967587)) (node (lf 103916399665325) (lf 140752723230734) (lf 103916399665325) (lf 103916399665325)) (node (lf 62129454243913) (lf 87967104499732) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309863) (lf 140751448506424) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598033) (lf 3260777) (lf 598033) (lf 598033)) (node (lf 26941055131661) (lf 136351522422836) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698520779) (lf 855787289937690684) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510992432) (lf 1153024868766679062) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473615) (lf 11678048302) (lf 3288473615) (lf 3288473615)) (node (lf 97318457409680) (lf 123158993305676) (lf 97318457409680) (lf 97318457409680)) (node (lf 12691900407449987383320) (lf 936849886958518284) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141303956299961) (lf 8191183119025716002848) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 981886983751221386) (lf 126452897726542) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9076626847213796245654) (lf 138546787516494) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622460577) (lf 6789194530728616263694) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227907) (lf 999913477626380326) (lf 3227907) (lf 3227907))) (node (node (lf 125905692598437) (lf 112161729380396) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705583) (lf 127558583386132) (lf 69823216705583) (lf 69823216705583)) (node (lf 1117020816129425576) (lf 114361557778452) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3178809) (lf 140751448539196) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1384601) (lf 3252619) (lf 1384601) (lf 1384601)) (node (lf 130304812884133) (lf 8486529193584326639668) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 124808530018374) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 8560289131788860375062) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 12214902838) (lf 1543675923) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 125358956118106) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357961290) (lf 693632409685622798) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007707) (lf 140751448309792) (lf 1007707) (lf 1007707))) (node (node (lf 34636831121431) (lf 98963563118622) (lf 34636831121431) (lf 34636831121431)) (node (lf 9150418326558640242840) (lf 9298276031209849946212) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 57731139018789) (lf 8191210130727875624974) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211535) (lf 1153025970023153712) (lf 3211535) (lf 3211535))) (node (node (lf 100617059360931) (lf 9150620983040286703660) (lf 100617059360931) (lf 100617059360931)) (node (lf 4765294659) (lf 124808529657882) (lf 4765294659) (lf 4765294659)) (node (lf 1941731) (lf 118761215164436) (lf 1941731) (lf 1941731)) (node (lf 3178821) (lf 114362497597510) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p32268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdd41915181842630f28bfc2a105520eaa8b5c06722d602ba8bec07100ea0b6a8bdc03d097545e617a835aa2ef139c267485190ee21425d4cc4d185a09945d4517593160f9c548476d90fe1db4033517392ea0f7c4c55171909e221c44a482590fe2094270516f827e02128a9c2a304111e46445879090f7050c8a9467d912621ec33e516da2da276c1d889d2a2db0ecc1da8a488edf1dbc0335159834e41be8ac87948f0f208c3bbc88d0f0d0b563bb906f05a945ae8ab876aa2d3209443f91678f4e06ba8b2c0ff0239458e0a08124a11f423c3bb516191461f6644387d890fb221c43e867ca2bf21fc412515d8f461df6445877ca2b720948acc87f0f4d455e4468776a2ab05148a9c0f5010925ae07b808492d325a44b580848edf1dbc087886d0f15426627080672132209a340c681096d1ebe43f87aea2a303b4042514f828e02128a6c62d13cd452e12083b30719409e3819026a2930e3489f8506a28f086c0e75145849600ba8a1c0f7036a02042545033878a40ca8a0c2fd05f6432286ec7050cae437289fc7f30ffa20da89ec7050d8a194c3a0513b8e020f6c87250a58e0e429289cc703214942fe07a81b490cb17ec32e90bf10c944de7fe857f1e7544d607c8084a2671ff43f9485990ee2162854c70107b642a244ec70105d60f641c447e9913a1fa4395c6fd0e5619d41c4513183063faa897d059111d44b632f82c5057544ae380814b0a4a140a894c0f90956020c17151279126210240dc88f113e206a66bc26919ad449635c86490e51448e07580d2a18f211c86351218d0a0bec259911f882600ba88ec5df223708d41c1511988960212865c70922220ea428682fb05fa432a88bc3c90e121aa43ab87208f37222c3cd51158f52444e84c8066a2231c2430b850ca21f1e9c3f1c87f0fc5443611985e490cf219c449881ca21720a43f3c83d0fcd442627184d2a20f190c3b351058c861ca2434c8690bf5440e363873ea2031c2428550ff8e12057428547638ec6224285dc6ff08ae18ac85d50fd84a6186287dd0c90c3143e6384825307de195c3a28689075543de20e84888ecf1bfc4238767218d43d634284b6a1e71c2412983ef0cae0e8c3448744905b18ec41650f189b212da877c24d078a20b605e82868ecf20b439487670cd2223c38850ed913e20b2863c6ff0a0614042f990c68e5f1bf439750eb90821532874c6a90e41439e326872ea09b1c2482650e58d761cb2423c6fb113a22843b38763111e20bc87247658eca211a872c5030a0217b43368710a1c71aa425b50df8ea6407216fc62d21be1ca216ec2df00f60b72870c6fd0d72192439550dfa15e1c5a86ec3ef0e81436e1f88740a1b308b41138592a1af15dc2bd8208a1ab1d9c43285faa1a717ec447889f10c920d63b28834a1a313cc04250cf8c561454823c52d0dfa433c388888f0ece20b444e9046a19f14b422c864d0dfa19a43368729094e13fa866c893105d432e2328463005d4326230845d005d129e253882e878f0f1c31c8282a18f19cc39450c58af215ec017481790ee205a861c891112621c2860d02910dd42fe44f886ea17b18ec83d50bb91421d8c417889d0ece223c28a87110cda13fa85cc6fd0e5542de2ba86a70c62164a85ac253057d42ce2ba863520f542c605e8284a15f428444e4857910e215a1bec37d0bf542b62fd883310ee21a2855c0bd051142a61758388a14f17bc2fc866305261262394c6fd0e514296354871ca14720b4850c89f111d427e10386550415427602682070caa419284dc37100ce1f9484cc86d0edd425e17c868ea12b100421742a7809a16941538208a12700f404c847f017d0c9e01d8227037a07a218ec31d0d0a0c9a848c787211f22343d2508d81c20692845c2ef074542263678124a04b1b34812508788821292842c689099d420e25f868ea10306f40f3507f8d620c8283ec43f0882122283dc709049a186283cc14708a241de026822b010941d61f9865707ed41ce110836ea0e3092431d845f0c3141be44687cca0db1104254506b8aee1c14362868ea0d3059c19247ad911a1eb2832c22720c9419e0a181b4a0cb01340de820a9e43089c1168f20a0c703bc07b8cde9017222c405449d893a0212830c6fb20be140c1c5882d0cde1d9c4478718a0bf1bec3f487f10ece1d9444788350a02140c33685ed0e311c7e38186310d4e1c7a82ec6fd0d760f9c398505b889e0212435c8190bf61d944355059913e1fa282bc6fd05d61aec1c890410e55415641f8548894f1d8c45044a1894201f4253505388aa11da828c6fd07be193c121872f20820e3281cc56d0d3a18a481c504f85de0c922c8c5750b2141361d283a70d0a1814392504b8d9e1a3a824c70708be1432823c6fd0c9a1164394867309fd41160a58390907f40a441f50438aea10742cc503d8d3618b41da8712a06f1bf482147eb8dfa40f43b3888f206e1fac3b188a120871cb439786690bd21c4a81bc38b0cde40da820c8a1207f224c3f5503d8dfa1fa444e838b0cea1cb281dc2e9071140e60e68584a06f0e342f78712a06b112c2f25033849a0e9a818c2f507f540be2fd88a106fb224c433437b86fa01fc1bd502d8d2618ac389502b85ea0bec1055029913e2272813c6a90e4940962bb8655040a16ca811c6c90e89177e03c807f05c517762ee80830bbd) (ReplayFast.packedGroup 6 0x16aa907c5ab0b6217f432a90d9241e081a90dc5b52433136436b5217a15e1c4a90ac1c103c9484e07682bea42318f430c520f837a164a906c2e924170ec49025209883a12ea903c517238246be8d78898a23f0bc488f84baa40b1c4c897838aa407194c36285b30b56480611685e6819f095406782bea3ff107c25951fd824a008c06b51fb845a081a8fcc8990e2147de0839088a3eb102c4048066a3e71a542c051f1909222028e7c631239d47be04d80d0a3db04fc09251eb847217828f4c6950b721b628f3c24d0751479611c85e4a3c7128480951e187820ea28efc2bf0582094410547b78f6e1daa8eec2530745475e8eb8502a3b70ba41c551d98136035a169c76b0f6e0b4a8ebd0a30e31475620e84b2a3a70f241f951d18d5a16428e7c6a70b21473620e84e30d5a12ca87bc63321ed472e04d9122a393026c06951c78d7a1cfa8e2c6572205470e288916aa383145c8dfc62b0e2146f631986ad083a16428ddc631227146e607680d4a36f05dc2a651af8eca15228bfc6370e3945ae22b84fea2cb352c0bf8d24a2a708bc0f6514b846e17828a4c45909fd451e0838124a243115c28150e58a6a142286dc243072142ae11b85e4a14f03ac06a5057847e213a822c75b0ec140ee17e91209d7b00c48b5489f8e024522449c651214d0b7e37d82de911b01248d7450d8e121432445c7012089221e1ed9056910b1c1c75e487f8e0a436a43dc70922fd21de380903a90eb010c8b2486d809a454a434c23510f5218e380914a90c300d48a3485f8c7642aa42ac6fd21c90e36380838c8b0315b42c0459f8ade167a0e8c03503a1074e01a81d2839f00d40e7440f806e103a205c0370815103601b840c815b00c405640a9806202a2055c031015502be01880ae823f010c08f411d80860472090c0430241046e021811a822300cc08840c980820322066c0410199032e02080ca83eb01140fa41f7808a07da0f9c04503e507e602281f8822b00cc08a41d5806a0752089c0330225043e019810e884b011c2124427808e109a211c047084510a602384288e5b1bf439645a18ade16823e2c8930f892136449884c9093227c42a401390da004a402c86d10091ef643687bc8f6321b43d8477b90da1dea408c86d10bd1f4643687d0901f21b4408475f90fe1d7a401c87f10051eee43f87ba8f2b21fc3ca478990fe1e223fec87f101d04163fe81048f971ff43e54819909220623d0c8490f41213e43b8868907b21dc43a483b910e22123eac8870fa920ae443884e8ff71fec41d48098ff6202240ac7fb10c520063fd882a8ff31fec40a47d3907a21823dfc83d0ff11ede41e87d28f6720f43df479d907a1eca3aec88d0eb91e0e44688008ee722343ce475b91161d6a3b8c88b0f6d04163c1810480cf1dcc033476b8ee2019a3b4c76b00cd1d863b4806680271d84009475f8ebe004a3aec75d002546d60e585848fe71fcc3fe91b391521cc2417c53107c2052c1c5867b0dfa0e342fc86750bea1cc44508893105e141a873c6fd21cd0e26380838887231c041c8438b8e020e2a1c7c701071d1c4637d87108e331bec38c47178df61c5a816c6fb20591cc637e87308a071bfc28145078dfe141a27fc6ff09fd140637f85008a0b1bfc28245838ada160a2c2c56d0b0910160278404a2c7012c8b151238092448a877c63b21dd40ce3849032a2071c14881508980964222153c229054d4276113909ca13f013484f50e98e0643a286cc57521b142560279094878f09341e3508b8e12422a840c22721013c861158f20840f01341034209809a0822105c04d0415083e026820e885f013c21747438e0a1d0a3a0c7050e811cfe382873e8e8b1c143a250238e0a408a106c04d0419079e01d81e6a0570134815450b8e0e142a1d5c7090755143e383850ea34b1c1c28645098e0e1422390c7030e4107262bd81c8880f15e420340d78092035a2d9c5770b65035602480d481a3012406840d38092034a05fc039017d049602581248b2715d42c945978aea165a2d8c5770b6116be2bb85ae8b5b15dc2d645ab8aee16aa0f2c03b03c907b601d81ec83d300ec0f441eb807607aa20fc03d083d0e8e38483a2874b1c241d243a78e120e9a1d4c709075140f637d903c8b2b15d42ca45998aea1662392c7030e491c8e38187228e3b1c0c38e51978092469286bc03b232d219e02690d68bf7219c2fd4cd384ce098c669475b8eb6004a8d8c0e51db546be068809d235b027c30c51ab9656289c16389eca353184434751a782e605b404a80bea34b03b48d24405880a10ba8d2c09f01a5468e024804d0579468631481cd04d5467e02784d0a33b115424c46f996ae1be28cdc6c10d46139c3794b6989ce13425abc5270a462d4237ccb570a5a2da237bc6f70cfe1be28ccc6ef0de2051c1bc4ebd8d461a3a6e0cebd1b820c1c76f519780da007c0f45195809601341b15127a052212a448d12711211fa637d87e8a13704cc84d518f807a463a8c9c6990c4a1c4e37d8712a3231af486e47c990ee1f228c7c4f1096946361b2831c8d4b00ec352904e9e9307c47a447158df61c5281dc24320754286299891e8fd31c4c85087e8903f21dc40f518b891e246a8c4c2ff0d1d460e3529182a30f1c0412183d70711461601d82ef07820c923e3c84f110e1f1a680cd3d060e34028c1c03b05da)) (q (ReplayFast.packedGroup 6 0x4fde22f850ea7eb0fb4811539b8d7642e2440d39b11014fce2bb86cb25754fc690b8728a7df1c448519148a36f1164322861f0a261c4444b888f1132207c8768765093246dc28153ed906a187c8fc46d78b3e1b5c21084d9099d4fae29d8744a7d31a7c3a3917ea7cf225c41e865ca7cb01e409251678eda459a9f1c6c325794f8631a8286a7bf115424a53dd8b6a19729edc5c50dad4f661818582a57b1c2495e53d7914620ec36b53198496093c98c53d5a26622a485c50438d5a410a9e9c5350a154f4629a92268f9b038c16880a922ae1f329e7c8830dad4f361798324a79742e42fa8388a79320ec43948538d9616aa40cc2f5074516062c084711032214a9e3c5370e7d4f1611981eca787207c24a53c18e0a1b249dfc2ed0d1d4ef632186210cb94eee1208388a77316d4162865ea76f06f410353b58c861acc2e2939521714ece22f8463083d4ec64268870a75f4c0c45153ad8b8a160c9d5c8830db14ea642893a78b8a1602441c84d11054e960a293a381ee06d29d0d02921714e7e17983208bb318cc244848f0b2203cc2ed85d901094e762db8580a73740a439453998d360ec43895397a1821ca293bc63524ed4a463849290a72b430432e5393869e458a9c8c29d03e54e3e18381cea71b0424347538b8caa0aea9c4c029004a03a409e80d103fe0492248c0ff0221122e248860309154e1e17d825707514e16088938386de4e063f3878ca6ff10cc1ff810f26ae102a9bec59d03e94dee012802d083e02fc356937983b24dde31a8592a6eb120c251537381c200c409881150f161dec889800301554dc609f822b068e0dfa9b7c7f90f814db62c38481083d168e2d1842ea6d70384018804301fe1dba9b4c06500c201748b4d16909b54d9e1ff840aa687194c3a247aba6861eaa9b2cf870926359a9b1c0f909554d8607984a8a5b301fc96c535f8236003c0f9535da6ae043a9adc67f096d4d662fe860b09194a8e31d92a2a6af20243c75355810601ec25453538dda17929a8c4370ed94d3e07c84a9269b020c170534b8d9a195410285ac890b18e423ec6ab0e490d8623e84850c310d661b0868906b14d2611c84510dda179a9a3c0ff023d4d16258868ea6871dc40fa530581ce4c129a0c7890f014cfe085868ea67b03fc08746e18dc2179a99dc1c103d14ce62c585e6a66f044400480a8a663018c02f800b001e4cc299ac34b067e1a3a999c3510d1d4cc605492db021d4cbe080810ea65b0c1c992532b90ea4ca63c993278eee043a992c06300ca074c9908114a6471dc43d553218f3a1e32065c08901954c7e8ab877ea63b2c54575851716654c6e08892e902394c66179802ea62f017c032826705a1032e06593170efd1e7e0818151023a1e543cf5317a2ae02aa98ac09301ce034a395c701262a213c3f788a50e554c563388679262742e4988d04107114c3e11781e8a61b1ac419083250462079a937c5130a4649ba985c0f520cd446601e9118a6131c243819307a2da29844f683af158d4c1604980bea60720ec36c53018bd242e297fd1710b014bf633a8388a5f7037c06e8ecca5f320ec45152f78372073a97ac27503cd4bce397883f0a994bc638482f520954bbe12683a6a5af0bd496b52ed81d20352975c11125d31ddc3c952e783123502972c2f506b94b8e129908aa5c3087c88952df85ea0fb496092c2a5bb0bd41f683a4a5b71dec3c552d980f20b8296bc3eb04a60eaa969d11325a54b56359872ca5a7209c26e52d1840a0d8a967c62b0e2d4b3633985f309fd4b2e1738336a59309341e283a2a58f229c44c92c58e5e1cb42f486690e214b0e36483ed0e814b0630683aaa57f0f8456152bd85ea1a3a95dc6b10d1d4ace41b88352266229c95952b988a2179a95bc1cd0d3a160a95ac3e710a94ace1f0872f0e5a17d433a8390a55b0fa495652b18cea1cc2957c3b110ed4ab6327872e90ff1b2432b887ea5570bdc10452a987ba090c44552a784920a1a952c249057d4a8e1248618a5430384057529f82960e3a94ec1cd06154a6e35e84f10ddd4a6632b83ef0e894a5e0f18324a52b0f0417792352525422e1e0908aa5270f04938529185de46a4845528f845e0b8224dc4590ca2126a946c3990d1d4a2e22b912aa513129c28152878fc60dca942c711215e1cb2941d1a907514a062bb86cb0d1d49fe3578590a4e71a6c3169272967f18ac59f527d8c5a1c4293dc64d20b949e60f1831ca4ef078c2c952758d9616b2939c3b50e3149c617783a4a4df211c39650578ca2415a936c14b072217e48955115a22a0692935c0c70ca24672934c3310db5499e34991c0a4cb185c143526388b2031c3288498a4c3417c1c5525f8b6a164a92ec60d0745496e35884b6a4b312dc25a86ad083d495e8518502a4ab050c1c05253882612ca928c0bd02e5493e03c84aaa49b0bbc190524b8d8e1d128f3c3c523cd492609e8124a47314ac32690e724724672923c7770ed149160f186350b31432e0ae90caa487117c90f524182ba412291fc639247b0f44392523b849a0e8a91cc1830a9948de177868ea46b0ea412983faa46718ec05e8490a463107425a522f91421d8c388522d8c4a1a64388522b813a035a914c24d2115489e22f8508a44b03b425552238a12180c85252218d8a194c39f521f8c7602f424642af855e186290ec5b50842) (ReplayFast.packedGroup 6 0x15bc32090d48def18c437b54b78c0a1c92a5ac8a90e5d52ce0ec81c8a9630bd48ee539d8c3a4e72a57c0e9239152b629d8508a957187c9cc54a98d264fc2a53c243110d52962fe8744985303fc61454a382524cf2a50c13f06860492a4fc483017d52660449498a08718cc821549d80fe526e03d81b4a933036c055444388860212a4bc559036952563fc8066a9270acc8f754918e7a14f2a47c0ed01a552363f3837285171b441bd428185021814145543b828a50eaa45c2f320fd16962d285e4a64f13749938822a913502c26d5487828e1bb41bf54858b4e082aa41c147070151860a39460a903079448c81e8a81b50340d245898d621622a39d473022151fe04580aaa8cf04c40c09466a2b304ac0ba9159023951f611c8084a653051407481b48f331f9c3cc4c2982524ca4614547b81de06d2a3cc0e901a551de07f9475821e51ce3bb87a5034951c60a39076a8df024c069546d89f626daa35c34f06aa1a3aa34c7a5035d519e07f942ca8cb0d1419d868ea8c71b243a1546184720e0aa2fc04726a1517600b801d0109516e0e082fea8b3005400d808486370c6c18a868ea66f455c99b545782660c148399381a7020452a2ac46f0155514e03c807b06760c4c1bc5451889a513e07b84a2a89b100c20f51f5808e0ffc8fa544b8bbe092496c544980ca099499881d10f5e1ec43bc878b015200240875447862a07a2997c131265d026604b80990c31511607f87890f2a044408f830106520bfaa21c033035e1e943d387770eda0014087510b89c2442c1b954418b16107aa02c227280950fe3d381a4a87b062414b80c88edf00cc3b7543b807203bc04254398f062032242c3cd09090a8615082ad0c314ce62259338a2b7151c0d3915b09b516262c48326a86f04043c3c135021e1e1c26d5435820e458aa19c2130372074aa18c2390462164aa17c4e70d4612e2407c12901fe06349954001901e444c0008422a85b069c848810ea0b703e482d542b854a082401280d0a85300dc21c9112a84f02440644b0d961616dc586517581364312628cc5115922a941ec89a098a345d41ed83e11309307e1f0897c97a72f4c60f8c5106122f3aa12c0dd176d48f631c8683247946060948c2981fe046a5a3c5bd162d2a0e41e8832950316dc5a34a7f8aea15dc53f8a830b7a2a0260dcc1b230230a2a11c30925ed1fd63fa83bca8431e2c087541781ce505aa0fd1130daa1f941b9541d811602a2611c5750af64c3a547c0df176d2a2e5478a8a97a7308c5e983031791308e18283071845506e192837a9837087c10c8c1aa83350643b453378eee4cdaa0cc7770229505e04980d09893505c62482151879505e1118219185d505642787ef071d504e03d807907055046040808307054ed630e93b4a81f16dc5914a8f8b6e2a3aa06c7a30f22046a484c5750af624225bcd40d16e617145bc540d8b7216f45ba5407825604729bac5750af608cc0f4537184660a1293bcc2917be0c1c62c5161888e03cc9ba41ad8eda06b24b8c7b705a125b619382ba92cf1a1c4b0c04b009e135a484c23103d123e622788f781f212a2472c3d10def1a9c39245a982b6055c01744df8c861acc85c44cd8d5e49da028c04300a2349202bc3712216137202ac5fd0c0a0afa028c047008a36246ae84cd0b4e16a437b8051098a1bba028c0471b12239426f857d00a201146ae93711ae2011c6c484cd0b4e36742cd805700aa1b542e98811104e503226fc051008a35749b88d71008e362426685a71b3a0c9c6a988f709be364a47bc047098a362237bc0471b1201146ae84cd0b4e36742d4805117822efc34286a30d5a4dc41938d711aa623e46c9934511ee3612266c051008a35740238d8917822efc37b8351068e35c426284cd2336364c35683271212354c47c8d9c91ef15fc0fd88f6921308b448449198c6a164237bc0451aba011c6c48bc1177e1bdc10581c5099a011c6c480451aba1bdc2628d9320ca354c02886a30d5a4dc46b888f91b3a242622285e291f31a8c26fc6d509bd1bde0228d5d20ca354c0238d890dee23962628d928def01146ae822b1ae208b46ce805109b21b5437b84df91f207ee1838d0c80a301146ae80471b12045c5e08bbf0d62503c26484c5099a364c1728351038a0bbc028820b041e08b411591c51b3a35c436a8909123225c44b686bb07b60ce48b090e080a32efc5e080471b121ac426682ef008a35741a884c51b2613246cd940f0b4e48846ce8051045607ec6b886d5121224644b0897111ca090c296864d110e259c0a4850a80a3011c6c480451aba169c6ce86b1098a364ca0780511a96501c26f540f8602001402986d11a1a04443c78801281b011c6c4805300ae131426e8d92a81720144135407808a35741a3813d008e36245e08bbf099a0714105940707014cce9c68124899b133434744df9ae21b5449f4051808e36242648d9b177e2f04266938d1b264ccc0228d5d0b4e501c9108d9d00a21b546b8813f21110146028805300ae25c426f896122be14cc0d6c7a703595026115820aa80f169c2d486eea667011c6c485450992366a844d08926660492a02c1bd03c945fe354917ea80707a419382330b59500617d8257074547ee2d991fb0b554ffe2cc82330b214ff631d8288a74f1a549d346df8dbe1b9434753fb81de12329fcc0e923dd))) (q (q (ReplayFast.packedGroup 6 0x57260ae9110ab8f14ec881507b85de0f048ee4eef9afa398c0be8eee83af0f2c177824d20f6217c0eb9140ab1f03fc094958eab8b0f24a5855c3828a06d2ae0c24d29f956fe124885ea3bb0fbc8ee55bd8ca616aa435c86b297556ee41e8844ab7300f401d8598ab6f117c24655b5902e11c2ad9c123021946a636791a8ab6304fc88d55afa9861a3a9dcc201277156b63e985d2a3c30bbc8f055ab8d7e16aaad4c6850d121bd2ad3c455109d5696328884eab4716d49a555a1809a013c2d9559f8c2e0a12aabc6412aad56763b9814eab371b1c29c9298ab330f148655597837a0822acac6c7099d564e0ae93d2ab23403c2b18f02a2bb45740d3558fa5d6046aac6d091034d562e2de86b50db116563198594a5830bd41f692c127e954de1f69536aa4f0bdca935189805600b48c455898a6a133aac3c02d082a54b2ac2c2f9005d560e36685b0ab0317e41c6557f8c8a1972abec63708f955ee1a082beaa8b03c4aa255798c3a55de2e2865caaeb4e9c9d8d3b10cb920c632986c50b5917de3808831106e21f489985f7072155ce0ec8282aae314dca914f07816605ba6a4cf071a92065c71b556fa62a05baab6c03b00720a02ab5c65707e2408a0f7c1ef0b5955a60c28d60aacf00ac0af5565a67e057a94bc6af252d558e063852f1ad9558607880beaabf18bc427555d820e5282a7fc40308cd39566a28e33032e3c0a68bcd171dbe38ac0cb8d3c9a2f53fc72a81851a2d48a61df9228aab7191433145a183e21682aacc07b00f20e02aabc5bd0cbd55561f7955384a60e9a5c1c5c51705554623f84870c31553e41e8662a75b18749d6554d846a0e02a5bd4b7075152c61f594b0a46b48d41d2554b8b6a072c2c95549809e10b4017554784560822856d0ad0a092126424886ea71708149c55545846e0b8a968c6cd25a1550e07c82e2aa830aec89182c2aa7f42148b184d6aa7b17942c9553ba80a54c29ffd3ff0bca1642a9cd52d0106112c0f28592aa6f206430690228b431ad432085bd0b4247c436c55358916123401e90c8aa674364a98c593206a1662a97c0eb05c554b62cc93ff03c954ae428883d0b06098c32f53b98caa0aec9dc85acaa5314e48e2552784a207fc0e455258bea42e2a91d51f0b52142aa90c2030391547e2318508a837117c05e863b091d495e22b851524ae48b218fd41b063d127624f849caa3b1c4c897889caa374ebc26f54158e025052a8cc2390bcd545e11f91a0a5874b0c30694fca25b19549a582050b6a44b244fc24d103117ce298814b0e5e1cb42fa85f30ce6227aa8ac713215e4ad2a89c69d0b8a5422a88c2f507514c3e31d93fd261e0a1a8ebc4570a2a475aa87c3b5047e0b1c81e91a12a1b1f2c44d5217a42e42e2a85c61f0d361acc26f85c5114a228c450885110761d8c2c186d906061c4a957d399225e4aba9ddc2e9075e4eeaa84c3670d6e1b62a22c1292889510e0989442a21704ec88540578276015a2ecc6a10bb14a0e3849282a05f1bf4817522f8c3e48baa7dc61f29f5102e21c840aa2b704e48ad5327826a4c9a8fac43323e900060238000a85b04c4a16538582664e12370c4490dc146a638491a8a7ab1aec9ea540b886a502a8acc10322b152a635994a8a8cf150ca33543d812250f29b5c12b26d548263579208a36f14a48db55078d5a48228fdc2eb23f5438632990e0a737190c9cd44e1887a1382a69c13329a5532e22394ca92d7012c4b545a5845a1692a11c213284550ae075942aaa0b04c408740cb81b6032a9b3c43526cd540e0978490a6fb08649be538f843a4e3a9a9c23926a547a635a91e8a4d714a4935529b8e964a6aa6dc23329b54db6227936c88fb0f3c23e54478462511a99cc2332671521e11c9486a883112ca205485845a5212a28c55f28a14bde10992f6a74f18749d348e58c6223922d1c4450b454e4e0849392a5eb08bc97a527b8a6649ea43ac12910e921b6114886ca76f089c9db4051808201429a1c6c5268549163579244aa0318dc81344058882101284ec1bd2139425621f9094a10300ec84053d587b64f5485451fb84820f6c1c450e18d8a47ea817c56f205e4382a7fc17d030235b2a7ec3ed103148be917939aa9870bcca615141a19245040aa83a8a9f7485c9cd5145817a15d422f91a5091e18640ab815b082a4512931c52f24c51c8e1e88722a9f314b428154f78bd217bc98954f58d9a16ca8a7c235229d16be32a85aea9e7107c01380bea9e308bc0f254ef889e53b611b85e6a81704bc1ff840d28161372a75c6ad0b2d53a631b8724a9cf1b2c2d8527f83ca49fc0f3457f843215fca72c1b903a1538e3508592a9c3003406642b584aa0ad48d654df81da4722a6ec4eb09a1536e2c581e8a9b3040409a810ea9af04ec3b644e182761b5427054d581d647baa69c3070229423e84781aea9a3480c2ee542782ee509aa67c58b00c61ddca67825d278a0c0408a54cfa2ae08cc2c5806300be10c499b80af060211a40f4802d288153362fe860d05055126031805f2891532e01e80f309060214a64c021083d531e0a280f72231527e079949ea0b708dc82d54c58146028430c54c385e200baa60c02d03cd52fe31584570a2a11c24b5c13d12d5102ea44840aa46f1c2491b507ba3ce41eca5ec15902aa4312a5dc45508e10b06861866285730b0430682b8a973) (ReplayFast.packedGroup 6 0x228c41d921b13ce16a44f184fd2432277a2d4c6b111a2235434988a10ec6228c41d925b243212ec26c844913be105c36d91c106ca279418e84f303c2076c04285a9123121f60a68693061a0f6c35b82eb10fa3fcc27e8c7924362b8405e8171029249bc5854ff3829a21f434988a10ec6228c41d830d0d6e3fcc358921b15fe24b4498925b0976136422486db27660d948d2939f0642056c88f8ae123822c2eb1e8b0aa4371a4c312918c9fe7053463cc87d2c6e0ec41ed8a59276a297243ed63707621a4c451883b061a0f6c35b82eb10fa0d9493c8c7909fa48645284c79861a1adcb1b83b10d2622843b188a3107631e490d8c7b8d5a12da63cc6ad0c6a56e42668593237a16444768a5503be076452884170b52470452b90d1123306cc0b6487d8d5a1a4c451883b2c611fd6200841e83a31ab448c414d98f21fd40a68b132c7a29820a6c8a1207e228c41d87d90faa0f6c35b82eb06ce1a5c9dd9509066e0cd436d843d043204bc26d88291042208c3c8877729460c3c0e894a72552053408e47f590fa31e445086b106021b44393853f0ea6148c81f830d07b60bac1c2832907ee267c63e8ff91fa637cc44582410fea12da43ec6d10e4e14fc3a983db10fa0ca4393838507ed31e663c83db0e4e1b441c2832907ee1d4443e963d162531e663c8b0718f654ac5954c7b861a0f6c1c287070da21c9c29f875306520fdc63d8fd31ff221f4180925b0d62511243ec6d106520dec43e8a6098f32c1c63c9507163931e636887270a7e1d4c451883b114a0c341ed8701070a0ca41fb8fd318f231ec7fc8b1d1fe60904574965315f13fce38386ad2cba3fccb26869714c251163fa8df298f7149c29589b28feb31ec26090831cd20bc417994450fe9593635b86db13da0d9cb268a60acbb1ab47fb853f09b2151c2598ff11de6106ca27565b8cda470ab2cc6210cc5595e321865cacab099c3e656538c9a4c02b28c7070aee195483849f18a26145c4f8518d8d62229445188511076496c25d84d908124632b27c41d28355936266921b24b5486635691bd083a16d490c84b2a31b161436d81cb2319434635684bb096e106c868564b896e12ec277841eab4f06f4a6d55258c56569a942d33f05fd17ae20f84ba89fb18ac28a9285237e17ac27e888f20524164a925649876658dab1fc83b2c7d54ae34a83db09be228481f88a50c86188ca9556478c16123ab22c6ab0e41590e34b9508ac831c041208623109d54aea9591faac7f4e9c9ed840909b212ca9edc69527b558ee34a952aac6b112425d562d881212ea5a7c6950c4e160a186c3ad2c6a58dcb16830d105f58ec530430d875a0f6c17586b7169e20ec3ec87d526260d9c34b9509061a0c2c19b8335043207443c694a283a306e40e845f3905e41042f9562d875a58dcb1a962cac7b138c92d563b879627b2b1cc4e30ad158de35b869321511eae0dc87ab03a558d61e796392c6e1a5cb1a5637875a0f6c17586b7169e20ec354963706ce58c2b1bd6372c730eb412093d50c9a190c57a5637879e58d61e889d2ac67148c57641d18f661e740fa91e903a158c687886daac5f46ec58c562d84824f543268af8ac571d94b14c5270a9129ce3268a72a9ef19342968730a1530bac1ed94f70e2642a4afb56278d9619542d642778d9610ac267426f84de09dc30c5525aa4a0e42a53c64f294d589630a82be882b18cc8648415005d4f8612693e0ac47031c2998d7e882b105424453cf88124f3a24dc0c709354b2e1b392caabc7578cae35621849a0b6aafbd4f7242d42a644785f520b242a25b5c17d1ae119f632a88528be30bac1c845eb8cfa17ac2f88b6b0e2155d62e29574a28b57dc8a254fb8c8653ea0f7c6530d8a07baa95c5c52a555526aa485b2ac3b17f4b0e561f8c3e1c42b0ed359091e586e22384a8ac3300f401c848eac07580c26f561784824f5290ec4550357197490e8494835308b415c405b8352016c0d553b984a24ee2b0ac3b5242d128e22784a2ac27190c917561184865692aafc53b2b294f3e2e293cf274d4c0622a955e90fb0d9c7d9467d8df619f443e88a1112a4c02b07c5bd0b3d583635991048f8f1f1c8d0560b87d242e2b04c3e127754c4e1ef864f04864c4ab03d059109558169f5860b295935ce0c28d72ac07228481f93baab4b194422a90d4a0df1164ad24121a0de0482b00c635064d57fe3068286abfb193ca5441ff83fe0d6a980d3010e21143e0ad84650a1d57ee0ff9540abf319342998728abef18344164b738b8a2dcaafac759227957ce0b68173012a057aa9ec1e52a7254f2a15c229285557c61ee92aeabdf05748f355ed8a7655aaac2c2f72b0957aea56860b2b8d57a67f08fe90daa3eaaaf1c60b2bc5579e363868eab9b573483a95c6aa3b0904a8e55e5862e1a3aaf1c53b0a1d578630b91a4abbf00ec192472b8c9a115439555dd8e4a180ca5655db8cae4fae36393ea9ac33b2c722817d1ac157663448744abaf22648df52838d964a0aaeac7570e41574e0a58531256614029e5d02909bd4e860ae92d696d74e844474b598d0a0b9439283ad07112d3e3f688a3279526b64d68b590a6614c45a74b5996d614bc5ac49c39af2061477549ad938626dc29689acaba308a416d50fd8e0a195c87e55cf88be52b2ae6c6c70a761d0a9a6c07d2699572e382865720e1)) (q (ReplayFast.packedGroup 6 0x192c2cf56118e02584236bc6b50dad122630b8488aba303ac15295d096a714a45a956bf87be0f9454856bd87ce2a62b5dc52d13215ae62968ab8ac17193cb0556b784da038c13556b5ad6a15742af8f08ad6b405c2b08efaabc30574af091e0ad6704dc0d7910f06dd4f6e09d840aa5f31accb0692f927b55ac62938af6ad5f14ac95656ada15e1cbab55c3dd07195aa64198502ad4f08fc1be56a584820f841c652fd8e5e1cb42fa92fcad47090c83745f78bee141ab50c8a525594bae07f812925d55a7e29690e6a5631bf43268455109e1fbc45292b107115a763d887e4939316dc4e4569ba55a2672b4cc6430e5d5a5e96c90bead2b16dc90d5693826251cab48c8a1255942a635d90a8ad1f111411985e6ad1b18343a2568b889a23dab44c0e901a15a1e326852d0e515a161f38a92a75f1acc9d7960cad072c142e28afe96ff16f42db8b7ead031a8c379567f8306365ab3ec6a9097559ee209941aaacb1a6c8db526fa98a55928fcc0f505c5431e96d94a2908f211c863926f0e5e20d433485e923f159de04d815eaceb14cc873566f89c6557cb22d095096951f6227947c9123187c2a488910e21575e3598728ab93144c91653dd89ce134a9afc66d0e211e563ca87bb26bd4eb604480c8a63b0494360938ca52b112401e804901d6453a941c40909691abe07882e286170c2c5998a8715921adc1e486f7163e1a54b3786a92cd227bc59693ad039607348278a628a1b5724286430b950e2b243578b0902ba1b44194929506f659145438ac90d5e2c240ae830b0e161b449e98753263a3f12357c6af2c8a0ca4368837b06162bac28a870b0da259da357c30b15d6145457d84550d262a1c564832927ba1abc12991e11342052429792190a051abe17783c10a2a115431586930df628a498c89ef20ae15b42b78677163e2c9c35792190a0a052494153dd86162bac28a8693112e46fa185d3dd2cea27bc3498a87159259bc185963d14c50c2e17383b5207a22543ea830b039607348218b1ea7bb2a1c56493dd150e2b24aeb8b150da21c2c3a98afb09f21484b3cc53d203959de3a88fc4aceb2a1c564824d078a217c0e58693129a252c35b966f22822c7c9d68b2ca28318ec12683c510be02f420e81d92282123ab37c36524f25912b36c6b10649575e3858b15263a144c9eed24116114c661fd92c8a4f30f04926c6b12499486641a95d69fe720f49ee4c79a1220452543c14d18f22a1c3498a291fe64c644f7862d076649e43894ff387ae053434986b72cce298c7f992af0fda1894315883b163e48645755319829a252c4a6966f248b0f2c922966d252e105c98c566f829a59bab39c0ff0edd59beb378b1eace3115c427554ba16e50142d653cf879e1bda63cc14d070a1b441948a870e161d449e7837b2c8a599c7d58c7907a60534b3396450d260bac35b8a63163e2cb4a5586ad0c6a22543ea883b0616552c36c4c79829a599cb2286930d6e15f48c98895107631e2b33c3b114c54f3e54386b12c7a59c49e783ad2cce1b443858751029a12ec58f841d263a478ab33c6b1029a1adcb339192a79f58f4368870b0ea24f3cb3984690e1605344f7931d07663f92b39c14d163e541c5755671829a0924b378b1f12962534b36566f950e4f3e0a686b7279d599e44b889510a220ecb338409097213649ed8b2caccf05349d38b2ca79f1ac434993cf16592a1e0a696672cde2ccc34a8697029a56e48dd8a86acdf1a5c0a68a630da2597eb1e87568be70f842f947ab84261eaa838c70720e1561e3199586a87b037ca1e552185ee548295bc629256d4d4e2289352a5371a8c94d54a78e92597aa23c1c1288d14361e4815d07521a14a53850ca23f1a1488f5667829a599c599566d8c6a0f2c92281e305124a5c20b80b32985599e0a696670d5243a48dd83cf2c5a2c7c0a696450d6e59b42e293ab274d59b60a68b2cacd701ec2f351e988ae144423b430d8b720c348f4566987a218e481356678da259929e7d25b097613649e756658eae598e35484e3096d5986098876eacbf14dcb2f871d0a1219fc30593c6acbf14dc3018508acbb17f4881564d87ae25d2b24c60b0a1159161b38a628e4718e439155bd8d8a56f2b1fc5c5168d4cce0409332ac6f031c6cb56318e922caaadcc3cf2c8955e63ac95ccaa5718c4adc550980ea00ec039838106391aae35583cf2bb94516ab68707228921ae22a886aa94f180c39254458a52481a9e4c83d2afd4e7e30e85c527b64f24abf533380f2129298dc8410a9149e68978ff2a437190432e50858e0a1b1c34784d7210a050499951cf881216d48e7518d94ba461e50282c713a545b61b38a049fe70bac8c34c798db22d3e58f85c516592c2e07f931a9107090c1c4487d8c42556a2d4c6452af113f635495d4872314243019026861b220c5a7414d87b61adc0a690b90c9a137c57a414d87221a54335869109fa0534452830d0e0253a437b89e715c20904b298af0872305342d486ab09fa0c341ed86b705d621f437b847d0e42186c450903f231a279c1208391029205b448cc56124b521f62d4814d0d560c3439386d12ba916a627e814d114240fc452885111460c341ed86b70d52409c31885a92c7e27a49dd8a5c8b53279c9dd8a5889fb053431c830d204d053618683db0d6e0bac1c2814d2c6e592443e916d0d26) (q (ReplayFast.packedGroup 6 0x4d44ea876f17da03f4a504b8f8286183c2ba85ff0af2112420f848d01de138c0da4b5d9922088c019860f0aea17fc2bc8c550266019c4008c97171e2d742248145083e51ec2464b5d98aa324434385750aee1a0c64286f50daa2d74bb48b5a971f14fc2b084e11909292e34180f7181212da4eac1292ce50c9627d879e819b112c06680db01be0c94b9d8c05172d03362ba85790896107c23480cd0ef2526419280f714961a0c0da82db828a12da066c7890aea18442ff857b0d062754066800901120244192973b171e058c25b8b8b050e5c7c08996df17a5033616d85750af2112c20f8469019a1dfc8ab80ab064a5cec3c48575089615dc2f091eb04662e645c994d31715292e34385750aee1a0c2b1855f0bba47ac37943258aea15e4225841f173e183c308868d0aea15ec341921f02c2312c0b396df064927562258c04864b0ea41928c6717b2275461342db8aea15e4225841f051a5ccc5258c39052e311411b860f0bfe1234077921f05b5292e146973308965cec6028a4b00622e5414b8b96980b15d42bb914a9497292c07b828d2e66112c0208c2f180e30c41108c05187630262af95c2980f15d42bb91ea94971e2414b8a4a980b10d4a6b4a4b8aea112c2bb85e123d6452c1198c41183a534c5e647fd8aea15dc2bc8c0f088e5cec20f8b9108d200c404480db01561de43ba877d019a0a343fe9733180a0a5c8a58c068ffb1e243fe8041182a10dc5e394a317ce292c6048133044a1db2525ca4b14ef0d1cba84a4b982a10dc2109755085127561848a4b14ee0ecc4ea57258aea15e43419725083d5e1e2bb9094ae7715d42bc84472e755b4e02581072da55e1637385dcaf07124c63f5781a63e02a24fbc04b009e13524f9c9f713e227ca5bccb7916215d763c8975c96f315d42bb8b788f7b04b4198976b06e21ef43f2577f8a8626dabbec27d03d55b4e2bd857900725b4a433c229054a219abbdc08b01c602a2313c7a50eee534a2c0c6270b015de6111945eaeef02240545775855247baa28c46928a100469be859d0022109ab8fc2390dda5c7abb9c2a9214d5dc602282190ed15dbe0a290beae5b157425443218d1a1a0cb96832118455db613492f6aed7085c19881f2aed316e42db8b28adfb149cb7e57678092013416157658cbe430cb744c3d98b20cb461e57638aee15ec114820aa48f04540238437248d49860a585250a264982bafd75f01915d8604487ccaebf1df4baec7a303495d6e040808307015cbeb978b2caeb35d5c63f5755aeaa3032babcc910b3a30e2baacc050b3a3052ba9c1470dd60e02ba8c5770af65022ba7c6eb06f55d361858b30a97b184434694bcae972b241eb8aa4ae931a0c25b5607a56e581c9dd572b8aea15ecb95574796665d16b338ac88bc715d42bb82390896178aba1c1e706320a1aba0c2bd07f15cfe09e81b50abe12dab55c4592d555cf62af93a4ae77120c20f57398d0612eaa5ed4bd07515cde1839384ae6b0394b594c5d81ce0212625c5ff0d06059c3924c2b9856312c1328ba697c730ac62e830717c55cce1168866ae6315d42bb807d00f61782b97ca29058e27bab96c5750af609ccb95c22f03cd5ca62788754ae4f1a0cb92c449096d5c8e0049504a2eb041c8ba4f29860a0c1c7945721889a12a2b8cc5752e315c7e22796eaa5231ac494847438a721d0ab8ec0e12e3704c40d24adb88ae116456d57198d5a4bc28a8c44d22a14c0eb7485c52606225275fcebf1996099476b571794360b1c4f157159f1e5c4e79d826519ed5c4635492f0ae1f151c80646ef89ce1bbab86c5250a05412eac2904aa78f1af43a593c6ae1718ac34985bd27ce46fab84c67f12c15c1e6c8849320095c1680090171ebe1d1c2ce85e520295c0e3638960ae03144c98d91c3a19a1d8c8e1866d2ddd5bfe1ac82feabaf1934aeb56fd8c4a44942db93c911495bee32986c52b415be60be8ef8ad4f18b4b5341118222003c0e9553f8d1254fab7bc6cf05ee1a3ab7acac313362bd42949593161d5bce35192f088b7116c28356198d862212221c04f0885560630b86052c3153860ae9032a0c3145c8094781ab024182212c0670eda1fe43c094e1084940be32482410c5e40bab78d0ed0cee4522b0ac62d2c295bbe28a91bea87350e421356ed82ee35faad7c6b10e0e183c23295ae8e631ae439854f58ca6080e10194f4ad5714bc28145858b0a20ac44a919288f3090cb55447388f217b423956eb8aee15d42f1510fa21e06ba988c3cf2ba91fa63f496eb0cde4c42b75d0b90cd21fa2b74c61f0e255b9e337838eadcb18c43ac56e3acd21d62b70c6ad0aea1b243828605049209549e0868f2a5a105cac256df8466079ab6ec2fb04ae0eaab6dce5f02fa35e2b6cc4170975497e38d925f0cbd5b5e35c93f0a9f31164a7c56d5882e54b27a4c3e31e915b4e04a802eada31c1c34747f38cf619cc1ef87f321b55b3e1f085330e615b36358803b06450c2e1858aa4ad1f42042d6c5b32d1e16b2b65d12f11055b260638a26ad8f1d6491047af8b8a16e459041cf84360b443e787af0eda001c0e756c18e025b02b62c5210a4a2642280c14b253e19ec28050b18c7642c2431c3b310c65b0e8979192ad8314bcb60464b8ada5844437864aad83052c22c96a30fde20cc954867b0a0d55de782873d1e05192e32295768b3f) (ReplayFast.packedGroup 6 0x2e4416d8bcb01da127c2ce82bd1756526414b87790eea28f43b6877d03424eb2190c10d2e722f34111973b171600c406680e52e4a11a409b945f0ef25264a3f8bab29be2f1216dc437021a5ce4ba48bcd04465cec5c580cd008e0394b928469033e00f40a382db175601248a882311792099475e816b025645d45e142dbae725d242248147007a41dc5e5859d171604345e6972508d2181c30885770182526414b82bd0ef2238c3dd808526fa08c40dc8bc8821b5ce4ba49725089200f430785ff021a123407c8c0505b62f7c5458bd50642089410c8bcf28e22f2a190c0cd05b65ce4ba48321179e04dc0868b8b01c200c42248c0517be29c4023843722cd0c86066810d2e725d2416d8b8b01c200c422485ff2e4a183c2468c0517be03e4234803d252a453c5d5804b007e013ca4c8bc317aa1de4095935085b729c4b9c97490892043460280cd0d1a15dc34184f301c203745d28b89212a219c94a8b9d172a0c841918b990b3a2e4c1838a7d09e20b6a279cbad0ef21e240668131022a0c0461185ff2e725d24b92860f021a123407c84490952157427984f122362f8a5d6d739021a15dc5ee8bc7175a42545ce4bad97ba2f1c5d780cd02622eb4b9c9749089217fcb92860f021a12346028469007a2a24a4c80ab010e000c004876f1766519c5dd804b098a43140838bfc977715dc84a868697675d24b9c857717664254a6f8bfc97672ecc25e8bba97bb5ce4ba484490bfe5c94307810d091a301423480cd174a2a24a4c8bbd9806537c5de4bc7808e033409880330bfe5ce4ba497250c1e043424680f908d2112401e8437175e27543b4876f0eee002408a80ab06022e34611804b1726453ca698b98975f17fcb9c97492e4a183c086848d01f2112401e8225043e08645d78b9928e22e525d7d7392e921124b928c0508d20334a4c92a104ba5cac60d8867175d2eb6b9c974908925c940868c0508d203345ee8ba1193e2a2c09880e11902011c21b8bad293202ac9508bb900120974433876f2e56306a5d6c10d019a2e840708bdd026229c48474a8baf0e5ce2544c0e1265e4b6ca3f4a718a7e17fcb9c97492e4a183c086848d01f21124254410dae725cec5ec80cd2e725cec086942502622f1c53881650af615d497a9749089232246138bb717fe150c0208c8d097a301463f8c91043e10dc5d6410d819a04c4538816501e25ce4b9d9749089200f434680490126219c86280fd021a05042628085151231fc108823715161dbc21b8c909517033409897392e92012401e8093218a03f4087878d0fce4a542bd857525ea5cec5458c27060e31525e3ca7102ca5ce4b9d97492e4a11a4066803d0d1a2f1ca128c8917b22ffc0248093265e43143c7810d0ff6146427d8bd3898232325e3d7392e762f64078946f2e725cec0668bb716165ce453881652e762ffa585c10102ee50b2538c0f10af615d497a97392e765d24224803d178e29c494a914f009603340988c2718ce2edc5f6830902fa2c2a538c0cd178e04c42bd857525ea5ce4ba48bd3022a1e343f38c0715161e2c538973b0892322462a8c270a8608741b78c8d065212f46029763151231fc6488c09886e444a545d7392e76033402e942518aa219c1b78c39065a2a2c63b4c07ae722f1c06681310af615d497a8bd3022a1e343f380f12e76301c02e942518aa024c433836f18720cb406882a918ed301e5e380cd026215ec2ba92f517a62f9e08a877728d12f1eb9c973b17b1242630885750bfe15ec60e974312112efe0759774975b04043b74b9f847244625c8c6070c2215dc2bd822b0412082c83b834101f2484a5c7c0e501c22e5a544c047008a30d253fc17722ba509a538c033006a2f22518c73d07ed1a1e5fa843717d50b6e2bb8a7f14625da42e28a88819b033434397390d060b6c2b084b685b729c434182da94e306d42ba857900fa29c25aec1450ac206d2547c6e90bc50336b9c8687019a2eb4607844701da1a0cb9684b695170aa4a0b4a75809200f430785750bfe15e42248147083e31742464687819a1a1c60b4a71883e183c2ff80f727f51a1e343973894df425426b4a318aee2a2c53f46878d0612dcb9e860f0bfe5c942469315177d0336b9c80cd14621a1a525c61d2ae928c6b9c8a4b0d0612dc2bb90952f0632342ff85750af2112420f860f091a1554436c0ef2b8521a60948b0a8ffb149c4d646878aee42546068493181e304c2ba8579088e107c234973b172252643bc87890d062f1c25b94a309822f9a066d7390aee0334343909518191a1eb9c85750af21a1c223973b083e11a4bc38b9d01ee1a0c3fe973f17d51ff6a4c87790f12528c5ea4687ae7215dc169d09518fd0336b9c87fd019a292c64884370842181c06086110aee2f644348c7705a61a1c436975918720b0c14e8a3290db5d8c194834717da0654614468798ee324406086070c2215d42bb8c45057e0a645188a330b6e28d2169cc7717b200cc64884370c0e030402086110aea315411281330d0e311415f8a8f0532109416985b714611a1e62a8bd9192200f4343868d0aea15dc3418321184e0c8c1838a7114de23c4bab85b9045229d437a844922a921a65ec868d0aee15ec3418b5d10da5d644348c550642309c191830714e121a62bb895f007a5c9c4344b5d992201040608c45151e088c5ae8b8f190a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c8c789390d3e005c038807505c2193c39386fd007200ec1e688d1047e0b1c23583c32306243447f83f52c2e335c786446b947a24b400b807100ea0b8401d807711d2073478b846b29d212ac788446b875a1c6c23543cd975a253c3e1918f124e24e400b807100ea0b8401d83cd2ada0f1c47483ad121a21dc89988a92d32149c48f47c3927a1acc4aa88a5107a005c038807505c2253c51e8bad0c9e00ec49c892d0c3a171432f82c711a20f34ab683c711d224341d687c292ab2ebc5d649538d62413a3e1c2e9262511ae51e825d002e00e401d803d22fa23a44968629039a1f0c6668f0f08a611ac8c5494f929e25121e6c01700e201d41e682e12ad9165601d803d0b29253e53889390e161c9c039807100ea01dc4a7846909562e543a7917b0d5a179c80c906112d22c424a7c03d285e29dc01e84b509b224e48bd89550d5a1acc4a9939f129d29de5388a7692d317144b447e987661fa25d7d60b11652eb600b88dc97571ac48c24ba7a20a42bcb0f4ba58c860f9c9174ba3a0b240a429583e125f92e86452883d2cad2e76321865e9733010c4ea4b978d32470200bc017172b00f4a174b938c86187c9f8401794e2005a5c8cb8b215e499a41fd629107e575a00bc0170e4e29dc5c68b890afa01c401d803d00ea01dc2f384ab0e9e44dc80c4b8f8ce644125c6c92d0d5a45ea5c5c5272bad2e2601e967c94ef01c401c803d00ee12a42454017802e252a2fcc61f0e2d005e01e80172cfa251200bc01714e2249a00bc53f0e1600f403980710072005c00a81b502d617e40af84bb0d4657b4abc45f9807a50bc53b4501a25617e42804b798c56475a547c191031238d2545cd47031a3442484c9092a1129de01e84b514ee437494c855314fb12ec354875894ef00f433f84ba8d4b3a249738e2c87870f0c35248e38112036cbc093ac8f8715b486a87c323411f1e95b83af0f8d1fd63fa808511661fd404290a111c529d636786b105da5b42538c03d09c612d251ec6a72a5525661f082e9076257da484c6b105da577a471c51f2ad6252a30bc04d0092185c30582c290cf219c298853312b1219e45d852d11791fd6027804b0a3e1b3c26b479381da421a343c43f0fe91a0e14b82d08c2328a4307c3e11425178e0ba812b281913ce2e286430c4a1acc88288a529524ebc42893d880af1b5402b42db8372017c02e87b30f3a1f4c0fb943306ce174a169c54300b5087e1ff8422821b1ddc3d2805a819b5ce4066810d043e2e3cb9d84f2843f033416d813110ce069416997392e920334b92846905b618445d08a89180200f410f8bf1009613048ba8c9d030a2ee210fc2d30bc6327c10f861117420b6c066936b030210dc34145e385a65d2451e8ca2843f5ce4ba4810d05a6311c2ff97250c1e1844246821f0bc65c7c64f42d3819a5d2430882d305b604c408685750af6150c34186870422087c47187790f120454a51830114e207a451e8c1b24ee29dc5fa421f8422088c112821f12123102341c61105b65ce4ba4972508d203343418a89174612f45ce4683819a5ce430886830f2617fcb92860f091a0b6c5d98a7501fe05f4a034a75ae9229d464184c517e529d625e84c117d51a1e06682d30a865d24308868305b604c4019804708421da421b88e30ef21e24a518a71147a329c260868694e332a42608bf691c70334b9c97492e4a11a416d85ff0c1e12344718a89021a15d42bd9499254209745de8a3d2dbe30aa51ec5750aee5e12471c5750aee2e9cbc28ba48c230b4c06697392e925cec30888e30a862f4a471d7392e763222308d7392e763224b9c973b11c61e343f3878b10ce0b4c06682db02620434ba48543188a2fb46468c97008612f463f861118aa088451e81a506de05f40bf817506622edc63b8bff1872039ca494611819a0b6c09880332e722a3c6488611181128f618085750af60c141838c672efa309a471c2db29462fb2433c7a50d075ce416d80cd0eee4cbcb9284690eea528c341973b10cd1a0e1699749019a2e845c6854309822e8a169c0cd05b604c4019810d2e725c9423482d32e762e3c4718a8b0d061e943d38775172e5de45ce4683819a5ce4169973b021a2e3c34148e3819a5ce4169973b021a2e3c16d8131147a238ca3480cd2e7204345c782db02625c9423487770eea04545cc8301060e4dd45c948e3819a5ce4169973b021a2e3c16d81312e4a11a44714a3d819a5ce4ba482d32e7604345c782db02625c94234971f11c72e94a348775a2ae1ddcb9180aa8bc70844b9c97490892088410a8c5918625cc4b75804d09ee4462169c5e319221dd408682d311c608941118c4085a75ce42bb843705a5238e27982db28860332308c10d2e925ce430386110aee15ec1088c4914ea082cabd82088eeb1dd4ba485e31922138c5bc486797fe5b4c5f64775ae921bac64b45e3ae925ce43ba86ed0bc51dd6b9c9749089215d42bb85e104660b6c62a8c270c4e13cc066868385b604c40d744f3821a03340728c44864303940d742dbae7215dc84a8bd517b2033408697392e922f34072972508d215d42bd973b17160b6c5ef971f179e04dc19081af0f4a455c057825d04ca5b7c5e44321ae725d24b9884490a7e12a216dd7392e925cec5c58031019a011c0868bcd01ca5c942348449007a181c3088577044610dc1908bcf028e) (ReplayFast.packedGroup 6 0x30c4b2803e8f6f060c0ca8e30807f013c026803f009601b403785e70e9e40648028e791ec610dc10c89d48d0721dc2368e0683770dfc010804900de36440dd8d83083e21dc236c9650e9d06ee024804b1a3a013c6c381bb1a0e09ee07f812926fd07e648e81bb9256218c293864d06fe1bf4027804d00420124037846908aa107c5d5827b233a361c6ac8bb51b06207440f846d07fe10cc1be88a5037649ecb579125084e4dbc0fc427b9756145c2348069009e013401f801b0096030c4338e3f1cda39ac01b846f0866330c05f825d171238c40d081771c3a05943418e4704f6409c4a44683842a1edc34148678a4e05f40ca90e7114e1d942a784d91179218e1bf892b10ce008403788bb12ba218c4b18877083e59f243bc86708be18dc8d295b702ca5402431c8ab11421d8c5cb8951209205249209243122a23641f0886286ff24ac4338877115a0dfc45d88f10d3622ac4508763238240f44a8924311b122ae295804f256a5abc892895f120a4094470437f90ee219c45688ab125622fc34d88af0a4e1934035804b00da23944b289570d66575c4ac88a51226207c0ae9719234a0dfc481845306ce12647298527009e012c0be819521ce228445387630eca153c26c84d50d121b3c81e88e512ce57bc46b48bf91ca23ba457c8ab16d2219a455c92b0a4e22b443b80490096145c7398d8b115e22ac34d92072382136444788cd20522e2c46448af80d601a45ca48ad925621dc2ba8867009a012c45f895b0a2e2eb445790611ce63d7453a88ad029a0cc44648fb90dd623325d6c87712b624ac28b8bab80d601a4024804b1ce6362c5cac1b52df12da647288b892b7256c43349679226240c0a6896512ad256e472891c917f5784433487790ee4f3c4a44877917e21dc4b288c890ef21dc37b8948919b013c025895a90ef24844a483ad1256219c1e4891111da1a9c293806900da0f8417490e7114240fc43b93bb07160e240a4823d234a182c91f88cd05c6468a45fc921116e252449586310d4e2e2c451883b009e007c025806d11da22fc26a86cf247e07942c985b52c862402472c45f21ed22fe26c801f00da1a5c45f85b5216e23940f24965809e012c273895b8d821352483c4550186126245fc6b327ae57e245ec04f009612cc33f84d490cf14f44a68867117a22fc4b2895b12ce11645c48efb172a439c45188a110764334483804b1719241e4b288bf009e013400e801b0092012c6ad8d2102ea34cc283815f0cda19ccb8484d116d24bc426c8b1124d2241a5cac0490096060c0bf8d20971301ac03481b4917b219c0358069171206d48078efb117a01240258d8d171b05f473a48bd917a144c4654b8980d601a40da892310ce0124025900f0a223bec6c68e7502fa22e431b9027075a0f2445b85f312212c2e12083b32dce1c4a1a7c34f0d1d29fe08393e523dd29de1968a0e8f2b0a5410a879486471ac419149bda82606d24b7c6e50d620d0c1bd494581d2419a265c13f266a0494265938c927b005484b90fa9273123c2468447125b03b4254490d85da243248fc2672ef5246e3fe89ad0a4226f248bc01528f9243636792ba921310dc039411d82ea047247fc0dd161523a606e8a7e91bb04cc183836e91a30ffc219840c918b06140d348b381c233da44dc6c30de91f0e36091768ddf1c2417793f28b2b01f403d85e48a0b0d64955835c892f1a8c25b43d7806600c465a43c38aae1282148c645107a207c90e41ef90761f6435b83672c860cd42da81ee841311543228494816f0a6414b8f5680ef1b0435186ee80eb18ec12780b7050901ce01a92e080e31ac49e6403d8fe244cc41a889b0a0a17b438b403b84a60aea00cc281050e06fc0f44017802a012c8b740158032005400b88dd121a00f4b6682e505da00ec1eb88fe807b0064486803d0cea22cc01d403d86ca2e5400a8909075a24f43e18b8d0d324c0c49c403b972a005448483ad0032243400b88dd04861f0c5c696c3071100e6897902c80332eac00acb89128a005448d801911a2005c46e88e9007216d42ca89392a1e24b201cc939175a00544748b890c8e251448d869b0c3e006446883b5058e5d9200cc01700e201d41708039007618ecac08284802b247c5d68b89003225bc31588e90d361bec328807100ee11a425283c3002a005c068807300ea125c01e8d07176a082418391bf1ad6225c44795252c220b841bc89171ac60fb41488d7a807b006401e449780e201dc23484a5002a005c068803b1a9e00f606388c480331f0c310807100ee11a425288e9007600f437d869b00321c4c388849708de3cc41848df4892f00e401d8cb90612333a104c039007a360c2378cb080331884328845500e201dc23484a50786005400b80d111d2006403a8897111e207c41e86630cba16d453b8497176a1084ad295bd051e08246ac4a778c42005c00c803b00ea0a6414982972b4a30dc63a8bd7184a081c1a0830718a529c61639516947b1a6cb0f49698c3e57c24aac61f07ae4aba4a7c3c50501252e0c181951c5122ce00b88dd07ba22ca493c6c907da45e23e1cb891289192e7bb8cdd04d23c5a235c61d0c950f363a085fd0e390f1e34e929c8787252c37e801700e200ec03a8bad0c9e253c17087c30d3e24e48c783c307ca0f7c47f890d23060f1c468823f058e11aa1e1cbad129e)) (q (ReplayFast.packedGroup 6 0x1c5c33888c3112d1b5e2de86d6a17b188441e881708e2473c32e50af87e644f22bbc6b10aee1b349df50ad975e42f2854c5690aca245e0a180f7122d4286124908f8aea18d430c47e984821fa283cc64320f1421e35895e4a0f309041d993d4802b012400a5077845e09cc171427184e241be0df81e4a0d31a1425c4faf844a00cc099945e9eaf026c05082be822304cc18381108417050411583470886082c84f84c70b553cb62c594c1288100463b8880b00213a1622784a89c3303b40248147122d37be07c844f09490a9e0de82a7009a112c2c5908104de2ebca264a8f82ee2a3a694cd291d0a05f470c4b679e5a3ebc1838dee96ab00947ab49bf937e2d542978b66a0b7350c76282971d99413e79b83071f75412e8528603234940ee0758084a05b17f42d94ff5997203846dd4f818b164f12539c64314e5338679b8fbb060e380a65eccbd19c20c1c6684f5f809601341ac4f5d838e096c7abc02305fd3cc6026822d0109339e0e081ea8ffb14fc3fe45f1848217c25b4cb6919cd28ce32386450c8228ca787c225026e443c1b94f0d8d824f72673cf2704ca339a784cd91120633da3decf5f1f763cdc3de8e749d7318142fe97669c530a6461543358d760cd26dcced91d720c1c6dc4d83805600b417f47fd8ffa58ca66bc17d1a65333e6f883071f611ef60dc87bc999b0ac48cb8618996b115c288850299531a6c1d890a8994f14acb4c4ca382ba44441d5484787c214ac0a58846993f118c232802e993b1b443ab4c9785e2079a648c6b106ea1bc2642c46317b1320e066868e990316dc95b4c7f86ce1adc36d4c778dfe42b2633d76927624e7262ec65504a60fac10292d72a82026c1614c558102493a629c23304720c8a625c62124353126b1a84b6988f139c2718b10988b098c18189d298830c640f24c3b849652ca61cc0e10bc530de11a8231050130d608097368f2b1e54a1f4c318062038c8894c2f8d66148c3944c2b831e238a1c4c3b10711309e86085a8984b19146034c23ad7e283c1ed8a1282a3040c0c4815096bf0904b2087ef07192d6657282c7142d2cd602681bd17892b3629185f50e5a1cbc41a92cc955718d4a7149af806604c407287608ceb036c8ae89028beb148c453872d0a46229c39786bb0a46229c96a969918462ca43988b210fe217d43268c250cea144435f857716be2aac59a87030d3e571431b8acd16b21a3a33acc250c9a17d435d86750a46229cb4c853f0e4e1fc427c8aab135e14f44458ff507d62b32612c523114e5a64326864f1469308e45388990a46144c9624c1d88824892527c3cf14b9277652789dd0b6a4adc56947318c921cc260acc1d0a5e5b1460a8af2983b5b1460a8998983756743bf4c158a3e488460a8c170a5e2bbc3a48af8982f26543a4899e982b147c9a183d50ca64fd42bb956b0e0a305460b89751336187c957890d12f9305e28f865327ea4d0c60a83d50aee55ac382852f14322bd430f92af121a294a60acab90a5e262a609c2272b2d303604c80be877f0efc1779296980f1524add865c980b1bfcb384415890602d420a44738c661c2430c90bd04b2561c0174037806200dc23946f38d4613c43a586bd0de5300e22380f30949300622384a497ff4ccc2b34bfd84620de25fbc6a309e212da5fad51f17b109b6a86826c97e71b04ac44bf18a6e489a3ccc18b025a0cbc08d879920e52fb655b83b114a12fae198958e97c7508c18487b10f16124200ac01522a12f7600a96e097b30054ad74443802a110a5ebc01520952f5600a914097a700549224bcf802a43425e6c0152a91105600a841497970054ac24bc9802a56620ebc01503ad2f1e00a9570893b005424e4bc5802a548a4b5c01512d52f0e00a94c2977b00548654bbb802a416a2ecc0150bb12ee600a911e976f00548d34bb5802a45525d9c01520752ebe00a90c8975b005483b4bab802a41e2017c015005d021600a8084972f33647c4846f1f012e5610a82211e952da61338263199d2c2e67482651e55275638295e6937b00541df94bd24520bbc38486b124f2254c25b868f0dc608c41a2948292cf5ab4b744963802a113489a495da2ca06540c18e38823704b408d495b8c5258ea4acc62d16151e56199879492af050c4de477581c21dd22f1c1030bc51ef610b87bc92a31becb5349158dfe5a8a484c0471211183e1f4860e8f8f09043e347fd8e4e1ff2489c57b2ded1fce32787f2920b1934b6744918252124210fc433043d1d0e06e9426895b1b1c3a1445b895a116a481c0db275923c617c95b291cb1ac491b48e18d624f0246cc6332289235e305961c919b1ac483448c78df65492461c6fd2ca523061f49622917f1bfc83748bdabda573245cc6b32a3522be01b91f4915b1884a5d48ab802a114411b915490ef0d1c8f6486790ce3bcc784819b1a95219e4338ff90306366a433c187030a3602431c83f134214a457d483f8a56149c4c843898ec640fc17493990bde0e22392d03916311a0e34f872486ff39f46cb817d1e0907e6b069127274d06ee1e486f68187139c24b403f929a0dfc495802100de218c293803f0186107c0dd88bd12ca136441f88c8837722e40378021083e145cb3e88ca81870dfc01f88c110c624ac43b88cb118e5bf4461804f009a01b403794e712ca179a01fc1f906fe218c0dd868310ee) (ReplayFast.packedGroup 6 0xdbc65f8db50fbe1f9461881030f2210c408d818d031238147088d0b0ab248920a7c3b924f20d6c3e883cf02ce058c180814f02a2528c3c687e70f161dec1ea83cb075a04b4110914b06e60cac3cc89db105e187c34992052ef61dfa3ccc30104420ee4096927906b61f441e7816702c6053c0a894a30f1a1f9c1b986d10d621dcc3bf82651e7e419418b906b07ed1dfe3688167079e33ec3b9c9190eb105461108cbf1b6a383404580e30f320b1c1328dcb276e0acc685818912061dfc8ab87730156054428a899e8f33022c8bb87cc829f1e64a51878d0fce1e2c3bd87850f3604b4110914b06e60cbc0a78ceb17be099479790651fde39742b1913c8fa30ee41ad804d20fe522c18e868905e242741139065276e16ac6158cd5276e0a34026822718560acc6f494a30f161f4484e868920ca16ac1108171044e1a34345804d0d62496c25d81450886100406c8bc305a2531412e858d210137a61108de9197e342c133976099ab0b1466a81709cbb452c1b986d12bea053a615c6b1189230aa3cccdf11b6a040c3cc4cd58d623d5c662c4bb080200ba1dcc22106020ee4194914b22a92f7e675977b1d510ee6110835b24f20ee466283cf0d622f7c0998301022a1e343f383730da24592662c6b124f22f7c0998301022a1e2c3e880330442013418e8c3d044e4edc72e828d0566348c02080df222610c498b8cc5185750ec92d4bdf97be2f846d5813d229d0ee6110835b185604cc18081150f1a1efc3f387850f36452c1b986d107720f3c0b38163029e335489e906506461a2417887410cae083a66ad63d0eb1053e3688a8706161d4467d8eb31ff6022c08083e7029d0ee63688301063a30f48328e5d077244f448c87592cd21bdc84043b98da22a1c1dc870b0ea23a0a615cbe11b5637c48ae8d0b053230f40b38163197e36d461582651b96419418b93f2987b04f4a45812486b730f41ad8c5b18b224321adc35b187a3d346f18301058a3d0466a8fb11f9649e41f9828d07ee378ca51878b0fa21cf47e38f5b02c63a7c7e1850b1ea13d6e7d489191eb606d40a2925a9eb7036407782d104ce338a66ac33322de563c7d4818b02c63a7a61ec35b187a528c3c687e701fe04b41628f4124f20c049c2837306520cbc1988f5b22ea3db41ad873d19aa3da40b18e930a163d947a8c18d09f6264a66ac73b0da20d6ca51878d0f7e49e416283011ea20fcc48c87590e1655f4b349027077a181413382bd260a33528bac32907ed30f68bc8dd106b60b147a08301187a45d46f8517986b6045c176835f20fe1b0c36483cf0ea238528bac331025a0c041b787df0ee21e4493c9175001e07cc8bbc28d07e545d6096811e987b0cc4096836f0fbe1dc414a8c3d2ed637a400781630f3236d28b7d4a30f0a1dc419982952b1e07cc0c5800b1d3e0584671826701c6431a61ec12d066241cc3ef8771052a5dac005800f0f3236d40b09655197d0d6e93c835b1bc636ac61e835b22ab2f845ef890c987b04f46e88be117be0b148ae8d0b052e30f46f8812522ea0fda61ec3d5065a0ae4507435b86b649e41628c3d1cae3d348aa829507aa457415c8a1307b259328aec13d01d2399eb1e81b49c83308c5144c3d86b60ca41628f4124f20c0409981150f1a1f9c3df83730da2457461e8e411cce0fcc74182c506021cec8b787590e1655f4b3483cf204e397430283bd057a099c9828cc4a2df158c73b4e418da245ba61ec705065230f41968e41027a04948bac6c705e64aea8aec6d1065249e48ba832d07ee45728bad65f1ed90d6e1628f4124f20c041ad914b22a945be09e9165024a0f3ca455165ac7a450c3ac9018a2bb597c7fd51558d62316462d8fb11cae04f4486914f87ee0494363938c86b70b147a0830107aa452c72b914f22aa1b24176835aa2ab04f462d8c59228a3f2a8a7c6b1229e58f41e79151818657528a7d63d0eaa3f2a8a5c133270604528a2c6b1024a4c74179963d13aa1d5a8a0c6350b231a842c8487590ea4ba4a5151378e0e1ff46554c8f8e0a1c0c3aa4b538a4a2d4a4dacc8f136a148429387050e0e2c224dacc8f0e0e58cc3828afa9237246c4da4f4584ea55827a0cf451e82088c10a8f4c9e833d147a082191ee13d1610b822504423d1289acf4f042a3dca761c219044a3b0a893cec7042e3b8288fc361017d443e9ab88d09a9f0c041838d4f04ea53c2508c2f52351261e17e953e92ef28444c383e512ed28461f483e7142143ee2919289185d0da61b48337025e1b6a87bc5c52c0d434670d8e8902fa34b2688d0d1031e05e40c58d10a1a31a940bb81751a312a3e5458a8f02ea05ec6904a8ba1a22a3c54550d19a4e385c0cb8e8ca18f431c0544c459bbe379c6e38c451bad38a60c48c288bff1d1c34f86bd0bfe1c742fe85390e7d17fe3a386bd0d3e1c0c71481430e3a1c842fe85ff0e8206d4a29868ea1973ff467b846f202538a63a3919a99a73e3c67b8d911fe238a47574b0b843a088478b464b8c96334c58548438a421524421884110764334b2d86daa193144494550c5882600ba860c62d047e1bec22c86512182213c4198897229219b493e50c18cee19ac9f7481b8c8a116428984951036587a222c5dd088a42549ff48918d262242541ca8309fd165e20b85969187111c255403980720e3a16fc5270c9a18ac1d9824105be))) (q (q (ReplayFast.packedGroup 6 0x196c3ac4355ac7a097c0998301022a1e343f380070236088c49283cf06aa05ac2d580e306e6332c36887588b570c043588133022a1e343f385ab0602088c3f2813322961f8c19494351c711f960998301022a1e343f382230fbb1d6436883728b57088c9ad86f50eb23c0436a837286ab45840799721096901ce07b807284bf097c3ee83cf06aa2464703435586aa097c2d547dd86aa097c08d86b120fe1a242d58e011bce381c3698cb904ce1f463bf87590eae55f4b3486f70d56277c4f285112d051b4e436925a8cb755f4b3486f729e516ae3588c4901ee12a21aac25f000e37146dd8925079e1d543ac86bd0d621dfa136c2f30d6212ec0668481298a2ee212fc00702360c0429f825f044e36f470485631bfd097e111843d0daa442a113c2270abe158470342279b7615746e24151829e3bd2039c4ab11861f4201cc43d283d001e08d82230cb649e418080e5026e089c1d683cf0796001c019811522961e343bb87e70f4a0dcc0d286d30b9a1da448789472a3a234a003c0390236089c93c8007079e067c358816b12321f7c70340398602046c11180e5044e49e40038151079e04dc0b28039006604548a587e30f1a1ddc19487e706e61b442e687590ed2338c6638e7d128e145c9b94039844e046c93c8007079e00e4020891904d900e6358822702ca0c0408d822301ca49e40038151079e04dc3ee81a500e600e40c0817d02fe097c13687590eaa1cdc39e86f51c06342407684f5095109b670394df1a19097e6f694df1a0900e66d38dad0072150c3aa873d1b5101ce0b283cf04460c04671832906de1f9448c85ab087a10dc6fe84c51c1100e66d28da30306537c67e400787960f3c1d6813701ca067c111865b060214fc78783210b8a1b4c2e687a50f4e1ea4a2187ad007205ac053825f00e6001c0e9425f84da1db4487894704be234a136c90b1286233c12fc713048209b201cc1370a7e0c843d291570f52039478785cd0daa088cb5983ad0292059419c8c31187a000c487894704be02ac17580388673330465c855d1975089e09b80e50236088c180907f063a089c021833906aa1f8e08a8b990f1a1734a4647dd826e088c3d387a90fc60dcc36885cd0eb216ae6188cc086ab0d5483f82ed01ca067c1119279060224947008e0702a2150c5188e0286ab41fc072822300860bb409b819f029e24946fc8ded086e05fc19788fd22290ce61768689026e067c180853f1e1e053c2de85cd22ce24cc2d5909d0b61089e0cf816d20fe0bb434482e5291604dc072819f0236088c93c830102920d54019811522961e2c3c687770fce1e941b981af034a17142de86b70b9a14fcbb89113008e0104113892f07aa0ce43ee87a1033a150c0a78e6e925f01044878935125e2a1c1ec86530b5646f468c8c1d1cc130f6018813701ca088c78783210b9a1e948b39157000602a21aac11b2c7a03940cf8223060205441aa8da5124b1ac40b987dfa2c212ea1aac19f0d6205cc92d84bb09824584195ce010a86380a0a8c13712523c3c49285cd22cd046e08d81510fbe3b840728de302620c0408a87770f4a06bc0d2832b0a7e0f3c93c86b1187a3a7c0bc817b1f623f1c62c835509821bd43ac8fca98b30fdc39e8fca987b316c62c890d19c51f7e61e812d044205441e583cf023649e4180963d0fbe370ca51878d0fce0dcc36887591e151f7e096822101ca1f7c19496b30bc6452c6da81651c1a35bc65f47df81ca04b411087df19aa452c07f832f066251cc0ba817d1d263aa469a82b307e53356072812d044236d40ba81a50f4e1f8c1b986d119a91f7e072812d04421f7ca5180ff0f1a51cc3f3817d06e61b443ac8d9d29be40623efc165025a383465f8d6f19d61f7a6b7c0e50a8638547028e110eaa537c39e8d0b1be202240be82992ebd33ae0968221157a2a6c19082eb065e1e9c9438df1075a05240b28cbf19d64edc8d58dcb0c3e1a4c132920513b533ae14682b31a1605f433a4c3d844205441e7811b060258f461e813322960454194878d0eee1f9c3d283730da21d6478583cf0da21d6435880e5034a3a0c6718eb302f6408426084b699c750d492d4c3d82a258f461e4cd58eb2385261ec3cf1c2a2466061875882a3046c180907f29160bb40a88ee11bc6039409881150eee1e940d282270657395c0ba817d1d3e35bca6f8fbc82a3046c180815106561f7c29f891897bf03942f147df825a08843ef914b29460cc43bb8ec70f4a0c8248cc2210d620c040b984bb22c238148a583311ec11f7e1108dd11b860cc4b9a432b82360cac0b647d1889a12e23ccc32d22951dfe27386f48657046c195817286b7057c1f9809b01420af2195c30102360cac09981150eee1e9483f82ed0d62496c25d943506b50ee63ac8757294a409a1adce3701ca06bc73b853f22c1053e027814e865741fc176948b1b56089e8b1925a82a3046c83f82ed0d120c74026909d20ca16ac0a7c17302da1ac404a84bb08022f0a08dc30106b6013408d8de3029e059c0b18ce31d3e3f0c07181010116044c3c5877b283a51fca2a826508d23ed47908fbd01ee111c04281b10955053e6f1804d20fe0c747d482ed044e30f46158e5719c6099c07190c70112022c6b794af1d3d046e1ad83010772053c19482ed064641fc0de82270796059c0b181e7237a04b402182212296) (ReplayFast.packedGroup 6 0x4d4a003c00304160b1400348af81be350a038c0b11785001e92d934926a6001c9e786b12cda01c4821868905e212ec3ca841702da025401780692b4253345db486185e602d45dc44c38bca5bec042420b8006082c92d86e7069758f41de432189065102105c003000e0c7202dc6e70eb1001e358925b09761b9c99c4003858a0c04001834b0642130c757805b1c0e33dc08080e302261e2c3bd8007283a0c64b8a405b86960c842618eaf0006016c0a1830102ce03bc43082231c0e00cc08081130f161ec41058e790252496c4578231088640143f280df1b2201244a284ef287522be7ef8e070d6222bc79d420b8602130c1a58e0706423abc08081130f161ec402d816701de000c025925b041608c4615420b9fbe381cb36820b1e7522be131942318922eb47b1420b85e2098ca11820b1ec521861a590190987130c02d8003064205c41e787948987016c00186b102ce03bc261925a8fbf1ac46414795a4b61bac3b944c38dd615843ac84bb1892196a21fc04f087e0212190c00300b6050c1a5816302c2033419090190446381c67b8c9b1fbe038c13384c31cf22e648638431086e171c0449005289236440278f3b01d208c404244c3820e2434092432180b605840b1800302860d2c19084c30f2a496c3758561123e1d5cabe96690fbe036483347df8dee088c3ef89e70b8e17142db8b9913ea27fc6618e7308de56f43438e6a8fbf088c5b487df21022e6441885cd0b7e2c8a3efccc304ce396a3cac4c300b6000c0b081630696379c7008cb904ce496c3758561123e1d5cabe96690dee279c2e285b713ea27fc23795bd0d0e37d2261c05b00060d2c26143218642030c3818772898738140b0816302861ac41808c9319ea3f7419080e304ce39dca5190c70f16002c04487b110c2363c79c804901d208c4624808486430334486914480b70d2c02d8eff24b60c0419090191c0e404c3ef8543200a12f480b43219dfe0c8470343bd879e1d621a4cd111a5e053e0be8e1c80b7016c92d8003029e05b202dc05b24b6000c0b9814f879e58f448f405ba4b6000c375834b0d620594066805b182258f40a786b11891053e48684bb0eb2556432d411f846259b202dc16524b6000c1a58301115e016c1a481310fbe04543c28791077a03fc43a817d023e0ca40a782312ea5053eb36814f262a361a1dec0cd17de39b40a784c325750d2607281650602379c6d2812b2c7a0d24b368dc713f21a240a782630f521fdc1de81a50e1605fc26b87550e7a37b21a4c12b17b6039437583491b9e1e546f68a310ead0d26066831b06921b2c8324a31819a1cdc18d49f9acda371c0a789091bf1016e07281650696000c18084c100b604c43ef8115098a1ddc7ff90010f4a150c0d7405baaba130411180cd0602379c7008bdb1c0637b42a1818700b61e943d684c7188e0c6c2e28dc704c60752457c0cd012a496c00186eb060222bc4fc8759191e55f4b3480bf121a55624fcc53f064122be1a58e048fbf00cc11180e50262491a1a5c7e306951b8e35887de8b57458425a434b800616ac189831907960f3c162963d09424d54234925b089a051c00a84a901b203cc0b5891f06961b8c4578e391d7e332c4698d4a915f247c0668301026204543c28791115e030c261955925760ca49a38bf8915f0c0409881150f16247c06c80cd115e030caac8cad121922be019822300a21f948898f3319de171ca2446e3923e1ac445786e31b890d2e0a386b1019a0b14aae84c113f2518c1a3834b05721a3cb9791370fb922be06680c309861d645f2868e8dc7036435880cd1462088c37187592ab22f9448646e38dd61b8c6d68dfd17ca4d1409588af1bed28c65f09083126927e60618380926b383465f8dfb1b96342c70882650926150c4fc49338262563408a492f886e2e62494d45902bd24964f382c7143d247e375875891fb3a0c0be8d9c91a7022486348cf830a05f473f48c3830a05f46d4479582fe1e522d5c7e30b5521b670a88751d051f4649b85bd12811af6a2c949e8b5758f4492411b826231e4b8e400380060c04066963d0b563efc62b8ddf10da046c1e7816702c61d543ac8cdf1d361af407181010116044c3c5877b015209948438f1a823716ac001811b1f4658f47df886d1186337c13386b120fe1a243e88fb891871ac462484bb01de196c48c486d8236000c2d58ddf00663efcb1e822306023b6c8d88131022a1e2c3f28fb706aa053c83f47e5808e30222d5c5ab0fc703dcb1e972124b51f764f282c7143916aeb1e8003060216ac7718de51f8a1f747e0844d1bca0c047718131022a1ddc3d280e51f8a0c840d285431f924d840b584c129be2dac72c47dd8a8e0c822d5d63d124a0d561e78918864304c408a90910641097e07f878682a304c45f3400799ee3f7c48f8eae8007496c1aa963d000e097c0998301022a1e343f3878b0ef6046c11183730da2173443681510eb2404c67b80e31862000c49489470a2e02aa0a8c30106e61b44b3483cf204e1bdc83f831d0bfa0544344968e86ab58f400380f72e4258f400380f72c3612d20a8d63f06e5001e12f8133060204543c687e7000e046c111963d06aa3bfc0a885ab02e5054677f8133060204543c687e70eee00cc11181510b570f3c3ee415184461ac4180907f02a212ec6248047086e0dcc3b486d101b2)) (q (ReplayFast.packedGroup 6 0xc6ed468d89823b5c6ed8f9b1f3e150c34649b5936a3b3219cc3391a862fbc461ce31032e3bea19cc131022a1e143be8b8d0672032233acdbb1186341c5ec8cb91c02380c2a1867498a725640b98c3fac7a0d524dac131022a1ddc3d289b5189a30fc4624c4d82fa06046b248c59a2a23147254c3f9c92150c7254c2d813601241e086b1019a4cfc60cc15f17eb2fd42844c099b2205f473c4bf99a862fbc71881972d692fbe6648e3112064d042484be586722e3668e8d8b28ce363219cc1851719089e26c822717b20ce4461c8c319fa060468443398a7e069c3d1877d17ca341c044833897cb03246834bd9826e04ac6d04ba99bb61a3676b8d671f3e06143464959800606a492d963d12b21abc3718f8e92b30d544ac4b739f122dae2a18f8a92b303344ac9753191e24325b4ca8f1a5125660b6809512b12d6606e8d9096174bec6b14a778b7a2dca4dac13118f206924acc6b1063a41fc17884bb03ce46f420b8c09176d15de2bb8f16921308bc11a8322823f047c83f48cda0265c3c77f468d82620454848868c800f111c003482f8f6e3bb2407cd131a46242468d4773929605f472246bd8c3e198c438903f0ec6464cb7489e70d262564569468d834e038406e8cae841737346e98dd5041629da333ced51bb2046c66d46659a2234a22f4c99d0b8a265a0d4c0c3035115dea198f46870306c40d98084835306a41e5925b17de4d240a3823917b24a5a0eac6670bd219920d4c1a905ba075411c80cd0006496c9a49353028e4f3c1c088e10aee1d4462645d5adf6194c5b4802e83ab06a416e81d52c7a2fbc1e7875900064d547c743f58c3e1a4cbb2420b9b9a0a7468141d58d6212ec99c832305e20bb462481a917de0f3c93c80030bca081cb1e875906460bb416e830103aa0fd47b98ddb1e8e3dfc585879883ab0bb485741a9a4b6114414686b1019a0c0425d9339035208e4a8c91e5028e15f49e7859b070223842bb82050ea230fc3d58c2c83531ac425d933924b6000c18e820b079e06a40a2877303aa01ec733444b9bb63a5c727880f1f3d075600d88ab298e3e3a0d4c6b109764ce419182ed063a0f3c105927924b611440ea807f045a08dc0d490750895169629f8d671dae376c47f8e9688971a2434583cf0d6212ec06689ff0b4a2daa0ead33906461a2c105925b08a203342f385e50b0e195462b882e80e72b7c28a8afc800f03cc35e400380e6000c00386ed24b501c622584010d0e17542174007800601cc11c807102862f6403980710286000c11c80072b720b14358925b09764d249a99339083a1a34b3688cd079649548d58c3d0aee2e7c3838ba9194a06cc4f887dc80e3000c0398239058a496c9a49353028e0754189831520861ac425d8173082e01c20eac00324b601cc9a4857d028e4d4c4da8239000e56e4358830109764ce420e966d07960e048d585770e0e2f9460c8c2d194a04c410d81150f161ec40ea82c716b2145450d40718d122fe4034807097f3112c88c94592b42533405f4bd985da0e024dac00300e608e492d84512dd64d2435884bb0b0e1a341898c5702e51a36001807326a619540a384510472001c162868d070215dc81282050c2a1c1c15e8e192c7a12f44da89ad19552da604c882fa98a05aa039c073000e466a309c6010c2612321add1930d324bfa039c6b117f20d6c25d925b028a0f2c1d6800324f2001cadc933906460bb4039963d105e06d41f9913d0b2920be8d5861f2e5e316c32186930d66308c90b40738d622fe41ad84bb00064ce4191868905ca058c92d814502ce0f2c2289279000e56e416283010416009c00d82552c7a2da403981b50b2a03a432a80a5057e2f641ea9713105d2da6904949b0bcd0d6e003919b06b51a363588c5320d617921adcbf9000e56e41e5835b23560eb400192790d620c0425d840926720c8c176868d2c7a1f741f9913d0bba40d482195eb26aa2da48308b5913e127e65ac89de8dd30b1c512468da3565cbc1fa8c2318b63ecc6f98693044253ec8a545e19b7636940be8d068b4b0bcc37485e102d6006c12a809b04da0af407d8f3086b7001c8cd8bf90006496c2288007058a27e417682f30d1a1a2c1e592792b721ac425d820b004e06a483a835b16d6531462c816a86b7482405a85e702d608b40ad835a83531ac425d868d0796324c5b585a502d6315c04981a88b4b026c7ab85a50571324e90480b50bba05ac32a8f5693f3000c35889f90645316eba68b2f13d62b1483c8aa08bc348242f08bb884174ce4105832298b3303404c8c0980d22f0a374d20910c217860368c090bc1082e10585dd0dd240d2105c6550415315e344868b0bce179420b8655181202645e14bf9800e466c5fc4c3d91be0b1c46a4c2b810a00842f548d39bbe337c6b588d31ca530461fb92a498131954ad04bf980062fbe18e86b113f12f9e0c4887497c33abc77f81751cf127e699c84ba905f0eb44f2882f12e6276c93089e28dd301b420b8bc284171a2422595a11786100420b92010b65001e00186b104161ba44fc80030416001c92d934917b61bdc48f4bdb8ac205ca5b5c5870c792da68d5861f0e2e225c40b8b6913be52fc4f14b69858e2d64a5f8a1a86e704cc9c08372946333fc6d7817d1b3d27fe12a91ad0579001e00186b104161ba400389f9879e0c4c3a8925b20d6) (q (ReplayFast.packedGroup 6 0x25e04b87588ccb21d42f18db08133138c04c465b860e452a1c9c7050e6e0e4c34744458e66194c39c844509ad0abe77a8e311b7624bc77e409989ce000c32d946109ce196c8b087592cd24c142588449013201ec2ca85e70d8e1bdc0b286650b4e135c39e8e311b760abc43a46658ca61b1c2d984bd0bab2a2c71888751b75026699c80cd08921c1405f8bb729e6009c01280230e36175404c95330e761ce41ac90952109196e27387592cd24c148b084b10892000c32d8097acd24dec5db94f3012e1c6c85b94311881196e066807b13aa196c3439215216d196e36384d70e7a38c46dd8d43105e21d204bc0cd0e0a02fc5db909329e6008c04b83c90e3642dc30c94050e661cec1ac945b0d1d06a610884c3035118f63ac9669260a551458545cf82622f62039c073162517261cb83d28af75314017437399ce07ac2bd868e86e304dc2e4822101ca0dcc1828e5b1fb2528ca33878d1fb61f9c39e8371065e3f322e4cf8d1eea089418283728aef08742bb45a596aa057a2cbca5b0b6e29622bbc30706e5157605e847f090e0b7432b84f58e0a1a3c87e8619053e071cb7f4229809a08a4042423b860a0c1c71d41a9842206a411d444b84f20b7435783d30cae08a412983ef0585100e6b38e970312393a1deced71ace05f472743559dae05d4727434b92ba3604779817d1cd10d2606d8d90867300cca0c4039844a00e2192ca7716210abe1a48d11105e349a136c133026204a4715423b9d86449a113c6650e7a2da2107c5cf0b9217045bd41e199ee5ddc6c841dd809240ea0d9d459017d06a6026808481373444868818302fe343a001c1dd0fc6496c0ee8003041e15847c781dd041e1554278856109de06cc0a281a9013613341e581e1044e2ed4a2e945905c205c4010823b2a9a1fd480b423b8d6249e40af92432c95083e107826d2ede0772113c3cb017a09d4113420f813659a448c41dd81360f2c0b980bd0172496c0ee844d09490776b1e809b079605cc05c80bd0352133400181dd041e089c13a826c844f1ac418e81470976312411341dd817202f41e596690d621d6448f84f509ee0c740ee8c2a844f5324042411da03210dc8024113831a0c9204dc09b0fc6496c0898227013604748fc800304762f6c7c7423b8006026c08e91f904763e3a136c0031f1d08ee08e80cd191e09b4113811d047509b6486975284770c7483f82f103ce4f3c48c4227ac7a026c08e91f900060d547c740cb9ace032c66e420f9f1e0786117823506390476b1e811c823f064480b411d80fe01ec0da809a8227026c3f18113023a496c04d81b123f203bc0b080030ac2155427780850096112a08ec6d30135044e04d80ef02c2059c00186b10602020c036811f10c212eca79865b0afa078418e822b046a1e547578ddb0202044c3c587b10aed026e08e816b044e537c0d48959023a05cc1e7822702d6026c136925b0006083c7c782a109e214fc0b9816b18320f3c18085530ea2375c11d87371d9a24cc7bc818702fe392a150cecd01c2336211dc7051859083e0d48959023a05cc1e7822702d6026c136925b00063e3c1e7826d00da1ac40668755123e323c1de82f305da0bc418b8bb9178612ec11d85970806100431e95bd041e195c157426d80da1ac406682dd045e242434582f317722f0c25d8597080618f4150422792b2089cb1e9354844f047492d822704da58f40b9800306020d54346426d823a089c0b9895924b606a411a89090d120d2c62b4227823a256492d80030602089c19c826d26aa14fc2a88ba884db496c4ac811d044e0ce40b5814902e60f041e783ad00f601b404181a900061ac416e823512121a2c34486f126aa154425291bd04da18fc15588670d7a267a19cc55d26a9089e08e800318b6256492d800306021b8c29f8553044e08d45858dd71d9a04c44998115189a1ddc3d288c4844f496c3718553023a000c19c8ff51bae089c14682dc8673496c371855300060c0419c8b0b13690ce608e817324b61b8c2a983c102d62564036830105ba2424146868905e62fd40af8087067216945fc46e3823a316236ec82f1a85164e2d285931991169607080dd1961164e06d8d42823b4c5408e451989f614621dec6b1077a323c36e868e823b25645f781650106496c001811d11d2164c2d2895917de047437188e9800630fc7c745938aba4d8208ec95924b6242417982ed22c60472008c437002104764ac808324b61ac403d806d12121a24518822910c202fc04b82dd035208bc25d94f30b2617f41618bef02ca0bb4146823507820c0463c811d0aa214fc5f38dc517b2341c4748db297cf3bfc5f38e7902fa05d46974be7926603746ac8d6b17d63472255ce8f1a96062471c411d8956381c5f38131022a1e143c88e7901fe21d40be811d1a6d31e639f83f697cf3a3c6a58be71c7128c64ac8c3f17dd1dfe5478a3086971ac43bf834a97df01ec036811f10c22eda4acc00312b205acb1e8bef18b2537ca978f8e9833026c02483c1020e13042638c1898b30d540b94c539f1a1f947c24bef92b2000c6298bef18b2316e7c78e071dfe0b741468301181204c408a87850efa3c2262ccbef18a6256462b925a8d871b0c6484c5782d60334a1a8c9b12192fbe629963d12b2550c0018bef1dae000c1808131022a1e2c3bd8d6719ba526423484a097df) (ReplayFast.packedGroup 6 0x440b9434d91a6099478d41b7802206dc2a984e70e6a1ce43ac871b07920d3214fc29f168e2c6a1a6c6a90e0a03340b5933f298a14ec0af41b7836e0d3422246658b9e060c0c28fec888b000c2738665028e5d3ca0894130d922eb42ae8362869b000c27381b7002219941bd956b0e0a138c001814722360deca09891f0d5259a4a329721181e0d3422287dc8ccb1c1425880cd2e9e519404c45d7819a513490842a181ca0a8227ac5d7054106de27181b688cf1754233420f841e13d43b641b7887e1aa425d81b70131178e3338f711e2a0c1c6ec45e1806600d40188cb68baf038c66445d5804e559a2e7cd8b0a8636322e3c2dd0cae492a2dfd0150a8640420dbc011087e06dc1e481728b3325d416389728aeb14444fc448981da5c821a6c48b172e2dcc56f41c5906241ac0e2834d05fd06de21f86a90e6e1cec0db801102e61c6c25d816b019a1c14a62933f0892057c1ebd3b30a1106de0db809907ad10fe273875887af1ab42cc85fd249506de27187370d5a15d400884e70e0a000c0db8759037618c42cc934502d60d340e29284839f1ab485b86312a66169c26b41b78d5a139c0db96e50b3106de274873b0aea00440b5870509ce05cc3ac8631298a42dcb348737268a042c1cf82e5082e0f54821857d0006258426b8bcb005e06dc84a859b0bae10fc25080d923a60a342e78489039e0f5c5ca85bf1b4a060470145bf8b8e06045cc904f264a3cda1ebcf8b0302391a0e7c3d70b7e332476d8ebb1c6236ec096944904ca0c1c0e745bf9d9236dc75a85bf1d81122606c84a10b3603ac33a8489171a05f42e345cf92e625f44ce898b130a4eec0f787ec8b8f394c71e8e3f0b7f0c1c3d545798af2271c2de89c489eb171c2e685bf16f50cb61968fad1cc20cc47aa432d89ea394c1968e3e89eb0cbc1998f4a8353269427a89b68137026c0d445798b8a27222aec68509751416014815e89eb14544e040f18bc212240788be48913230c6a14487889a4d8223fc5110a2e26ea222cc890a8632321cec60509110dc609581371ca50abe2bc9188853f1714a07427195422a744ec90f7152109b62738a7c816302c40ba817b1ce90046271801084b726544b98975058e2dca008c4e70eb20044b3e420b9a3a1edc73041c789c61d62058ceab0302387204bc4931f6d0046058873d012e104c05a80bb0892139c001826d262a025c05e80b5019a1c1405887392aa212c439a868f038e154c273875929d20f2412d81650e7a004404d85cf051a107420980b50906112425e94d1053e0ae4026802f01fa1114138820a853f112420e80bd09061c1406684b10d1e000c67384bd29a213a42e780bb0452157407e829f041621d408787850f161df440787431c390a7e14f897c81e3039458540b1812e104c05a80bb0962112427380030162051c1b880cd0e0a1cdc078868e8163138c058429f81ba341c6a78d6a8163004404b8413016a02f425884e700061d64a748165079202c2105c5e91c0902c624180cd0e0a1b1c4ea809912c21cec5e595511eba071c14f82b1005e03f40588a8f16d21dfc0728b8d02fa061471040b18b9e02c4072827104163692138c0e528e9004638280cd096209c439a868f012e1ce4aa881c70e7a154c209848708fe02d424180bb017a107422484e700061d64a7481650792096c008826d828e0dc2008c73d00224c540d4c6a51a22349c0ca8e168023033425887350e72112427481a9097a4c54a6882af051a08a427a80fd1b7609b443a810f1c6e38bc71380110f090dc61bd8383175a1b241b1806d17950abe11382ae84e3025c20980b5090602f406684b10e0a000c36389d5013225845e5873b2aa20e740e38f5d005e0ac408585d4844f22bc585409789c6025a090c17502fe060475340f186760dea058cb0b0d19025e27396e3012d0266363934314dd025e06684b109ce025c4ea80b100d201ec078930522c20264224870509b2000c3ac9413024216542f38653082e161c37b81bb179605941b8960529fe18640e3802f01fa089c2828d1121a2060c68742278b9e089c1384371819a12c44ea8bcb0ca6173c36382c509b21cf41f9850b09ae169c15e81c7005e03f41b88505151e3872282c7590e1626744c28c17131e264c4be89910d6e14441b3884286e309c40ba818119ad09c6072820baeba501a090c7590006485436382c5260a458420480cd216e107c343944d240600ac26b94ad0e7a04840b2815f204e5c448158055146624946228a4b15422c8c4ce8a2506e23d22090c5cf01ca05b41e48d830652141414681211a3a19942f4975f0122388a04bc4b10892139c0018271012d04862f1820b025604840d246659a22060c868422782ea082e0bf90d081e34c148b084b10892139c105827100f603c42f3822702ca1bdc02d4227844e11166eb88751c8d09c606684490e0a53cc2c384451819082e98291610132139c001868b01e209c433284e70d8e01ec22480030eb2504c1dc90270dee12f402a92030a0a08341058d630ee621d435746658d8e1cf426b86870dee1d62138c0cd0962139c00180990d16275405880f101b24c148b0870502ca089c346873d0e7212f429d94ff2b7a059405880f101b201ec3ac83c90e36186413881c704b642dc8ef83290cca1abe2f48e4c8d1b2dcc6eb8e95020250b2345c4b10892)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc72233d3150135028e0518466846f06046cc41dd846e077226bd51f244e17aa246d41311c2556221fc60324c90ee62fe95fe869b17142de8b42814b1a6c52f409f813e035a04cc2412829010637489ea8023000c008856100821bac4ab404189ca139c02080a5002215840a28098865b1ab4b6c802e84e35174494425b8d5a4dda04cc0cd0d8e000c0da90bf0eb201ec07b80e901de1aa4b3486f72a02409caee817113aa12ec2f381ed0d0e107c26b95bd0baa1cf481580550131073e1da89de8193195c8ef40999e820cb404c80c882a3144458340cf94d629942898a6680b70fb49724041802205142b081b501d203dc03d807d217e058c0b380a5033e136400180410b6a1b9c02d85e50bce1aa4b3483c90d8e166c329950709763e0420b80cf02a2274c5298a5114ae25f43118529052221142a74151828a06d435484bb08121b1c07b90bf033e13642f08151051a0d340e7851f0a76096c1b38b11160a27ac57b8ae70a22188c612425b952a2a6c54b8a990c42144461241cf8a16073c12d836704e10d3607480f701b20d34831427196222c144ce85250f79096e4c28a9b152e14a4670415187e61f740a89342819f12ec2048069019a1c141948bd7019e096c8c383b884b717843ee81510a16338460a971682a327e4310851f0a76153cb8b884515b61444ada40cf87e2033a020c011028a15840da80f701b201ec03e80cd217e059c1d680a50e0a000c21f804109ce1b1c3ac86a90e360f244ea84bb242a102485b82af2b6e4d64246845302a2297c5298a590c8a292a0a8c6c702a2178412d8659044656f425e874507aa5a0c2f482710aee0d9c2e68e531732377a2bbcb1b158a27ac2b681c582962d7a020c43f002205142b081b501ee01ec06690bf02c6000c19484e711e21d6435483c913aa485485b80412b7a071425e934289eb333c797443f80221584b34843e884b2ebc90f440794860ed44ec43b99bae3a546b18e291c8d0e4e301959e855f0abc20f43738c3e187458e432b958216dc55f426d94320b1c4f0425b853e0542052c4c101490326064868d1c0a3ef4a2b8fdc8193375c7ba8f6f060a452a052c0110ac202942ff8918814b00440a28561036a01ec03e8705098a1d6435484c7019202949a185e481934e4c0669345097502960da80f701d256f43ac96690d5203bc03d90bf00961c14001874507721834305860702c6029484289d509760ca45eb9215082e010614f80c88023004426084e30082004427a84c50e0a12c406693352109089e203802e80830044260804081933ce47028fbd1f1a3ab410d8c34816f144c28b8b3a80830044020866709c609b2020c0b72686010437380f08083138c13684e3016e00440258705000612c406689192cd2131426389d5280a48542e39085271a0dcc0e0807b04224d54ab58417005e0354064804104b619943ee86748193025402080c90cca1af43ee8f8a819301042c985991bae2dcc0988033285a069c00487a30f4e1ea43be8c530192363c6b58faf1b0d0326064829705323d52020c0411b763bf482d8edb1dea350c37182271d8a00cc09984370b3a1092107c18502ee3aaa0e3d71b21224cba04cc6d30132379c1838f2682a33ef479c83071c09046e1838fb8816f138c05b858d14f902de2c68011000611243339343038e59a43a485c7098e1d141dc8657041e17942ca85dd1d0a08441169043016e05ac98a811b02a21f742bb85cf14a62814063897c82a318f40a8411b8bc21f7434585cf0656413c0c28598816f000c0b291c9054202dc0a887dd0aee0e4c2e7832b0236294c0638a048aef36ec7628edb0f323bb205bc2a10bc21f7434583930b9e0224195904f030a02da107c3c90282112426387450cae12c43829605098a59a42e39343216e083c0b58487053e3e343ee85bf1df9083e31f860b0bfa1024066938d000605942ea841f08d2235c49c80d92112057c0208087041e0a7c3b685e30ee63b52107c743041e1abc3b987dd2e2e249449a852514963cf42bb8fc68ee73df40c38f9c8edb24945258a5e8e870a7c2f189250c3a292c34e8c67164502de82781310a8602dcbaf468b8d1636ea371cefb1a86124c77a46d381320c141818dc6838f16340e346bd830e06146bd45e19bae3dbc1838f10836f187c9f381b6841f178419285790d5e06841078779015632f40c3854316cd1abe6dc8dc10336340469c46a596fe2e0c5be468d8d1a0b1c4f385c513ad1a3650385c514151a2e76d83071d7519d67bc8ecd02f23a520a8cf891bae3b345b581508ccf033425887050e6e4e341a791628b1b1d1c2788918836f1a6cb7440999e36377c1848fa28083011c02280411aad004600184e7036e00440a3823107050046001870509ce00440db80990aa61cf439a858d14f9141601285048b1b12c4066817302d61a3c99f839928b60d64b719404872733c42a18cf28133138c04c427f84e60b72078c451221902662738a7d013200440b58173019a12c422481b70e0a000c39d873707264d140788ce707ae09fc93740f1836e000c00881730cce05ac06684b10e0a1cdc99f934503821cec224841d082e1634a62802f009201a445b84a501e1199e066870520ee09cc11780eb280a079416e921504a2195c9a28737058513d6b3e891e85430a8427a444582fe05f46bd41b7836e) (ReplayFast.packedGroup 6 0x28605a84e7015e13040a080cb098a131c0258a2d023a000c08f8163020e451c0e380a102ba14245e283d30c160e4c10180f08143139451680a10bce177403d822d0b6617f430691c9202606a407d85c910cd02863569719097659dc0af83d30b0e028407d41c78e0646ec3549139211240b42ee411f89ce02bc26081410196000c08e80b5098a28b4285816b2652570c03d8595257248848dd86ad0976047c09290252e320fe480988fd134a06a208fc4c700520424478938d0efa1c24304820718220f4a08ec0b509ce02bc26080cb009628b480990170176058c0838eff0a86047400184e5244605740ad850907a61b9ca2690cb15bd047680984c1202e150c58889ad244226fc2de9018817728b406580af0982405c80980b50a163abc05d9329023a047c0d4411d815e13040658a2d2026405c28580bb2652050400184c70e061aa41e483d1069e15d47c740bb9d5e13ec77f8a312efd02d605780cb098a28b408e81670982489c5168165017602d406984aa823b45fc0a084c1098e012c245861309624d149c68987024a2434489842507a5032e250844d26c2139c2d880af145a130449a8003023a041c49980cb274a12240e3839710cd032e05784c5145a130449a811d020e24cc263800308d2122406581c70e120f141cb83990736181c15f8598838f0f4c282815f069a01d208ed3a502d502be05781632652089c51685ea815f02bc11384e7145a199c08e82a102ca1a2c7c79315038d0a860018a2d02d6404c51689d90c220a844ec8e791f1e3efc67b8eff1c0e05fc11088c301fe528c9b58ff1097a1e2c1cb86650f620f4c99c825d1e764cc49c746118542263c77f90cb2672246208ec227145a39e430884e7044e000c5168e7900863bfc80982a11c0e03fca5194670f0a405c3c884bd13be0474194966106f63e3c1108fbe8ccf02bc1138a2d0cce0594484904b17c224a4255466785421aa42728eff202646ec1e783c90e0639e470384bb2946519c3c290170f2212fc4ef8329055d02be1138a2d015e4ca40b185eb8bd623a2057c227145a45fc73c8003015e18460b28be110ea381a057ceff202611a4150848b19ee22bc2588eaf1c0e528ca33878b202e1dec25f80af119e09741e94227a74a128427382270b63541c5194227947605942738a39089a28b4a838003095212243088069244e49040ad815710da12fc25e83d3044e28fc2d881bd0ccd18460019507147605942738a39145a4d54244886d0dc60d2c1cb850507a60a7c0f4863b0d962314258861090db17a44364a3f853e1b8a51dc44d26c205aa51cca2d22fd28ce9aa92b894633bfc7578be102f6130480b4a2d89ce234a505cbcb06b90d3e9c6834f0249259e3218966940f09445ee435b8c4a0d6a4c3c2f5130d211e2898846893714bc24d49f18c3e55fa46ec21d11b9277e094934680b71b2402d49d98dda51824ebc2331e59272610994e4938b13ac5f9482f827a42fa2edc5db105d27062cd9704927b3d7c49e49b78d4e497a280c5250a0113ce34b84f2936b1904b8549ab8d962f320ebc63b03ad26967bf8e9703263e7a4a5cd61129634540bf8d3a830306040c28d1e934705ec0c28d308957404c77f90171d5e12ac2a1946c92c3246c3fec9ad0ffa2d4a48dc9950ffa246a4aed3e32639184603a828502be185499f460f8c22183c1ee8ac892b33decab48eca9253147c4944935a2fe1282499d227094124a6703901710ea130473c491fa2fe242248cce071f7e3cec313971a92130f4498248fd8aee097466948e99c0e21d473c48d78d265ba2065cf9f26ca032a469c0110ead233e384928c918b18ec1c9848e9187405c70394671cf115d61e9913922fe01542ba48af88d233dc5448e0690c34ec42c147e3809e33121a6d355094246f40f442b7869a1f8a158c0cd056e0ac4aa8477da68a18242d941df83be096a16cd51107f503ee07d877c85af0b6416b8084863b08bc18e4843993e4692417c1df1555203e019909a8feb4e5c331431d863a07b22dfc7f50b7e05ec0c08e1e8feb3a2c719818d1e051f9e07691ee8fc72a045a247bd8352404a3dbca1b0a2a289a3d4c45121551e66b839016815703840554237846e35223cacccd11191dfe6c78e7703123ab209bc131026e3792332d0cb1f7e381c8028ffd02664dfa08fc11f1b21181e30393450cc91df69b880848ee71134245476dadb63baa3a1c9f113d915e680c868d0af11ba614f90188dcf096c0ec832c8dc723f478546d381ba038465946bd8a2e144451d468f947e28e428a8a2c82a30544574468d98123bfa2e7cd9119ee02242e740c9a27a21fc064468ba62a11fa33ac63b050d199e31d824b050919962fe9646829f19940bb814e8ccb34bc0ba8d1c8b8f171c70e8d2f032a3a922e3c6650b8e3472332c18f0312398232cc9e5076a295a31ec69f0e4117ae6c88eaf031239e20e3cd911c0e3bfc75780df038d12ae77f8eaf02ee364223fc4ab08fe34dc0be8e248bc71a3c37883132331046e79a811b1c011786119921488ff05dc0ba8d24835306a423f89ab0a26268a2bac7dd0aea5c5a2e7ce791c0e431c67b435586aa3a5a2e3c18b1af516fe75881751cf50c5e18b92148b1b38cc0ca8d448aef1f748d585132e2d08de46782371a45025604a80be863b0c7483f4227975e4314113431d992e)) (q (ReplayFast.packedGroup 6 0x28561f083e9142928c634d869914d11e7ebad91e48d6b14c4347459f8d6a16f43cf859e909321244b8c6b512e10606298818093134fb4b5549718c82583a2e4c22312e115d606685748333033417786df249904862c985c90332048470d45d5931a0f6c4c44193830e0662065c0cb0baa064c0c3819b1a4d175606585d51d1a063c6a340cb946228cc0658e88946705ec0c28d2c946317547784a2f87ce283a13fc64f04fd15ee26c857a8c0f052430344258d0a10922e4c17b0b911b8e05386e28d1f145485d91050cd2115c339921909fd0da635b83688b4b0bcc5dc42d785ae1a3a085c10b0b490b7e28b82de8fd318b43f44111843a0442516c13d274502be057876082a34bd40b9407382a201ca515cc3d12750c6648888ed07622522142c3190509282ea81935726cd0f7e34983de8dcf1b9c89a45998b32266a0f4c3b9050210fc85981e8813f027c30c477d92fa26741b3898486bb1df41ae49cb81ee41b24dfd17f0d5246ec8ff49ad8442086c78c49a58cfe12ca217d07d085d268e10c87e4930325b4ba6497b91fa294248ccb2f14c20d9c551405580aa24621c9c6eb072524a649484b692072c444818a5692db1acc35d8aa0926b23fc524493380822ca2494c67f09a5247e507916d1449246612489190509246e066908292334a9484e82b8884b339c0e0842491a748f446949098456427a481c3671535206e290881a91ff2b141b38a9091fb2b9c1b38a9485430a8457b48f19e1a23a6884875891a7093431c83b9087e186200cc63b0031220e036806b07063d7a1efc5bd2c3e430c4f8427f87be09fc44148cfa7921fba461c69718fd22be3598693174d226eb8b8b0290c31874430488180824e9c492487b94aa2a641b38b0490db18b482b44a7894e439a433c6552b5521268f8958a8fbb07bc3f647bd8c3e1a4c2de93e72dd116ce32a82010b651e7e424955683df0b9c0f746338c661e7a3d7c8490cb91ea634d8b788f3f1074356952c8efb551c1b147738b8a4ada378c6bf0dd31954148c62105211b0e8c9914d0e25178e12996208bb31f7458745958d3653ea1bbc41d0bb10a7636186f106ee178a14cc299053a3d0a2c9c5930b2a3bc20ccc5c91d12066470b45879ebe282a2bdc57b0a82161a373c21704423d1a371c6d301b6352a36ccc5527451af614f8b190f5e2ca2345c401288119f611881e48ccf020403c84a88ccb25cc4cf83b512f9181e30385eb03163482309d0a1049225b2308c2210f9916c62d88d3c8c0f063c2f545938b2a164a2f5cd7f1d4e062473245e7896a111c92c45878b0e3e5a2efc2ed20fd17562ea81792dd9175675381831a6516562ca81211c42061c70d45cf8c3e2cfa2e4c18d032638b22d8ce87031e3b622cac17902ea39922c6c97d133e0ec44c54585a4a600ba0bfc17f0b1a3bba18ec6250d321612137c26f0639164e746818b1c69161e7c985471da515ee7cb8f910a8a3b421accba12d3101f603e966a840716f456040eb840a0d62047c20301d50236047808d109d04ee35893be807304ec01c41dd8c5a077215ec6050579152e35988810db114162828ef9201e151480445058a9614122bcc24b005d15d699a889a8a0b141477d454b8a82150c77b45058a8e402a25fc103183512ae52a83b513c511365898abd0762295a225cb29153e0d9c52e44258c6654b21ccc52b07c20e621ebc8a510a20f46b16903887334eec82092d48727051c88d437181e6447a1a7ce711d061674721434da00e40842ce8f6a82a30544289851715b90c9628285d5020e15ea16bc6bd1456144c51742c19346365475888ff1c1505fe160817f02fa35f2160ce630306347a15bce7502fe3fb2157c4490ee50ab65618a87153d0a8654b836714a509fe89994b484b7266c2928b02845b4104398422787c22b1a103c54b0eca17d2101cac307be288a0eec62513cd057e326862f04824eec95891330ce246ca075cad713960f7452040a1acba1c72013c0eb01420f4416e84e709ca234c8dd94ed004e5744b13891f05521aa48bf83cf223a177c1e4870302be077426084bf06b20abc86582b72031077605084e709ca53b40ee90bf0351077627383252031009e07584e711a61aa427280a1237653b48bf83d10bbe0b740af84bb0d0e19f401384c1217e15e2013c0a101d60f4427388d322fe13948dd86a90976107c01395610bbe0f241eb90bf0baa05aa0e3c981183e25ea07dd499263e240a075c4e70eb2028407584bf01f60124bb991232396080c3a080250046210c29e40fb8142057c075976f097e130427384e900061d6407d81650b26173c12e82dd07a60e5c0ae90dd0696071a07dd76f0006446c3ac847f01f63bfc6c88eaf1cf20dc4048879f09f21ef207dd76f209214f4225816a81d7000c273875909d213940af80a101d603ec8e2922104fe0b743d4825b0dd103ae02480eb2246472c85381dd0452009c16b9627085e0f4c4c3887a81f70284bb784e709d2000c3ac84e502be081c01f81a901f6219c4ca40fb872e03ea103c0a12ede057c28581a9135a405a101c2ad214d071e29e891b202d06a68098eff0a86405a0c0c61f220d057eb4580a0823f39540c08e7b02fa365208ec61f058217e207dc3d305ae0fe2065c1911a8102ee611974b1c8102d61ff8433084d02be40584268143033405081650175) (ReplayFast.packedGroup 6 0x83c1a4856924b6295a1a4cddb00663dcc0838f951f3e151418383051e2e3ddc0b2839719ba59dc59a80e11e8e1b9c02291670a1212d425b84310b1e4eca157c1af1f2a096c0d78f9509923e1c6ed8033058210d4023820f055e459a160c0e101ba337498a8d66855f06bc9b48f9484b7151c7cd41e1886a13247c341af8982096c7bf82af02823e7c0c2817b1ace3a5c8a384c506a64c5466e80e11bb61b9c7cf8f7319ba00cc7c38047041e07840d791670f4a189c21b84331e2e3e84a678f82855f096c7bf955d09823a5c0bd8f9e84b7061c2608f9e841f04c46ed41e18a863e6a0d4c34903c1025e7dd80971ad5030610783c5049a217c877822f017a1c2415781b1078a43bc05e80c1261605ca060c25b035206c4060824d078a43bc384885f037a07045de82c10a7a57045d489031f7d0b0605e8173105e5dbc85f935b06be2134b4089031f75096eb3481b1078a03048779401049a217c11780bd05820b8407a8172835359a40d883c5018250040d4825b05830fbc3aa425b878a2ef40609401036206a4a4890ef049a217c05e81c1045e1064245825b0a0a03d4170425bacd21c2453487370ea906a61e28bbd041e06c40d4851f220625820d4c0bd078a2ef40609401004a43bc3849123036259a4126885f03820b040d4825b083206f422d95c117520dec7ef87fd1f7e21ec28988e710da1df2473cd0d148a0c14523486d90f60a8428996c88ffb0dec7e28d971ece383c3be8331060a21b222dc53d202d096e05e825d07de14f44b08cf91b36022406d90c71c2506a605e83c5177a43bc060940103620b04b348025224611a40d4828d07de14f43aa8cc71a4a3a043fe80fa835302f41e290ef0362116c28f841904b606a485f884d8a3e05ccbb78b8284b7106422d83c5177a43bc126885f036259a4117851f0eaa096c170801101ea141222dc0bd078a2ef487780c1280206c4160845b29224d3c73a445b817a43bc0d882c11cf2106610783c5049a217c877822f017a1c24157c593096a0abc5da817285830f14417817283630f14126885f21de08bc05e82c103620e0424e841909150b061e29250841f182c1e280c12802487c87782ab078a093442f822f01f20b820a7c2fd02aa479a060c24d078a02f45ea930e8147144c2928459236e27c43368a82807329448678a630a2a028c01c853f12fa14bc363853909c6133c80e900f0f260b04ac8403994a2297432290cf14c61c1428a862b08ae239c4758a57094214848e19701103a2104438820909321534abf9659086e030406e8139044600e488a91b7041e05dc0a7869109963a6a051ca5114ba191428a862b08ae05240518a570a42495c28191c314b220cc41a8871102e2264abf965923d252ec96785b504ce10240e889d2814729440a48a5d0c8a433c53187050a2a18ac22b84f912fa116c29789892d56292405192570cda19ac4199641122a296463b89d3140a08f432b908e88b7052452e897d02b2116c4268a510a2a0604531874b2322294c50291d92c6d2136278870911da2ecc5d4445b8292297437f897d14be1a4c529898908b214bc28a8a5108b6298c8e68a5d14a6191452f86930c3e29642e2826110e2197c16290ef13a60b1cacd8a0484c315b4426876306fa160c130919288b7294429f960d114247348668a5908b607e42e292f927b64eba4adc95b13a52f968de8a5884c30eb411e81cb04c2217c4e94a459aba0cc46924a0394fa458a436ca03018e2912360c6fb10d91a06025919e8aeb1f0c3688c470d821a8c3408ba900e329f42ba8071096515d6ad4857523d91a063688c470d012f7635489d497b7479c818903297b3126440f96a097af0fc49c54bcd8c4255fa5dcc0dd09312ede2e281cd10c10b6616c83a6974714ac1f083b117460e2444788a1206d14062898500813f48ac04f4ba98d821a8c64148658ada17144324ba1922225241d988d4972b1aa426b4b8d8c8a4352540ca8106f526de0e589b6970704f44944b7f800628125bed03d22e21dca2bcd04902ae59ec127c24f0af1164e240847b0c31064e09780ff2655048609091fd019504862c9819302412dee1d88a54863f1ac418f4a9187622a422eac5d507c25a144c6486f8c42289c5928af9158e090c2de94b910de55fa5b9cac515862b044da8ab682bf0ebc0af4b6b818e36325b4c3e9143522be29888ae96cf1adc9654b5f87d2285a5aac6210c5e27a25a9ca2329622a7a5a3d3cb10dd26ce29880cd8a5a26ca04fc0cd013d0a76066829c968b0334a35413b819a04ea36fc0cd0dbd09be066826e864b03341924371819a0dc23cac0cd0f291236066848c9687033485649ff819a27fa153c0cd054d11ce066847289970334265490d819a243249ec0cd12792cfe066933493ab03344ea4a75819a29d259dc0cd2c312c2e066971095b70334b794ad7819a5b42555c0cd26392a9606692f0951f033487e4a8b819a41c2544c0cd2b950ad606682b491cb03344724a87819a4cfa18dc0cd06352a06066946494fb03349c64a77819a4af2537c0cd2545238606688e094d303349a24361819a0d82446c0cd11192216066888494cf033484b4619819a1862520c6432c1a417455a495d819a1c24351919b1e1a04fc4ae4a3f87c62a9251dc3ff084d0f9650d83e5153128e61f3939a94672cbc5518a87158d))) (q (q (ReplayFast.packedGroup 6 0x4ac61c81a506521e941bc877706020782028c00b1af204b46b8804f1b12012c692806b00d201b4037816502ce343469b8d4b00a206cc234827b035a3612028c3cb04f20de4002832917bd002e0268d5d00963494010806f00a2352c0d48d0d001605440a983b317c6354c46a81e3017a107c02f8d8482a701446a581a91a1a012c692800b060212443c687bf02c201a403683b704ba24448f085e304a628ac0024151801656e44a4405f9b2207ec25a400b9a1a01346ae804b1a4a007c03681ed17c6354c0f28723129206a4686804d1aba012c69281ed17c6354c036801f03ca02f448e80511a9606a40b08d971a1a01346ae804b1a4a07b45f18d5321ae01b400f81e50e4602f410783b104ea001410a857d025203fc69b804f1b12145408780810f0a1e2c6c2879b0ee22044a6d815102a6367402f800b0b3a4df416585d0841f23ec47785170a2a23d447986ad0a16155425b41ed9a1a04b46b8801f04ba19f46a9830911d906a6659812d1ae2013c6c4804d1aba012c692806b003e34340f68d53035206bca6d8d9d0b3a2ff4ac18936835f000c49d41a9809634940268d5d196607b40288d4b00d201b40d783010352097413382e3000906be0258d25009a35740f68d53035e435a0d4c04f1b123614219804b1a4a04a4659812d09221e143c5878f10161dec4028801035207ec6c98a0b09ba28ec18688d083f7013c6c4804b1a4a04a407f945126fd07b61348be2835f36140258d25025203fc0278d890afa0206887810e80a30eb40cf8173010201446a990d700da007c0f2804d1aba09d4002821501ca34340258d25009e36240a88d8508662e620a8c04f1b12012c692858b125e3672028c04b1a4a01346ae806b00da01446c281511a1a2f8c12e81ad800e36420a8c04d1aba012c6928cb304d22f8c6864051809a3574109804b1a4a04ac0278d8900a210cc0a88cb30da609a475e846f1b2d0546686804d1aba012c692804f1b1201ac034806d00de2f8c12e81b308d209ea040c04f1b1201346ae804b1a4a01ac034806d00de343404086d301ca2d6400281ad1aa62f8c12e800702a206ca0d6c04f1b12012c692806b003601b413a8f45000e0546234827b1b090206180804b1a4a3434248878b100a1dec3bb80330256067c1d6812d1ae2013c6c4804d1aba007c02889a31b3a06bc6a9831503da1da410a800502a23614040804d1aba0854002812d1ae2013c6c4801f00da079c97a825d196606a40d694ef0dda364a0a8c58b02a107b60278d8900da2f0421984351b0a364c2c586e114d106be180804b1a4a3434248878b0f6200cc095804f1b1201346ae806b00da014410981b92eda074c8898cb30afa364421994cb1b0904b6026804b1a4a291409681af1a1904b6026804b148a007c036830103f6354c86b81e5025a09f46bc871f03d904b60368301003e07ec6a981e5009a012c5228d5d042e3494096804f1b12014465980311a1a277c18287971af209cc00280e318621f942198d9d29b636120f6c3192e3224020f0c4911a1906be97589de835b084421a81ad042a35c4002844f01f2005c69280ff0f0e14fc47c41ad886a085c02886e31a9604c401887690f06455c889878b29a61dbc19c87751aa600241808469046602a412e89d703da3614040c57d11a100160d78ed703c206b4107840301d200140da8081125a3e3a107c20f035e3b5c0f08e4f000a05846ed8cdd0252043c3c5877b055e359ca4c8f8f08d21b62107c1af04be3b5a0d6cddb035e3b5c0d68f9503c2064c72741ad835e3b5c0a281ac835f096c7ca835519ba038410781af1f360d242a18f9f0982393ca3b8dda86ab096c7ca8005090e3e3a12dc1af000a096c4ca4349800a06bc4ca42c186021e441bc83292301044e045811284bf078472780ff1bb507ce14083b9087e184a0f0c13d035b00149d18f8e834f145c5f64005800a069c76b4005841e00120d3c0051bb604d40d34005800a3e547c781ad0aa258e20d6c005034f3e542af8f8e800b00146ed410d889e3cc2002c4d91f36043472780051dae15a40d782c103c2456a002c00509b20434727804b0a7e069c2b290a91f4210f4a1b84db1d2e20a441181072aba1ecc3bb91ed10ee3dfc1948f470432043c00781f327220a343f38d66834f15647c740059ee6097ca6c8e97000a045418281631eed001612f8f73006613640868e4f0a7e3b5c2b481af2a0a0b040f08115000a069c0d687a706d6209212fc53f0eee1e9412f8ed70582069a12fcf7304be337429f878f100213847d0878b0f620434727813d01de0d247c7844f12d63cc410882331e8e3c5c0228307286650a497b857d1f06097424194f2869314fc3c788010691097e29f878f100213843bb87a50ff61e2c3d8877b1f1e097c1a4c05f09b5097e7d0844f1f36029c0868e4f0a7e069c76b813d0ab203dc4b5825f1e623e7c1198e971e8e13ec78b8519283a146c183943308de09a41ad41a7835e069a12fc44f027a03dc4b58f3104663d1c78b830725ee058c325410d821a3e3c29f855f1f2a0d247c1843904bd0d261a48559022e425436591088693157c7ca853f1f0e10d412fc25f1bb5043676b853f1bb604ac0d7810d267906be0cf81af06aa0ef4157d4df1f1d06be0d782af1f3e06140bd81871ace3a5c7bf819f020e52847ca8f9f0a8a) (ReplayFast.packedGroup 6 0x97c089405780ae57aa0dec5370a15015e29b951f0a12114c23285370a160524913874b003229845639631165e2ba434b8057154624640de8b2510921084271955e837b0ba49a183d50fba0e2a02bcac70e022be44a4956b1796289c437906b08d61ab458e40198032113402b80a38a6e138cb37825b2abd015e0518b2b01465d1c00c844d04020fdc1fc8319260e0f543838535178a244ca9381d9163a4ed43518b2e8033028c98383ad0a7e252400c853f0942015c29d853f0942015c0518af9165616342949017034f14fc3ac81a18022125a062d26b07ba207481f90da80af015c2c680a32e8e14ac113930724862be4326853f09b21d5480b90e7114a229c260881f0eca39e42a7817d233a2ba202bc53f00ae1d5480640578b1a028cba3852b044e2be43269307248614fc12e80570eaa439c7f892f31286251c5748b2b114a0fe40d181a10c420d6441e828d0cc610f42e4405781464c1c9218af90b1a5d1c113852b0c9a439c452881f0a7e1d542a0858d044e1cbc7f888a507ee20f419486cf15d22cac9ef862106b221f421084350446135402b83431f7d028e12f83b115860314ba28319260e0eb405181a717d9028e12f83b101462ae20d3c01904d2092c5e340a38c3e0314ba2825f0d360ec498383ad08d2028c22681a72382225c40b883d20a622b4abf887d014e10242da82c505020ee40de82750d8a500c14886350b22147cb6342758b6a0cac8a08b72837b16d40de81d910620caa051c0c52e8a097c1d8869b06324c1c1d68bc70a6e191436390e52bd65814301874b158a09d4439885710761b5c0518ac084eb092c43e85a9058a55cc55f41a786324c1c1d6844d0032069a134ca89017a490c24f882d251e4ff2062c25f07624c1c12e8ab90c9a09a45f684550c5616342998ac304e6284c13a82090932241c21080c504f2229440b883d2afe198c2da8223086e0b443e687cf08ea200c20483ff081a0744279832b10ce2b1213cc25f07624c1c12e869b157209a45f68271089a2b0c2c6853304ea082421095d7138a2b1213ac25f07624c1c12e869b157209a45f68271089a1634299881f114a575c56285350aea3c32139c5330c9a031c5ec42718c56193437d85170a4e470444b888f1132205c40f90290eca414c8ce90e724721ca4471829b0ce25692134d30708be0c641d690e5003108069838269049216344a48b33044e2be429990e50a6a143c3058bc52a8257ec1008fed146610144e242698b1a5d1c4a48a2715f214d45e2802501ae2302130c5891905097e529803914aa29745248a6104be599c321861f11da4c1c1d6858d183e14cc87388a510a20984528964f283618ec05e857914b2102414486992369098641e881f102e097422a8209120e55fc43e8499086e16d411180c7018a281416887cd0f9e11d4401840907fe10340e885a90b2e1bc452f425f84be1134530803914aa14ec9138bed0a2e294c250858d0a52403a12fc03914aa59bc01c8a552c0a297429b95eb11da2f1c051c0a30022096e21593d12a3e4962051c6c50b6653d41f9403994a6163412d8a6314c24c1c1d68a5d0072187c31d80bd04be113405191b70b6a1a645f2425f8d8e1c1427c8a4911da14e48e6910914b215b4b608a050cae0c940b8425b94c214bc22c8a4902961bec98383ad108e0f84867864d256611348738a5129f2141c45288a1017a4734386870f0cee1fcc52c884f140a098411e95bf14ba16d42cb930f037a589a109c4a120c10066921941b088e02f49aa88f711b20062107c3c90eb1082e2918833114a2e3c27f42058dba111410541fb86ea49e20f6c14b219244fc2f841e3875a13f20d9d5010dee107a050c6a90142004425b41ad963629641b38a9c834b598c04d4151a27e432208dc9330009026e0d2853d0d5212dc04d84e902da51ec0b8409b8d5206b404d873d237612dc27384bd09ca009c90183cf0d520f5438e8639237658bc52e8ac313d21af4b03409b8d5206cc87184c10e06054448686a90d8e0f3439c87470e362f7408d941312ae0e4c19e809f0136266a04fc09f13fe034a08dd0e309821aa436383cd0e8e1c0c0a8890d11062f7417c89130e3606940f1816722864ca4a4e96692a6a0c5c2e38995137225fc4d385110235078e87184c11336119c0b541518d521b1c1e687470e3606b423e81b3096e2a7c0f0844b06f613040a88ddc83c3266c1ec8ac282a3394474c887502ea05449948ed88367009c25b41ad835a1aa41e4904d0e7a1c820d6c3c903531aa48a841a5a0964f4c285853b02a7030c3ab41519d3239440c48d6882772af42f98b14825b49243638a7c8257131c5014113ad961c4a02fc6cf225a081481286552772095421689ab1796048c9684051820e4922005cd0d022601440058d790096017c23f834b072e2442089c12d1ae201a4833800b1af2059c65981631a6e012c6928d0d0252365c0898d9b0ab2364202fc04b1a4a017c1948c2880bf04b46b8804b1a4a01ac0368379060221a2028c385001635e40968d7100963494035806900da01bc5e080511966017c0b18d0d1a961b8c095834b04e205444808345067604ec59d838282a30ca41f988bd07ed04ae09480ff211a5a4c16087a280bf22dc69b805f02962e249e9892280bf34dc0288cb3025a35c40258d2500d601b46a586e308fe)) (q (ReplayFast.packedGroup 6 0x1b1ca5680710366297c4c68acf04021a6c1fc44199572106426c82008833499c44a883b0d265114af686c7295a260c0d988c314911056358931088071ac429b925b09de135a1fcc4d928890f364ce83e115890ef61c2837e876f14a45b5438195da0c5c4c942a38a625aea141c2a305050dfe307917313410de6076879486ef574c33d83e124d90dd6288845721790dae3a3863c86bf0b7400243558d2e1accb0a434f8c1a1814076888c846f050411b434d882e00ba144c13925a5080629d82888017002c100405f8016017a0d8c00b0361030600580c0849f002c127434b8016245a1a4c00b06ed0cf600585848673002c421432d80160cb2195c00b07010c960058b428633002c854431580161052186c00b173d0b8e005847285a3002c4de42378016258a102c00b287507c600588aa83cb002c50341d780162f1a0d9c00b190906be0058bd4829b002c5e940fb80162f3a05fc00b179502160058bc880df002c0eb406d80161272035c00b178901a60058bbc809f002c5dd404d80161692025c00b175d00be005802e8093002c042403f89423efa010c1951c41007e32187f4803b1874b4a400b804200fc00e800b129224ec00188ed1952240436784e313ed002e4b2800a80373fcc452400b80420074393806b00d20134024806d0ea225244a0893b0d26187c359864300060e0c476800b05c606bc0029217187a0f5415c400b803a190c488801b23ce40cc17a83d51202137c1b388a52a9e0124005804d00963a8472c8f4f0122062400f4021807e006c271802112220c3401f9669017e006c2718021009e220c1ea801d128223b446a96031275013e027801c80431aa4010806f079252dc0d99068817f138c3a680be81334154394404f920224440a68940803f12fca1e401b813207c40a4801d1256006c28f8b89003e25242898517124622dc48e815d12220f843f583ad24a22e8200fc01b0a3e007404c81490e4e0c34b3488ed11aa007c48883c912ca13f200fc04f05d20ebc1209051071e237c89988a9224a44ec49b90251201006e0f88099125608144a4801d0292007c024806d061a59a447688d503ca006c49185110a462474a808633075a0f240b289311222073482885f319a203ec6a8401b803e0c34036966903ca006c034806f172a3a1485b42058a26145c49192271239026616889650a3e02644a4801d009e01344a082051276190c30f960d114a4e5441e85b50b8a1f4433185af1262133461e4205927623b404c89491282007428f86430c3e583427994a9272a24c418c85b502ba0ce449140998292007400d82d10aae56e439191bb040a23b446a893112220ebc2b6862912420ba4326809908aa45fc48e4205879243a20f8c8b703e2006c0358069292e07c428f801d0e4e013c024804b040a05740bf83f707aa0fe48128237125624dc39888a70eca152426c833c846f012402581f1046e006a102c1f1040a006c024804b046f155c1bf4205803a1c9c29e41f18092012c45b811f0036013c025973d09a100764a6801d003600fc2b185570e965bec036806f0bca0124025893b116e1f4411b41af876a235200ec03f129a06bc034806d040a0b8400e96fb0036013402489371276240445b88df03e20c548778921187a031c6aa431580d201bc252420587de08120d7c325035e0c544a4893b1222240447689552a52237a18ac87f009222dc46f831512410c9600d806900de45fc25240bf804201bc4df403f803601a403784a88037006c05f893b003e253401f832b12920c941a4891d0006107491986328693013c02483491246248429a87988693433c490432592760c9449d8931065625244a6804f009224843cc851f09e625944a0432bab721c8c8dd88ed21ae235449881cd1e7500fe05f803e864b000c47640bf80360c9445b8b89017d0c9629c832b2df6257c192806d00de1794027804d0092012c45d800b069e065c29c834c8657013c0248798864b013c025853929b9007636483ed00390c56063800a840b185c75c8a8e817f0124025868c80370cac00d803e803b0bd48ca401b862a14ec18a801b06561cf445b8923125601ac03481b50092012c289817e803708144a486d1062a01a4026801b00420124036806f127600741a496fb0e7a59a419282e3017e107c15c8c3d172e24721a4c32b19390bfe22b90fa803b1b4419587572afa0c5419586d1003a007c39e88832a02083c17f8bdc840b0d2418a832b040a0cac01f42058e7a1d1c10288c886930cac18a83490e7a0d2a102c06b00d2012402581b504090d2e03580690092012c0da820511950d261958754867b1b3c4fb43398d1e46f448e432b92ca0c542a9853921c61d4218ad703062a1a04271846c862f0f84b3a4315862a0c5a192c6310d4e007c0369669061a54f218bc049009e01ac034804d00da01bc490894d2df61d1c2618937128224ec2de89c12006124c6c7431585a21c9c01f430dacd2007c010806f079e4f3c0d9855d26190b462718680858346bc38b40718a76489c363870709ce1a8c4428f0d00e21f0a157c52122910a6e911801121c50a26913827da6b612dc25a84cf0d5a1a1a13dc5e70ac909e64e18fe684eb14cc2978b7084d30b74b97800484bf00442bd8f911f26150c767425bab922c62125c6970d2a000c54242018d622f0c6414113a55e) (q (ReplayFast.packedGroup 6 0x111c0048c43000e014c2b98571027a25ac02880f704222fec924802301fa2f44019802d189e0c345d68c6f186610f402280d31762037c0489044805b2f44011856f0ada00b46378233021a308461983070f560a3414b80d1176100b65e88bfb026221743bb94d8801331942238035189e00b4605813d12d6013c108822f18de30840048c69026221743d681d317a1017610e81d32642534a016cc65006a313c223800918d200b42a38c6a801303e40a08237009e08a4108822f18de30cc0048c20806b08d400b402d805a017421e803518dd017602984da806b0d945e88c65170e15cc2b6843518c600d49968c20806b10042d1858b288211ec137402d89b231945e88b87105220843ce87d3101604c4637804f005a019421a81d318c6308420085a32882512c2c9402d97a2067c63285710ade00b4213805d01c2318c0e98b9b08020c84610402d98d2302c0299168801300d42b7856d00c603bc16d8812800f04446198009027e001c10c821518de310c0278c64802f111c07c8016800f00240038231065215cc2b78111186607dc3b887a317a2049c630834318be3194223896b002e302c07980ed17362ec40c1971c800f0ca42b9856f022230cc0fb87b90f5a049c6308009027e0184634856d1842272412e802d087a3194637804f0472310c0038265173500b619485730ade044461981f70f721eb42b68c211392002419f966d0f8220543d98bd10066049c630813f008a014c3b580d9061a31bc2e985d10da20b3cad88c4280130444619806118d20ca42b9856f189e085c0fb87b90f0600240df8c608013313c0888c33042e0ca42b9856f03ee1ee43d68bd103a630842ef806118d21f0440a813118de1ddc8ab80531f02536c12e802d288211a405e810f1736002405641d38ae615b418381d2837f15c42b68439081904461a38c4f06ae0d440308c6906522f442ef81110fc221740938c61026231bcad388dd184104c62b7856d0daa089421e85d2824f0184941411197a2313c5c3856d0eee1eb40888c21064e1ab464141158ae215b420640ef898a318c023805300c610dca4a406197a20ca45c385730ade018460580ef09622cfc5a28c6b189e177c62f813122960c1c610811503ee049c61995a718dd04563b887a3098231b40c382d281df0ca42b9856f0ada318407781bf068e30cc08a81f4837f31840778bd1065215cc2b7856d189e04c425d86ad037e30cc0fac1f70f721e0c46884c518c506fe19483270cb63082098cb87042e089410e8c3318de30841a8835704c1045610a8c43072631c2077cbd10652014c2b985710ade15b418085df068e30cc08a87850f161dc440281f700ca1032030cb87121a2f441948053170e15cc2b680ef18de07c462181311012016463084b100c22cfc61089ad189e0c1c0e9969d20e504c60778c6f17a22e1c2b6878f0f6a04c463084b100c22cfc6108111189d04c62628c630ae215bc02c8433287103be077812718c201643ff880b00c5049e1948b870ae615bc2588b3f189e08940fb8c3306a20d5c64140ef97a22e1c2b687b90f821ddc3d687830ff2016463084b1167e313c0888c2100c231bc031c5710ade13146318437084d018622481f129b63e04119802d037e081433a944080b315c42b6840d081e10c42348c650abe513a029c053181604c45e84053890e014c028849080a7110c5e8812917d204d46348487170e014c358812a80a72fec5e8812917d204d4634810100b2014c03081270ae615c424e8b9b01de018c42d87710eb602445d8822b03ea30ca031c487290e31bc03180610ade15b4145449d890e2fec5e8813518d2521c637810100b2014c03180610ae615c42b7856d01161d7442e828b8516174a243c48718d204d45e84487890e12465f4812917a1121e194806300c215cc2b8856f098a318c21388130f6607dc61983470887313c0998bd083eb15cc2b781f503ee0a3419480d10046458a115c0e904560d1c9c48bab088650244848852832f26544c98513133d06362f581970322063468c41979a5a065c70d447f8b6205e40c18d2a88eb2d141f9447380062942236c6430c8a2bea233c2430f9902662938517013219a4903445b8e8e17fc1b580271199057e1f0815e88a70f7422c852f02965b0433b866b0ce219e42fb444d87c21fa213dc5352a3e09ea20fc6ff08b22e32134c75504d10fd62e283f48027004ca1041db830a35d20d9c4090e49069e12c8159074d06960d28453131614a455c41a5834e2aec0ed8469094206942298511201d069656181a5083e116c3a38ac4834b113456381a708a6107c39a851f0cae2aec22b8511034a2ae40a481b32d51116e2268ac688a7076c55e444d83b62af438581db083e11340388758889b2b0c4c58abb00062924ab28ab88017143c0054445abe62a1c0b6443f89ce12da20fc4192a5211a455d8abd0a22478a20cc6572b8d100e0d2810b17b9076e23481da86471a6c3498a5f0407000c59441db89c6072629c827c8367188441e8291040655fa0d3c469036614ec0e4865703b6471c3a38ad5034e2b420edc5090c0655ac0e48ac7214a11f4871829b2e9e1284b7a81d788963eea0e4c657294e4f1c02b88e124b61ac429b81d70806142412882f103b6180c0e4832321b2520a0d9c1b308d22af41fcc5370403138c13e41b38832) (ReplayFast.packedGroup 6 0x2bc7e540d185024f841dc80ad249a0c9c2d686bc815f00041828e14815b09349f08281288e0ea41d1955d186e19d438480ad02e6050c18d8382815b0d14a4184d10d0e269204bc6c7049a0a049f083b9008619d4ae080ad012e0ea439f80af11d202d60288172815f0ee4126828127c219d4ae080ad012e1c245d440978d0a0e7c0e082fd05de4ceca23940300fe08cc04b949d02dd025e092873f21e61d2c0b785610ac612cc34392ed015e1df404b8990815f05bc97685630e961af43bf40adabb248ea055c3091411024e17a8ca2812301a400c40878e9e0002041c31720825a92040d12b227e4a7a037d05f111e43b4280406d959a228481f85f5106a0dda035c2c90596444a033cc271715019622f834909ee48c2031c3d3260e0002030cf591ef60a5c6bf405d88aa1c04121926b0ca217ea005c707001501661ec81ec80a70ca4225404f8e12066200bc083002d0116382812c80871c2446940358c2a0d3a019c06f018100c617c8029020e0d72016c04b05c5004e0288012802f1ab420d948129d5004e1d282fd2491003e29c8012801b138c4944001802e003400b80011cbe00b402e8d7901b606240078ce8805b00547f080011cbe064c6f540179fbe00b40008e5f1bd603fc0948031002e3baa018c0310a7e00cc4e58fd6806700b4018853f002a3f840008e5f1bd603fc0948043086a1dbc01a80f700663f5400a8fe10002397c21a8deb01fe04a4993937f010211a42e584a31fd100d66f580011cbe1db443a4033888e00d2016c03100663f5c0168fde806b084401a8143009100b600a8fe10002397c29f9315125a33a4223844f005900ce018853f1fbe11044964031802a3f840008e5f1bd603fc0948c730f0e043c43a8439087a10d401987851fbe3f547f48fd726da1e442d189df065201147a9833306623f4c7d5837906961db200ac0151fbd005e3b69474802b0054b9e816c802b5cf46f580011cbe21d400094df0ed9003e0b08ea2801b014c7754001802a12d400780011fbe120c0b940019fbe00047eb8063183a00c40318fe7001e3bac00a8fe10a8a09e44ca4001801e3bac00a8fe1027200c47f3854500c60184210843509b62084411880b22ae087c2118fd5001a3f7c00b80010f862c4200bceeb08d2120c0558ce880033f7c00a8fe1086a01840078eeb027200c47f3854509b62084405842307fa087c7ea8429104e005c00080e501c203747bb8ce900b235e200bc2110b8600d400b8fe9000a510410d8f2a802b3f7c0078eeb00a6003c77580311fce013c03280630282003c77580311fce26544e180150422510c6f54065898a3f5c263800f006231cc2198fd514d212c40849163130e0bdc035844480c7003c018963880c3018c0078061006215a2031cfdf00623f9c2628fd7092635e498a94df02e101860078eeb00623f9c0308fe10a8a26544e1817b0a663a8c8ec91c5162901860188fe7098a3f5c2498fdf091235e2007cfdf145a018409e803100c63a8c02891f702c233a47f08deb026a0ca425a827d090211ec209846900da133c2178211295e166c0fe8d791ea652643bc87890f76043c00781f680c700c47f28fe70a7e01847f08deb29b21e3c13e87fb08d21462030d73d1fbd00c60188061145a3f7a030c5591fbd0176a57931502e100d67d5821d006a3caa018c4c11fc213247eb8eeb00a600c47f084351dd604e48b4405381c203740298ce88063151c7f2402d825e3f547f484370062010c02e8f77005a2344a0587ff1012202c05a859b0b3a170c7a9806100cd00b60218fe91faa04bc02e8f7709b20ffc21b803100c6202c41084dd2bd2172c3b080e1005a3baa031c05d1eee10dc01880b50b3616742dc85bb1ea64b4c030d42b01b635e202ec4370062038c11187690ec24b4c3c1880b11a216e405a402d825e3f54985853f005a102a02cd30504ba024c0738f451e56505c6f7828d054a3fa460087931ea63f547eb81b90afe4c8c9be4053a62a35e2027c5431fc900d67d58c73042e08841128f531eee3fa4ad3948b054d00ce21a84391fae10047ea402d88de3f92009c6c7221100262418c02800f31945e8802d0012302c0038b9b02c200ca003cbd118ca00b40048c0b01ee001c5f480ff009e010c02985730ae2004c043808901a62ec2019cbfb000e2fa402180530ae6040c0198571002602445d8808728f10026003800917d100b65e8800710ea2fa2004c17502fa2feca6f8bb0800f2f44003802d00a22fec080800918c2014c2b78035101a02d463184c518d24d740df4035805a00246308783037e0164634402d9816001c0168c69286a05b2016c02d00123184029843929120452016c00918c215bc0168c690872151408a8c6d0ffe202c2648a3b18c500b60038bd100123184029856d22c6131407e808118c50026632800918d2001c5c384b10255002622380091886014c01a8c0b01ca00b40278bd100c204fc627822100ca120c0318c63099231b42a2805d2886308421e868b18dd018e11080e5008e018a032c03502e5018e2b8856f086a02ba030c0070092451c0798168809f00cc5e840458802168c9b694850b4e070c2028618805b084403f807b006a302c22380091886001c2b98571228e04945fd802301fa2f440168033189e0c345d68c6f186610f402280d3135e2ec4048875a806b))))) (q (q (q (ReplayFast.packedGroup 6 0x4bb2022c657216900c605a8121015600c40488d17020e049cacd8044824f09341e2925129fa04948b18bfe808b02d40ac8029024243fc3a58749012202ac0188d17020e4d0c02282dd01fe226c8d58933024e0eb4a9b817322c6159ca4f84b4824f1a4c02096e9112a20ecac58a212ac62bca090c557015600c401480911db63eb40c18d6a816b02ac0188029012216c423f8e9902ee35a2055c5392b3600a405592c12372159c2768121012102aeacd91d8812b025453f4041ac622c0c5118af50ca202d2018c5390e9601141bd9537078a01143a5837b258254dc1d68149005255ac36493430062504c87f816523921d2c88e837b204618fc30585fd268655ac3a480910156010407fc95901fe066c0c38d3a81ff35940c18ed28083226c02091ab0d26187cb748897112a20f441d958b182a2de44fc848f083a0a7c32e40ab8e9644741bd90230c7e4d0cab587490156226c8d580b58dfe288c5908af513d229742b78459047e18b4869903c81571d2c1bd956b1296256443b8b0314462bd429780fc812b55ac8ec4045808a0f044a9404585de1ac48358029008a1d2c29c922921161814306839b04ae4fd40aa82ef24f205ccaac879f0462025493f831501fd011694980298e7a0fb41f780b50052011405583c102d902ae3a5837b02d6505c04880ab1a563a740c28e86815702ac69e817b1ad902ae0bb81911dbd01161b2927907da1d2c2258011005202d439d873d0e0a159c0b5816d072a0d8413e402987de4bb401485610e7a09f2014c5610ac602d41f783ed0e6e1cf41ea87490e964fdc0d8800f249201140148109099e1a44358896f084202ac1d6816709164254093877d089621ec48c82a12dd2225c40f849b123d049e24586b10d220b747b791ab1266049c54f91cd0d8622540f78a5c824f102434896e9112e21448e6888081571ac434881b105ba4fdc1d4823d073a10240968f6f2356226c2cc91cd126607740f5812715ea14bcab18fa71bc202ac78f4127924a049c2e280ed0d6e2a5a096c40905ba112c43d8919054202b430f841d1f16049e49288810ada107c42540b587da02d402885610e6e1cf426940b5824e1c1439e873b07da05641d08397016a003a094d41702e502d605a943506e2159a093c39702ba0fbc1f6873b00660b440934043a82e535402141278e7a1d243a5827d286a05cca0b809106f6047c68b887b123214544bd41158c1a17f41428286816302c473a82b702fa2efc6c6411187d228fa087ca2f145104366b68d09060e3542081c6092c49040616f827081ff079c18f40fd8532356c14a8d6481ef105c059802e81db4eac8f940df8efa0dec7e240919336264406f84d90122264c07689950a42139c4ce80f7133e065c44840f781da037c01384e7132a02444c985210c8a1364a80898f0c42144460385490bd20dd442240ed89c6037e07e888f21c6267c07b80fd111e037c076899d0d46438c4cf80911326145425c898f083a000c4cb8101232503f606f80ed133a438c4cf861f0122264c876902901fa14544c791cd1322265c22c856d083e03fc4d096870a5a5a7c33986bb0a0e26141c38adb131503fe94d86f30e9614e418c40fd81be03b44ce86a321c6267c30f80911326264482389a10e0a1bcc3a5800f0a7254a459f84ad12ba0fca06fc0ed21c6267c0488993116a22c44ca819701fa225c44c881f107a1d944c8861f08b2191429089f12ab6126424a85490a9a088c06f8437051103f6048819701ee267a076d0e3133e02440818897111e20f407f80ed132a065c4c886930122264c40d89f107be10842da80fc81db000c4be810d1316438c081888f01fe22543ec889710b2267c30f800f0a72565408b842112e226649a183d5255e2d9c0768974821b438c081888f01fe0724001897d21c6040c44b8851036225cc3b99231132d040e4cf86930c3e02444c996ef2dd21c444c78197000604062c681b10cc903fe4d086b30122264c8149687132102460618091133614ecaf595cf01420fe43ac40fdab7a2662048c0fd133e02444ca875501fe4904109898e81ff02444cd80031336265443180fd0eaa267c30f89a10c8625f400c81b7295216d403b899c812303fc5fb899b01fa1d440008003012103fe1d6899b01fa267c30f89a10c862fdc4ce94a90a3e489c100409b8136142a07ec0c301fa263cb32917e81fb266c4d0899d0a1a262c4c886430dfa188422a966912e60904432899701f359948dd40f7947a000c4be40f389c603be29a827c81db55ac4c240e784aa27fc15a82be81cb0bdc0ff40e38a5e14c457d40e18bfa0af206cd40103d1034e12482870c0207ca068cf291e3a0c247d240af815e09341d482fd05ea54fc021824d015e0ea49c382fd01661a143f140af82c2010a056c77d054214bc43d4043a1fe09340218675012e02b405780d109d62582068d72909e201cc80e40af892e02b6056924d27c2034405786cb0bb902be04b80430ea202b414093e1064e1b9c06881cb0772097405780d324ea1af2057c3290d9a02ba068c0ad012e010c1dc93e10502097492683270b5a17747a080d106521d44057c6bd000a3f2c67d8e15015e038c09993370fc20dba068d3e105020ee4056924d064e16b42ee80970396010c06880d381a6297c3a88fcb2e9a24640d6844b0c861a4c43040d38ea2) (ReplayFast.packedGroup 6 0x27ac58d8aa1127e03e49dd86bd26962894083c3dd012103e60e686290d3a09041d782e90fde1fb442887c90faa40e48d096b7078e0c4421d8221101d031601380c5021203e458d8027154202445918b310142147cb3489eb020e0ba41d783e104fe581cad18a24820f598c01380a1020e2b12084c091004e2cc4050851f2cd227ac1f38855114240fcb0480e71589031601396631662028428f966913d60314083c50d0a7903160488ac5079a08b4b0440a1818a024401380a12cc61c9c07384fd158a0eb40b185f30a162c1207ec3db23f6410442a40c5acd2009c4f5966316220244062850d158a03f49138ae715ee057c598829b165103f62948af6818b02440138b05018a03f40838ac52cc62c44b3484fd21d243cc16e893304be2ca2083c0fd2cc6009c58885252cd227ac1d78fe281fb598c0138b112cd227ac1d680a305d20904040845915ed0316b318091004e2c442888ae72a020eb405185f301432cc40508b28813720ac1e84027acc603144ca802701fa0eb4083809b0a1a052458a8abd0d660ba41f0838b226622a44828aee820f009c36880e701fa0eb40139663018a265457e9663027503f607e8027acc603140138b0e81db004425b40c581da0314013d0e30023598c013801121d1031604880ed0da20314581966913d20c045ee810715862c2c1e481bb05f60dec2259501163207ac57281cd0a223c72083cbdd05ca2c0c292966913d21aa41808703070a052c12083af071e1fbc3f88851106a43245728107122618cc0d9967c820f2f741bd844b0806042c74e40c5acc61aa404880ed0da20c04381850d15ea2b0c29482e92b9e14ecb0280c509422a040eb40c5ab9e14ec28595ed15ca2bd40a480c5144503fe43f80cc81db1b44073966901da268407696630e0627bc1858ac904820ba41d786a901fe2c2404d814902b6055c1c784bb0fde10244289039163e244c19640ff8d5227bc1d782e904820c2c1808703253e1fbc3f88851106a432457589130c662c7c81c84092cf903b6b3180910a5659a407e83ad01da0ba41cc83e10be6278c96a88a1207e0e2c0a4809a81db03b4b3489db01fe2afc35483d717162ae207fd6630da21d5c8dd40fd8da2598c27e40ed8da2039eb319116819b166400240cb87c2024205ac643168e1972056c2dd11360012055c00306f5028e1e48ac4812b1f2412e83ad144a24cc5388b1b0c460eb43e4883d136e09aa049d1cd163d01fe2f9809080c3317459140578472520a020c04104ea2d444d98b64808326ec06689ce807b1d4400787588063561c0738031017e132ca1892d12a760d8a018c0e514ce24f412a802e801312d40048172801b14d4006853527a24f4c028943517fe451a014c7150e2e19b433785ef007a0e3a010c6cf15ad002e363951f0015003e020802900421d243a580312c62000c5638aa301220f6417584e30d6e246453086970a72003c08b827d066e12d491887db08120dcc9d48b1c80630104014802100622a7c29c84e304fa12dca8384b50d622a742048a430b8a2a441ad40318122010401480210a7201841ec80a3001e045c02b8075006201040488749004200a429c806105d60f64349814b240a138c92d8038806318ac30f803080fb11cc5724075806a2c0a030cac30c3e1a4c03083f3034a2adc35b84e3239a2afc25b84b50b8a1ac42048a4906ce03b2030d34300b7138cb22959480af0e243eb8b6680831d2c0108ac50e922cbc0148aa100ae024402083f91609015e3a58749165e0084562802915422fc4582809100830bac594861f07b2052c00183232416297a01ac00314a900a604880210e921d2c38285392ad600a448684e32b2a108401a8041144e298402b82e9160e4aa43f7881f09362be2020c53909c656542108041144a281417494ab0762225c447885920b225c4510934307aa0e2c0a4814b037a286a020c61f07ba25a452f869302260b944ea86ad14b20104528846b14a501065f88a5508a6294a01ac705121a1d2c3a48021005214e4ab580912c62288c52e95f10c5600c63128ae5239a2c62014c5392ad6284c5628ac3158e00a416282c713b600c429c84e32b2a1084323861f158216f43d789708063003c091853909c65654ab586c90e0a194c2169343049e11d41a986ad0b5a5484017807504f900a629c84e32b2a108400781230e0a2434524956b14262b0c323861f158a0244364859f1582194c13b9343157211d4a508353018e1ab441885ad157e01f4a7683f501aa357c1818d4c804300a401085392685008629c802100620d94493874b2ad64fd460985fd006a1ab4a99403580424b04a9b83c102c60bd401492c92ad60b743a5803106ca016c04a89271826024c2ee809101fe00d44e98a05058e010201ac3650d5e1af427a818703060432010c00f006200a43a58021228e01fc03c91c92b3614e4b0286c705c24d0c3a2820d0c1a422c056891f01fa0182010c53900521c1401083ab0d0a04ac25b4021a1f2008401880290e961c1430687450cfe04ac2b3803501964a4c3be40218052156c08380290ab61584018874b0042058c9ad90f524ba1d12010d10101564a4c3be80ad0c0e06340108d32806300c42ad80b52582058ca9b40b58062156c01480b5020f492402881090d8e5a341d540b5806200a42ad856124961ccc26940aba1f2)) (q (ReplayFast.packedGroup 6 0x2c3c5948b032afa4f3c57284bb18922c6422b851108121a1c34a92030d7a1602013d6630e4e028c00e802701861aa427e83cf00da2922013c727004d028e39380832cc60f3c0d44027804e039a036c0a30122007460f85f300da0eb428894e914a1028e018801d14a9028600e8a5c813f0074524409bacd2274a041d663003a295a018c09f00622cb4001804c8063028cb348031000627a2018c09f014611f430191a5029214340418031156e2b9453a824108da221c54a4031814614340188003158500c6051847d0c3617f49e786fd013e0284431809b012200c412080c50d7e03443269675114a4c04148856d16310346051800315e903160628af515e62bc42db8358818b090437e864d2cea1154452902f260215b458b40a38106027c05088630136024400e803114a6294452e8a7308aa329c3108273114a0d64502881f0b6a4f7c21088672cd2143452d89d3205e2922050c09f0136020cb31809100622c54b318aef0c9a14cc56f8455003a295c2428b0f16aa5a6413988a5143a207c41e84952cae10842da93cf10ce2c3204fc09b0e8e598c00e809f2b72295a04fc08301361d1c00e96632b72128422d8a5c8137026c35495dd01361aa400e80ed149d026e2869669010600740189663082a294c528804d1492274c317824103c61caa041d5012cc60074abe80310122117cb3489d314ae1434524808314be294c29483ad0136573c026409ba5aa46944508149207e5a92041c50d08be18dc048801d27d21a0c8d283ad029259a41e789d314a62924041804c80f7403c39e8fea8063026c03d809f006101ee29d807a81370f24050809b0a1a0dac04f40a18136598c3558414813f29d46284031803a00c204dc07b003a143429d80308133044408740318062071a03dc3910a120f24305807b07aa4fac628409583c22a7a03dc3d500f602541e4837e812b5924811407baad60f24048801d079e00c6018804d803a298a018c3e11491002e061870b009a11a403d853f0a2e002c39396b10062437a03dc0c31622311c077400b8186013403d862b0a2e002c34886990d3612dc52f84d9014227345b18ad9170214a40a682c107662802005c0c32382223c82c8095159e002c5b14095a382223c82c8897102e145c31580c32976102425d84b50d62136452f9207288a147c4e6898d0a1658141d8814907aa476a018c04d018614d458885170a3e01ec38380950062470444b888f1132207c814876524724ad45678aad1746243452f4031809a030c29a8b110a2e147c03d87070d2219a434c869b096e00c452f84d905e60bc453a83390baa056c396832d114e58ac5ad409593622634326810101321a44878407b8c561c2c0ae95e100d2564c2858a5f075a2c4428f853b0d361c4c28b8753112e223c44c881f20521d94598969b00f6037c9d0897880f748e495a8a3725ae2ab2026c0c3009a4904573404d80f6223c82c90290e0e030c04a95072092489cae7814902b6147c04d86b1009a00c204dc88f20b240a444b885114be026c567898d15b24ad489290e7142a2a4c560934b2ca2277204dc3b123b60f34598409593522cdc5658317169a002e29d96050a16002c1ea814914be0ec48ed407b8186025425b84bb00f6311c20e89a9166e14a404f8acb014627d40a6809a81472b2c81e83b314be29d455380fd169a028629d800a813f578403483c514be40f44fa40958d0a1ac452f903d012a4904af789f4812b1ac4356870b013e0254569409f8d62026e52f94ab165101ee38380c3096e12ec6248c472766135ca5691a50062056c0ae807b0406297c04d89c717462b4a04dc70b012b00648c9407b95b22d345c0804d0c4a4e6452f4031923612da013c69f087d00760619669004e27ac01883af04822ca4311801d039601ec13587cb10f2556c57b407b860259a400e9405004e031404a8b1b014246ec39c873d0c621c0c03d401dacd2009c4f5809516362ca4311803104820ebc00e90b70b6a024457b88cf11390256b34802713d600c412083af003a024444e87ed0d52026a018c301003a0ca41bd80c52cd2009c4f58ac5014614340dd8b05163607340188095013e03446e4409f804e0c0467391dd1265025601380a3158a1434582803103760314b348301012a50149e2915310621af47cc4095804e028c562850d160a00c4b3489eb03762c6c0e68f132cc654048948f348063598c58885112a022b9a00ec0c5004e2a8400e8ac5014653f43029026803b009c55080c50d920284b3489eb06021c0c1d78241003a18c48dd86f70e7a1ce401885b52a9642dc5919405012a01ee162893305720aec837807b013d02560138b290c82072cb3489eb0c4609ac3e588790cc500c60138b2901421ce439e966913d609041d7803101ca289432380950fde041c9dd40e58d4e18c436480a12cd20c0407c911d01ca54e4a7890b72156409426480ea81f359a401389eb1652188c35386310e0603e459186410cbe21c43e2826b039654c4a99807b013e0ae2018c02716521c0c1809669014218c435382c5126603e459186410ade27ac31182410e021b240188ae7189621c41be845515ed03e60f28bd6803b009cb3489eb163618a400e85b5256e20ac4398b292afe2bda00ed669004e27ac58d8aa101f24adc3e3882b10e62ca4499934b003a2c8a07cd669004e) (ReplayFast.packedGroup 6 0x1c20a2c0f900b62c3c1d6800d20f60fbcaa98a5d02921a6c1da89e901822b94b7790a31969045e00a8b2c80a702440068525002a040c59640158122003429880f9022e4afc00a90bb0e5a19cc0a240158122045c00680150be62b0a00ac091022e4afc029800d0a6213e407c83ad15862b940e381e103ae02f435882ed20fe05cc00a84b6822f014c1948091001a14c407c8117114242ec3b18ae52a0e2c642b691932b920eb45878b53036227a40dd8af4822f014c048800d0a624ab48928116828b1454963883522d5045e5118c5d1641045608b84d480a7024454f83e7001a14c439380f9022a58f495a88a121761d8c0a280c300a600f47d983f714ba40f457281b113d1051608a963d01860dea08aca9f0122003429880f9022a4ad4a8388a10ec6096c58741158122003429880f9256a42ec5724071828a2b92006cb03022a003429d90ff001a0ca4038803d2b9901c6038800d865203e4596800d15860ab46548b2914ba139c92d400d865200345878b2d01f2030c5948af524822e44572411596062a7c08a95eb02e301c401e4115812229d436780f9022a29745968ac317462c3c9e8853509c6442413d85750079045653a8a5d01f204541d683b5296227a40ae8bda822b2a943488adb16520e14b7a971901f22cb458c86b30c4a4fc4afe864d0c9204545904145aa0e2c6209fc0f90c4a173ca838b74823f0f840e3411598ba28d2081c05b161d028e1f780a281e31c248de90430d5a47540d784e701e2178494040fba5ae2f6c02440af878a02ba07ac6c721b903a607a80e91aee060c7e840f59dca34fc0cd8ee881d3061c6b940c9977e46e45f040b7aaca286204cc091011f026c080810908a6049a041c2b32aa5011e0238435213244542a640419dc622cc7508ee322b23962010cb11016e044c2888120802b138c9d2813f028a42fc07a949d265203ec00a92e3020603244868c511fe100560a290bf027e001407d86b1036a51ec02080f509b2067c0018115002a139c1e083cb062655641bf8021031900560a290bf265251ec00a8083011e03a404c8090810700147fd8ced1b02088c1338082822b1ac438286c70e820454246829d11ca01240f1801481f7139c4ab40e994222062068c53d1ff1015e0b8811f01a1010607d86ed01ea4d4c89e8239008203a40f889d900ae24343778c7d02060dfa07ac4e703ca570c07a941283cb0514aac81b4831b012444d818d0bb2148c289820683c70eb456181e106360a020f0c3b313d103d607a86b1128a0cec1a2834111ca1f7c4ea86090c2a5d0209fc13f16b9077e1318be282d300f400240fb847204fc02040b9817203ea079d3d101e502ae0558fbe823f047c0b440178c6a0efc0a791d103be005c20b832b005e056478341d98c6a093417d940103b230ec1419318823f05c428a89fa80670bbc91480332631010e879811f008616fa057d697015d01ee03d901283bb144c866876326be0aba0edc0030181075e01c8a54827f1bac246813e83a74f9c8e041c98c3e16f405a41c7871222841d892fd225e40da0a8c1511115070e22b970c8383065c0e08085160907060018a5f0112065c1e2803d058a43bc57381bf147a225c51286470c3e0f141628ca1180a0a3c1498f671b2e505c4a793e1064d06fe28a8069160906f67f18ee7282e076a0ddc4590c9e2544b4841b98a564bca0d9c6c72531003e00784ac8353000c031416380b6058c43f94b115b6083a0b1cadb007a03fe1f682f52592016c96192df02c605640ae82dd01ae0124056800501fe17642898f052cfe3fda0ccc659013d06567d98d71032a39620cbc03d004d064e38991930d362932091c5230a262e9a019c033055643ba015c02b0046048c2c34191880e04b20a3c069003101260aa835e808311440a380488023004402040878022021a0c6c01104d10626008824a830b0044ba340198022006201cc011007105f6008891882f700441134177802229020bac01111e105c6008874282df00449834073802201ca0b5c0110f6d05a600889f282cf004416b4165802215da0afc0110d49056e008837282af00442eb40cf8022033a0aac0112355050e0088b568283004437c403d802200f209fc0110e9d04f60088b768277004458e41358022250a099c01113d904c60088ae8825f00444a3412d80222a8a095c0111561049e0088a26824300445a5411b80222d82089c01116dd04460088ab2821f0044592410d80222ad2085c011170904260088ac6820f00445a0410180222be207ec011166503e60088b2a81df00441e940ed80222982075c0111671039e0088b3c81cb004455440df802229aa06dc0111691034600889fc818b00445b640a3a2225b748d283ab08c61194050c2fd005d027e0088b1281370044583408980222cba02dc00f0a72488402d40838112036c16a80a880eb11649398897111e5bc4360406d8a26587c44b883d103e187c29093ef112619dc45f40638022018a02ac45504e501361fb8054806305648f3402785ba046a00ec343027e2aaa008d669003a00444f4401d803a000c04d80118186007401380310d5201b403a86230006297c02680110972102452986450106292c1208a590376027a041c01d2cc6294c32284590812020c37f886514b2107452884a10a22321c435406d8d5200c4b3180a1165a))) (q (q (ReplayFast.packedGroup 6 0x30452882f5018223f40608add05f61acc06083c5024601ec2da801715bd01ee32182a30a9501e600980c115d5018e00980c115d64b241ea80390182542c031801301820f140398ae1005a07649d785b5002d018ea858ae103921ab457186cd14ed013e29883d5094e1b3c22c853102920f54a5885070ce653dc45288a7103e1e84093807309c6126c0638421022a0672000c0c32a0e2964060804f007a0064000404f8c3a297c2e29507009e02f41d6807923e6160c20481cb118a0b140ea88710ec6018a03cc3ad0c3a20ac44a80638e2603b2029c6410f79012e95382812c020382024c52500de17e2015c04910fe04cc07e8643005603b403192d718ba0574048810f01361ae42988729114a21446409719027500ae048804910fe03f4015804b25c605ea025cc7d121900ae02483eb03510056537801508c2117402580bf0dbe00aa023c03d01f500b6011805b0efa240c0be8039054214a4016897b0c5647049038517112e136440b9283297500b6011817d005a00eca839241209206b449a81492326223c82c8479123e2a2401e8062805b05f401c82a110f646dc0064023805a008c006402d8efa5d3429982a080475d34321817d0072011c01d898110f644143478023114a25ec06080f1005a06b44ad8a5e808f25b45c9404589f2144cb3c403b875a051a01cc693014900b60be83b513d60d9c0c8402382fa00e41d888fe8027016c029803b0046011c50b816b0122286c093802d07da004c9a692d905ba5a5c9b18a1d0a4a470c0a78841024a1534058873d01923022016c01300a600b416e404385f6028201dc03b0026021416e4013802614ec87f801280770574051401380f2010c048907b0cae0fbc01d8013078a50140228047260a016c0d980f5078601cc0068cf11e6a09944f089e513c604ccab289d280f3010c0d980f5008e0f0c02d80731f11010e0488079078a004c011805b008e059c02180010e7a025c05781bc808701e41e280130046016c0238167010201ec28f80af008605b4aae92791dba36fc1828a0480f70f1400983d500b6011cabb86d900f50206011805b008e059c03c83c500260f540cf816d1436049c50e8a170292149492b970100f6287c26c85ab27c101e6011805b008e059c03c8f89008e016c2504079801a226c2cc85d902aa000c05b918c808f014c9208023024e025401e80810da2008c02d8079001a187c46d8a1d1436274450c864508b214840ee881d108221c424a84990a921534aad800301ba04e48c682cd2aca011a04ac02300b6020416e80cd05ba00340568049000a09b42ec956516fd02060ed800c80f30034061803d01ea573c02d81db05ba05940b4402d878a004e06a802d245202440078023001a004c32b8a19024e287450295651435004e016923b0d0a570412680812802003c3638741007a036403c8013293a058404a969726165dbc16186f5290a135206cc1a72452035c891931501a501e600780d5005a01e4039809102fe003c06a802d00f201cc91d82fd2b82024409286671b1644c477c40d5a9c200b63849401005a195c12991dd01ea00f417e81a7005e1a142739069082e0cf42088156805b058c011800d13a2049c01683b516fd00b60068023010202443638001007a035494886c70e8a049c50789d128022814173869b207a225c44a88510faa00b40f58a1f039a32041e38f2506222884197823b09924382016c6a1005903560078a1d00021ce48ec8a1901d214a48a18fda805b1c243638a87140a049c0a48745005a147c50b87a902ba286a040c0912802008caaa927125de0e9c96e83a50c0a096434282fd005e5b5497789d124e2281409383b5280207ac50f81cd1d223c940bc818b1d6e004c71d4079a80248ec17e8324808314840ee90ea8047008c01e81a1001900fe001800c8047030c02d802302ba578a011c00d00060a34040837b007e265448180d915de031c6b880d501ae46e48ec931500f2008c092804081b3265414692ed1ae2031c577403f812202041bd828d01b202b443d80c1007d0366040837b001a0a3406c804902fa076c01f40d9801a187c28983230e2201b444a8af7152e0a8452983e303de1684579402582960092019c0330181025691480d8802b094400a40198032075a040c0f501fd01c628881c2809f1a4c0c4402b8d9e00aa022c3ef0089009682f838d0bde1e0200ac0252bf500360408ac3001a01c41e08001009e00f2006c081002a2cb4561805b161e02541e289e9001a288c029c0f5018600f2006c0f900a6003428990c115e9025607c8a5d0d3602045618015165a016c04a888f21da01c40008015165a03e4006805b161e144c0488163153e014c7f1873d1f9e0f8c511955302925aac57a409580e2003407c87150e26144c09f40818102005402d8b2c810300540408a5d012a2cb2040c0710122003407c82e9020617bc2f6813f0a260202081c0f9001a02440389399111e43b482c8501161d0256470800d01220e1403880f9153e02541759261161d01c6048800d01f20eb4081838502960ec408b81e10072014c0a68b1924ae2b9405e8173033e016c587851300e243aa081c015165a003407c81450a26040a0a2c053022e2b0c07c80910d8e016c5878145144601c440e88e514ba0ed44f480c115ca49ac57a4071801a03e43b191c3245a) (ReplayFast.packedGroup 6 0x18441ff87790cc21d7c7d78119095e0412010c0910d8e005c31084a10212040404f802108aa14a409386572bb601cc04d912b006e20cc148810e80430f7463a805c802f04c4048801715d6016c0108ab700622b740a5803f0032003456f8073009100c601f8a510d36008455b800d0c3e005c57595f1142e57b454a83d9241a052429d850a8043005c0098aea802f0034048807d006201e4ac98131002e018c30f8adf0a56008454a803b2a290086098801700c601f417a80212bde2d7c02b407980fa57840184063800628c2018c09100fa2b742988063152a008450b92ad1142000c3b18adb0061018e098801715c21a640488a39174a2284039876301010086098801715c21a6430f864300fa52c462e83ad2dae2b8a00bc13100fa005c1ea809107ce2d7c9718a51152a1a6ca5892d718ba0eb40ae8ae315ba1ae42988b92802f0244001807d002e43fc28f808500c5005e39380210a7a04c4010851f2d3222843b188a5107a000c30f807d0062018c1e280170bb616d45ce82c501724f82031c13100ae1a6c5284057826201e44b340318262187c031807c804304c4041969911421d8c001861f0c8601f40408087003600c4010805706aa033a043c72702a62572040c0030262187c03e84e3092e018e00d807900c501f6040807d01e60244041c53115b901f655b81310122047c03e4081956e032c01f8131156e02040e38a50810320fc56f407b83f6006a03cca51039e04c2035c07900d605bc03d93f92d12027416c407b825201e60b794b106f600b403c956f02b200f4a478fbe80f305bca58837b005a01aca5792350106554c17e9249055200f403c82a926124c1415884251e4639646f28f4f03be001203cc16f296200b41bd828d19ca3a84373800501165952038ca05024e0ed44e8406b802605ba034c8c511ee122a011d4b106f6008c7df4055820204c402a812680c700e43894051959228a49578a62802b1c1432b887f07e20052027c69b2419012e322881f107a06aa023c0030031010e30f851303ba148498d40378c8215bc0a5862108ae01c44198817107a3014b2091e92cb2197412182470b821f3200cc3b1003100c601c8710805f14fc4b0401f9ae23ecc0ca818f03063a840288ee280370b4400680130036007c01795ee803f004c00d8b090182007c01c8013003600c40a4809115d614544c48afa8063004c00d91e7005f0bd4ba6401b803e00e430f80c10c86006c018802f07aa5384819809102920f9c5538aaf0a6214543b3402f878a00bc018c013078a0bd4a588bdb15ce06fcaf7809102920604582402f95ce06fcb098aa08037018c1e2801f0072006ca58802f2a16137c45087632c3e01a4018851524ce00da017c01b01220f14a5883d529c25af4819814929c20244321801f0c3e14c43b3868f0061006e00f83c5005e006c1ea889f29c2024435a83e4803700bc3218063078a007c01c861f2a16137c45087632dde499c0348afd15fe006c00b4037805a2bf457f88b90b6a005a017c01f007203041e2802f09be22843b1961f00d200c2017c3c507aa227c4bb401f818204c40098085005e007c1e280c1013609340488531008e052440c83d50112137c45090cd2242013c080401f805e007c04280c1006e044c090810d0086012c296811a809716d435d86430e52229400b883d02be1b2c08d829110fa19540e04043806e043401786bb0182048404281130c8602442988729114a20f45e6811a806f00bc04280630d2e00b402180370121010e048802d005e007c03180430b8a16d404280170189010e2e685c50b6a1acc34b853f04ba14c4b0688a30faa1f6441d86db00860b9c1f3833506d22d9c26d811910521e1c3ce89c9061d010e00b8a9c806f01ec45c83e70255007e00f802f802603f200fc0c102620f1406080850096004c3ab8621006e010c1ea80b50d66053c1e285b50b8a04f435681d126f2105c01781410166007c16293e08087004c1e2889f0122050408883e701a100de1e280c1010a012c01b92c9113e40cc0d38091028205240218177114a228441e90cd277a01c42da85c5018a105c0e840378c420f14060808500961acc321814f07aa42e49da80b5114a16d441e9659058a00dc28880c50d5a07449f0937901ed00de32183c50182018c042804b0d660f5485c88a5107a596440b8621016a17340098757010e00dc03c806b008e026c0a482fe80d7190c35990b9114620ec3ec85cd0d2e0e1412e83bb0fee004c98c8127025e04b4172836900d501e61ea8643078a097414694b101220dec0dc81a3026e04bc2e4404b8026042c08981211622190c22b85110c42082c40b883d23d24ef4b2c80a70b6a0b140e093e10772012c069815f056649d2031c0ed14be004c06080850122018c0188a6d115e2992031c013078a024403183d5113e298c1f38a4280c700e4009806314f61454b7789b5112e2a3440f86cb14f214bc14892630caa2832031c4df11421d8cb778a54802f1ab41e29379002d00c606080310d261a5c06f403180f2030401882f501222b742988a5100c604c2018c02d01822b7403c807b0b8a16d40608ae1029e1ab404081d126f200c41a640818d5a01e432180c1078a1a2417a82fb0102039c06f80e506ce01ec2da85bd002e036c083920f028630bc0758421114a11649e1408180f2)) (q (ReplayFast.packedGroup 6 0x6412e80910006489c000851f023d00260078009002a06a2004c01b0012004430f80bb0006014200ac0170016490ca0d84470c7602f4004801b002a117c49c88f70099006e00480170016006c59880192836102400e8a290c8e292ca838b1e803b005c00580192486506c22380bd0012006c598801500222a2cb2888f707722c9c1d680528037007400781a90012005400580170022490ca0d80bd15160924204844711ee0ee485883ad03960c7400d401d8012002c00380110c3e0ef453a80508037019458f4019801e06a200ac0f30015003e005800901e6054a005c009000e001458480050022187c01f80348013004430f80070012001401a9399112e2bb40088005002e187ca8393c901865a0a004d5cf002d001e00b80051576004430f8003244e541c01d8007157a064c44790290a762ae45648b8b0015001e00280f315750016003800f000a2af4004805b1591002600380050012004400b800f157a000c8e68a49157e13cc0618ac48013001cb5c8005802a0a8c0018011018600e401e801701820054321861f00120244b8c800529524fc401386b900c1001601e8017018200441d694b105ba065c038800507d2461c163950b13cd00260018011018600e401e8017018200543218013001e187c4b6802d06f64fc47e483ad033201ac048801f09c60fec004855900450026004856a802b000c0098017001e2c540d889ef0022298c81e801314c6005c0078b15036227bc008801516622df40494015912e214453181b113de1c2427591cd163e40e45d4840920d1003e00780370021003e00780071571003e0088513000e187c32284590a42010c02081dd005e04e440e8871002612545dc89f12ab6242c4878003086a088c52495652229001e01080110032000c00d80110c3e001c5778a53001e1a6c04883d502964832003c0030042006c1c280110c3e191422c801504ba03bc0039641112e4e6452b800f01220f540e240158122000c000801b002e004430f8453004a279450e801d07b22a6c43f80150079009600180250003005c00089d2804b006c00783d5003b052c008861f009d006600c80908037006c00e402180220e14023401d870a00740018184803b005c0088afb0c3e030c59888d7112e541c5a793c880370e14008804700fd00662928028802f006c0098003002200ac00c8021003a005c0488515029600c429780250f520f540078a568063016c577402b8042006c009805b1579008600b8011003a000c00d80130042069401840218022005c00e85150006006c00980190bf2223c87690c901210076001801b0026007400b80110c3e00d455d8b7b0d362bb4322802b00e62bf4250871903a6225c010811c8057016c00dc091002200ac321801b003a005c35a803513c640f4226888f157640a451c8a9915b65c645828b7d15fd00ae00b801d1612006c4f78091002214540018a6324e6223c8768045002214540018a6324e6223c8768897102e115c01780e315f62c542818075115a138c0a48a2908124b5c25c86a32e99006e00d802b003a2c2400b80110a2a000c564801914c61a6c30f8719111e43b4022cac90122052cb558afa8057006c00e80110c3e000c0158a55157600fe9cc888f20520e02015c0110056005a00dc0c3003500ae151868e8043088c22a80110c3e205c4568477087600842b6856f0ae23254206803d100e1b44ad6402188aa191430f86fb2c82231c0468466803b03cc001803b002e004430f809109420074af5906108da295c58a8aef036e14cc2da94a900ee2c4200ec17102a5004606180110e4e004c0108089000603b4a83813b02b6171400e812d2a2622249e48100803b00443938013004200f4a83815b10fe573c04c4011811203f4015801d114a20f400893bd002e541c0ad803e802302242da85bd002100ae044800301da1a5c07e86b30c8600f404f80f30122026c2988729114620ec022801b005604b401696432b1616d4008c011021d011604480fd013e0244271817b276a31ec09d401d97160402008c00301da022434b803d003a11a48de813b0b8a407c022853f00b64f44271851d01fa004480d883903f24ebc21c915f06da136a022c0890b8a04043228697013e019c5db8a4b10c203f40998409039656f405e842b00d1007608086450d9600f404480170c421154022809f0942406464a8c99003a03f42938b8b114a207c41e804b109e224c32a8126808b005c08086cb0112016c07980fd0136024400886b32d0e015437488a4803b16d4009801d237a04ec2e280c3011100feabf8100805f14fc27c8153005e011201bc0910a4a14fc0098153008900c6524869b142601b455c40298296144c0378028804303f400ec05b003a049c084809f0942007400b862101220404047805d0a5214ec645401d813e1284010801d007a21fc055401d802e024400e853b020211540d287050c4201cc04d912b1066205c238840909ce41a45d4401d8122195c01086c70e8a471400e85290201007601e84a10d8e1c147dd86e5003a05d2010c021006205c420c40318942008429d850f0122035c080809f076e049a010c021002e1884048808f07aa005c310828d034a0fc409781350202027c039809b025a115432285292256052c02c82eb106620dc0a88817103e20f4122824723d211c410489070152) (q (ReplayFast.packedGroup 2 0x541ea8b6900be002200ac005001e0044048800100262c2400389e30006295481e888f205259d4576400f8002490400b400b8002005c9208011000a001c00180010026002c0488b0914aa2a64b5e8594801700ec255400996021ae4afc8aec800f00040098017006601ec0604001802e0044003800b0012) (ReplayFast.packedGroup 1 0x34003800100260014008861f0122000c005800f1612278c52a8643207a225c447883d2052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32268 : (runProg 6 (evenMask 217) (s32268,get4 s32268 0) p32268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h40 h64 h74 h78 h79 h96 h103 h106 h107 h110 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have good : Claims4 f s32268 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R Z7820 u40 40),(R u1 Z7 1)⟩,⟨Z956,Z5191,Z956,Z956⟩,⟨(R u65 Z1689 65),(R Z6278 u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2739 117),(R (R (R Z7159 u40 40) u74 74) u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3858,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1123,(R Z5404 u120 120),Z1123,Z1123⟩,⟨Z1962,(R Z6638 u110 110),Z1962,Z1962⟩,⟨(R u121 Z2931 121),(R Z7291 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4320 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R (R Z5627 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2318,(R Z6886 u74 74),Z2318,Z2318⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7482 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z712,(R Z4951 u79 79),Z712,Z712⟩,⟨(R Z1445 u96 96),Z5861,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2581,(R Z7008 u64 64),Z2581,Z2581⟩,⟨Z3385,(R Z7661 u40 40),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,(R Z7852 u64 64),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R (R Z5242 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1765,Z6361,Z1765,Z1765⟩,⟨(R u53 Z2756 53),Z7185,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3882,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1158,(R (R Z5440 u32 32) u96 96),Z1158,Z1158⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6697 u64 64) u110 110),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2974 121),(R Z7352 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4428 u32 32) u96 96) u103 103),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1337 u74 74),(R (R (R Z5643 u32 32) u96 96) u120 120),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2403,Z6914,Z2403,Z2403⟩,⟨(R Z3207 u110 110),Z7520,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z765,(R (R (R Z4990 u32 32) u79 79) u96 96),Z765,Z765⟩,⟨Z1487,(R Z6014 u110 110),Z1487,Z1487⟩,⟨Z2635,(R Z7042 u74 74),Z2635,Z2635⟩,⟨Z3465,(R Z7687 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3759,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5309 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1851 68),Z6450,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2807 53),Z7225,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z281,(R Z4100 u79 79),Z281,Z281⟩,⟨Z1180,(R (R Z5516 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u107 Z2222 107),(R (R Z6747 u64 64) u74 74),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 (R u107 Z3028 107) 121),Z7411,(R u121 (R u107 Z3028 107) 121),(R u121 (R u107 Z3028 107) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4460 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1372,Z5691,Z1372,Z1372⟩,⟨Z2455,Z6937,Z2455,Z2455⟩,⟨Z3259,Z7567,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z845 65),(R Z5040 u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1532 78),(R Z6100 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2673,(R Z7079 u74 74),Z2673,Z2673⟩,⟨Z3506,(R Z7726 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3799,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1081,(R (R Z5350 u32 32) u96 96),Z1081,Z1081⟩,⟨(R u117 Z1907 117),Z6537,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2882 u40 40),(R Z7259 u40 40),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4212 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5592 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2268 u42 42),Z6836,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3086,Z7442,Z3086,Z3086⟩⟩,⟨⟨(R u78 Z680 78),(R Z4543 u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1392,(R Z5750 u103 103),Z1392,Z1392⟩,⟨Z2499,Z6973,Z2499,Z2499⟩,⟨Z3323,(R Z7621 u40 40),Z3323,Z3323⟩⟩,⟨⟨Z905,(R (R (R Z5116 u32 32) u96 96) u103 103),Z905,Z905⟩,⟨Z1569,(R Z6164 u74 74),Z1569,Z1569⟩,⟨(R Z2715 u120 120),(R Z7125 u74 74),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3582,(R Z7762 u64 64),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R (R Z7833 u40 40) u110 110),(R u1 Z12 1)⟩,⟨Z966,(R Z5204 u120 120),Z966,Z966⟩,⟨Z1712,Z6306,Z1712,Z1712⟩,⟨(R u117 Z2743 117),(R (R Z7166 u64 64) u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3862,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1127,(R Z5408 u120 120),Z1127,Z1127⟩,⟨(R Z1971 u110 110),(R (R Z6658 u40 40) u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2938 121),Z7298,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4359,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,(R (R Z5631 u32 32) u96 96),Z1305,Z1305⟩,⟨(R (R Z2342 u105 105) u110 110),(R Z6898 u74 74),(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7487 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z716,(R Z4963 u79 79),Z716,Z716⟩,⟨Z1469,Z5954,Z1469,Z1469⟩,⟨Z2601,(R Z7021 u64 64),Z2601,Z2601⟩,⟨Z3415,(R (R Z7674 u40 40) u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1790 u43 43),Z6394,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u53 Z2760 53),Z7190,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3886,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1163,Z5452,Z1163,Z1163⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6706 u64 64),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7368,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4443 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1341,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1341,Z1341⟩,⟨Z2410,Z6920,Z2410,Z2410⟩,⟨(R Z3232 u64 64),(R Z7527 u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R Z4999 u79 79),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨Z1498,(R Z6028 u64 64),Z1498,Z1498⟩,⟨Z2659,(R Z7050 u74 74),Z2659,Z2659⟩,⟨Z3472,Z7695,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5327 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),Z6486,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),(R Z7234 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z302,(R Z4112 u79 79),Z302,Z302⟩,⟨Z1189,(R (R Z5520 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u107 Z2233 107),(R Z6787 u40 40),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z3038 121),Z7423,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z599,(R (R Z4464 u32 32) u96 96),Z599,Z599⟩,⟨Z1376,Z5700,Z1376,Z1376⟩,⟨(R (R Z2475 u40 40) u64 64),Z6944,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3293,Z7579,Z3293,Z3293⟩⟩,⟨⟨Z859,(R Z5048 u79 79),Z859,Z859⟩,⟨(R u78 Z1536 78),(R Z6114 u74 74),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2679,(R (R Z7091 u74 74) u110 110),Z2679,Z2679⟩,⟨Z3531,(R Z7731 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3806,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1093,Z5357,Z1093,Z1093⟩,⟨Z1924,Z6549,Z1924,Z1924⟩,⟨(R u57 Z2914 57),(R Z7264 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4262 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1242 57),(R (R Z5596 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 (R u106 Z2272 106) 107),(R Z6847 u64 64),(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨Z3096,Z7450,Z3096,Z3096⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z4650,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1404,Z5821,Z1404,Z1404⟩,⟨(R Z2503 u110 110),Z6983,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3351,Z7630,Z3351,Z3351⟩⟩,⟨⟨Z914,(R (R (R Z5123 u32 32) u96 96) u120 120),Z914,Z914⟩,⟨Z1573,Z6193,Z1573,Z1573⟩,⟨(R u53 Z2721 53),(R Z7135 u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3589,(R Z7768 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R (R Z7838 u40 40) u110 110),(R u1 Z17 1)⟩,⟨Z970,Z5210,Z970,Z970⟩,⟨(R u106 Z1740 106),(R Z6328 u40 40),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2748 117),(R Z7170 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3874,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1131,(R (R Z5418 u32 32) u96 96),Z1131,Z1131⟩,⟨(R Z1976 u110 110),(R Z6666 u40 40),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2946,Z7310,Z2946,Z2946⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4372 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1313,(R (R Z5635 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2350,Z6902,Z2350,Z2350⟩,⟨(R Z3179 u64 64),(R Z7506 u40 40),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z720,(R (R (R (R Z4980 u32 32) u79 79) u96 96) u103 103),Z720,Z720⟩,⟨Z1473,Z5970,Z1473,Z1473⟩,⟨Z2607,(R (R Z7026 u40 40) u64 64),Z2607,Z2607⟩,⟨Z3422,(R Z7678 u110 110),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3737,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5262 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1818,Z6406,Z1818,Z1818⟩,⟨(R u117 Z2784 117),(R Z7196 u40 40),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z256 78),(R (R (R Z4069 u32 32) u79 79) u96 96),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1169,Z5486,Z1169,Z1169⟩,⟨(R u106 Z2176 106),(R Z6725 u40 40),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7392 u110 110),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4448 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1349,(R (R Z5651 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2417,(R Z6928 u110 110),Z2417,Z2417⟩,⟨Z3237,(R Z7540 u40 40),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z5009 u79 79) u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1507,Z6061,Z1507,Z1507⟩,⟨Z2663,(R Z7056 u74 74),Z2663,Z2663⟩,⟨Z3493,Z7703,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3780,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),(R (R Z5340 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),Z6494,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2822 53),Z7239,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4138 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1203 u32 32),Z5570,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u107 (R Z2237 u105 105) 107),Z6803,(R u107 (R Z2237 u105 105) 107),(R u107 (R Z2237 u105 105) 107)⟩,⟨Z3052,(R Z7430 u110 110),Z3052,Z3052⟩⟩,⟨⟨(R Z621 u14 14),(R Z4472 u103 103),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1381,(R Z5730 u103 103),Z1381,Z1381⟩,⟨Z2485,Z6956,Z2485,Z2485⟩,⟨(R (R Z3312 u96 96) u120 120),Z7595,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z887,(R (R Z5060 u32 32) u96 96),Z887,Z887⟩,⟨(R u78 Z1546 78),(R Z6129 u74 74),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2689,(R Z7105 u74 74),Z2689,Z2689⟩,⟨Z3548,Z7738,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3827,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1108,(R Z5368 u103 103),Z1108,Z1108⟩,⟨(R Z1945 u40 40),(R Z6565 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2920 57),(R Z7277 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4272 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2280 106),(R (R Z6870 u40 40) u110 110),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3100,Z7458,Z3100,Z3100⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),Z4727,(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨(R Z1419 u32 32),Z5837,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6991 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3357,Z7641,Z3357,Z3357⟩⟩,⟨⟨Z935,Z5130,Z935,Z935⟩,⟨Z1597,(R Z6218 u110 110),Z1597,Z1597⟩,⟨(R u53 Z2726 53),(R Z7143 u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3595,(R (R Z7786 u40 40) u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R (R Z7842 u40 40) u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z1749 106),(R Z6348 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2752 117),Z7176,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3878,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1137,(R (R Z5435 u32 32) u96 96),Z1137,Z1137⟩,⟨(R Z2001 u40 40),(R (R Z6671 u40 40) u64 64),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u57 Z2951 57),Z7344,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z505,Z4411,Z505,Z505⟩,⟨Z1325,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1325,Z1325⟩,⟨(R (R Z2370 u14 14) u42 42),Z6908,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3183,Z7512,Z3183,Z3183⟩⟩,⟨⟨Z724,(R (R (R Z4986 u32 32) u79 79) u96 96),Z724,Z724⟩,⟨Z1479,Z5986,Z1479,Z1479⟩,⟨Z2611,Z7034,Z2611,Z2611⟩,⟨Z3428,(R Z7683 u110 110),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3745,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),Z5285,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),(R Z6426 u40 40),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2788 117),(R Z7201 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4076 u79 79),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1176,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1176,Z1176⟩,⟨(R u106 (R (R Z2186 u74 74) u105 105) 106),(R (R Z6742 u40 40) u74 74),(R u106 (R (R Z2186 u74 74) u105 105) 106),(R u106 (R (R Z2186 u74 74) u105 105) 106)⟩,⟨(R u57 Z3010 57),Z7402,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1367,(R Z5661 u103 103),Z1367,Z1367⟩,⟨(R u107 Z2433 107),Z6932,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3245,(R Z7555 u40 40),Z3245,Z3245⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5032 u79 79) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1523 u14 14) u32 32),(R Z6086 u110 110),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2668,(R Z7073 u74 74),Z2668,Z2668⟩,⟨Z3500,(R (R Z7719 u40 40) u110 110),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3789,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1069 117),(R (R Z5346 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1885 53),Z6526,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2866,(R Z7247 u64 64),Z2866,Z2866⟩⟩,⟨⟨Z334,(R Z4148 u103 103),Z334,Z334⟩,⟨Z1211,Z5585,Z1211,Z1211⟩,⟨Z2242,(R Z6823 u40 40),Z2242,Z2242⟩,⟨(R Z3074 u64 64),Z7435,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4524 u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1388,(R Z5737 u103 103),Z1388,Z1388⟩,⟨Z2489,(R Z6965 u40 40),Z2489,Z2489⟩,⟨(R (R Z3316 u96 96) u120 120),Z7602,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z897,(R (R Z5089 u32 32) u96 96),Z897,Z897⟩,⟨Z1565,(R (R Z6146 u40 40) u74 74),Z1565,Z1565⟩,⟨Z2706,(R Z7116 u74 74),Z2706,Z2706⟩,⟨Z3575,(R (R Z7755 u40 40) u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3832,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,(R Z5372 u103 103),Z1116,Z1116⟩,⟨(R Z1950 u40 40),(R Z6597 u64 64),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z2927 57),(R (R Z7282 u40 40) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4303,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1277 121),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,(R Z6882 u64 64),Z2295,Z2295⟩,⟨Z3104,(R (R Z7475 u40 40) u110 110),Z3104,Z3104⟩⟩,⟨⟨Z708,(R Z4934 u79 79),Z708,Z708⟩,⟨(R Z1441 u96 96),(R Z5843 u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7000 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3375,(R Z7654 u40 40),Z3375,Z3375⟩⟩,⟨⟨Z943,(R Z5141 u103 103),Z943,Z943⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6232 u64 64),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u53 Z2735 53),(R (R Z7152 u40 40) u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3603,(R Z7795 u64 64),Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R Z7821 u40 40),(R u1 Z8 1)⟩,⟨Z958,Z5193,Z958,Z958⟩,⟨(R u65 Z1692 65),Z6286,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2740 117),(R (R Z7160 u40 40) u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3859,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1124,Z5405,Z1124,Z1124⟩,⟨Z1963,Z6642,Z1963,Z1963⟩,⟨(R u121 Z2932 121),(R Z7292 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4324,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1299,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1299,Z1299⟩,⟨Z2319,(R Z6889 u74 74),Z2319,Z2319⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7483 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z713,(R Z4952 u79 79),Z713,Z713⟩,⟨(R Z1446 u96 96),Z5866,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2582,(R Z7010 u40 40),Z2582,Z2582⟩,⟨Z3410,(R Z7666 u64 64),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1787 u43 43),Z6362,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u53 Z2757 53),Z7186,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3883,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1160,(R (R Z5441 u32 32) u96 96),Z1160,Z1160⟩,⟨(R Z2078 u103 103),(R (R Z6698 u64 64) u110 110),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7361 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4440 u32 32) u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1338 u74 74),(R (R Z5644 u32 32) u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2404,Z6915,Z2404,Z2404⟩,⟨(R Z3208 u110 110),(R Z7521 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z767,(R Z4994 u79 79),Z767,Z767⟩,⟨Z1495,Z6018,Z1495,Z1495⟩,⟨Z2645,(R Z7044 u74 74),Z2645,Z2645⟩,⟨Z3469,(R Z7691 u40 40),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3760,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5314 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),Z6453,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2808 53),(R Z7226 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z290,(R Z4104 u79 79),Z290,Z290⟩,⟨Z1181,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1181,Z1181⟩,⟨(R u107 Z2223 107),(R Z6758 u40 40),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z3029 121),Z7412,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4461 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1373,Z5693,Z1373,Z1373⟩,⟨Z2458,(R Z6940 u40 40),Z2458,Z2458⟩,⟨Z3260,Z7575,Z3260,Z3260⟩⟩,⟨⟨(R u65 Z849 65),(R Z5041 u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1533,(R Z6102 u74 74),Z1533,Z1533⟩,⟨Z2675,(R Z7080 u74 74),Z2675,Z2675⟩,⟨Z3527,(R Z7728 u110 110),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3800,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1087,(R (R Z5351 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u117 Z1914 117),Z6541,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7261 u110 110),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4236,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5593 u32 32) u96 96),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u107 (R u106 Z2269 106) 107),Z6837,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨Z3088,(R Z7443 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u78 Z681 78),(R Z4548 u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1393,(R Z5751 u103 103),Z1393,Z1393⟩,⟨Z2500,(R Z6976 u40 40),Z2500,Z2500⟩,⟨Z3331,(R (R Z7622 u40 40) u64 64),Z3331,Z3331⟩⟩,⟨⟨Z908,(R (R Z5119 u32 32) u96 96),Z908,Z908⟩,⟨Z1570,(R (R Z6166 u64 64) u74 74),Z1570,Z1570⟩,⟨Z2716,(R Z7126 u74 74),Z2716,Z2716⟩,⟨Z3583,(R Z7763 u110 110),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R Z7834 u40 40),(R u1 Z13 1)⟩,⟨Z967,Z5205,Z967,Z967⟩,⟨(R Z1734 u42 42),Z6309,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2744 117),(R (R Z7167 u74 74) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3866,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1128,Z5409,Z1128,Z1128⟩,⟨(R Z1972 u110 110),(R Z6661 u40 40),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2941 121),(R Z7303 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4369 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1310,(R (R Z5632 u32 32) u96 96),Z1310,Z1310⟩,⟨(R (R Z2344 u105 105) u110 110),(R Z6899 u74 74),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,⟨Z3158,(R Z7488 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z717,(R (R (R Z4966 u32 32) u79 79) u96 96),Z717,Z717⟩,⟨Z1470,(R Z5958 u74 74),Z1470,Z1470⟩,⟨Z2602,(R (R Z7023 u40 40) u110 110),Z2602,Z2602⟩,⟨Z3417,(R Z7675 u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),Z5250,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u107 Z1799 107),(R Z6398 u64 64),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u53 Z2761 53),Z7191,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4060 u79 79),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1164,(R (R Z5460 u103 103) u120 120),Z1164,Z1164⟩,⟨(R Z2082 u120 120),(R Z6708 u64 64),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2979 121),(R Z7385 u40 40),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4444 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1344,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1344,Z1344⟩,⟨Z2411,Z6921,Z2411,Z2411⟩,⟨(R Z3233 u64 64),(R Z7530 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z5000 u79 79),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1499,(R Z6030 u74 74),Z1499,Z1499⟩,⟨Z2660,(R Z7051 u74 74),Z2660,Z2660⟩,⟨Z3488,(R Z7696 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5329 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),(R Z6490 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2819 53),Z7235,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z303,(R Z4116 u79 79),Z303,Z303⟩,⟨Z1192,Z5529,Z1192,Z1192⟩,⟨(R u107 Z2234 107),(R Z6792 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 (R u107 Z3039 107) 121),Z7425,(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨Z615,(R (R Z4466 u32 32) u96 96),Z615,Z615⟩,⟨Z1377,Z5705,Z1377,Z1377⟩,⟨(R Z2477 u64 64),(R Z6945 u64 64),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3296,(R Z7582 u40 40),Z3296,Z3296⟩⟩,⟨⟨Z864,(R (R Z5053 u79 79) u120 120),Z864,Z864⟩,⟨(R u78 Z1543 78),(R Z6118 u74 74),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2681,(R Z7093 u74 74),Z2681,Z2681⟩,⟨Z3534,(R Z7732 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3808,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1098,Z5361,Z1098,Z1098⟩,⟨Z1931,(R Z6553 u110 110),Z1931,Z1931⟩,⟨(R u57 Z2916 57),(R Z7266 u40 40),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4263 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1248 57),(R (R Z5597 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2274 107),Z6854,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3097,(R Z7452 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z4652,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1409,Z5822,Z1409,Z1409⟩,⟨(R Z2506 u110 110),(R Z6986 u40 40),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3352,(R Z7631 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z915,(R (R Z5124 u32 32) u96 96),Z915,Z915⟩,⟨Z1590,Z6206,Z1590,Z1590⟩,⟨(R u53 Z2722 53),(R (R Z7136 u64 64) u74 74),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3591,(R (R Z7783 u40 40) u110 110),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R (R (R Z7839 u40 40) u64 64) u110 110),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R (R Z5222 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z1743 106),Z6338,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2749 117),(R (R Z7171 u64 64) u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3875,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1132,Z5428,Z1132,Z1132⟩,⟨Z1995,(R Z6668 u40 40),Z1995,Z1995⟩,⟨(R u57 Z2947 57),Z7330,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4376,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1315,(R (R Z5636 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2351,Z6903,Z2351,Z2351⟩,⟨(R Z3180 u64 64),(R Z7508 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z721,(R (R (R Z4983 u32 32) u79 79) u96 96),Z721,Z721⟩,⟨Z1474,Z5974,Z1474,Z1474⟩,⟨Z2608,(R Z7030 u64 64),Z2608,Z2608⟩,⟨Z3424,Z7679,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3738,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5263 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),Z6409,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2785 117),(R Z7198 u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z262 78),(R (R (R Z4070 u32 32) u79 79) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1172,Z5492,Z1172,Z1172⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),(R Z6730 u64 64),(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,⟨(R u57 Z3000 57),(R Z7397 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4449 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1358,(R (R Z5652 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2421,Z6929,Z2421,Z2421⟩,⟨Z3242,(R Z7551 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z5010 u79 79) u103 103),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1509,Z6074,Z1509,Z1509⟩,⟨Z2665,(R (R Z7062 u40 40) u74 74),Z2665,Z2665⟩,⟨Z3495,(R Z7704 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3782,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,(R Z6509 u40 40),Z1871,Z1871⟩,⟨(R u117 Z2843 117),(R Z7242 u40 40),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4139 u32 32) u96 96),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1207 u32 32),Z5574,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u107 (R Z2238 u105 105) 107),(R Z6805 u64 64),(R u107 (R Z2238 u105 105) 107),(R u107 (R Z2238 u105 105) 107)⟩,⟨Z3067,Z7431,Z3067,Z3067⟩⟩,⟨⟨(R Z624 u14 14),Z4490,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1384,(R Z5731 u103 103),Z1384,Z1384⟩,⟨Z2486,(R Z6958 u64 64),Z2486,Z2486⟩,⟨(R Z3313 u96 96),(R Z7596 u64 64),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨Z888,(R (R Z5075 u32 32) u96 96),Z888,Z888⟩,⟨(R Z1548 u96 96),(R Z6130 u74 74),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2690,(R Z7107 u74 74),Z2690,Z2690⟩,⟨Z3550,(R Z7740 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3828,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1113,(R (R Z5369 u103 103) u120 120),Z1113,Z1113⟩,⟨(R Z1946 u40 40),(R Z6568 u64 64),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u57 Z2921 57),(R (R Z7279 u40 40) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4284,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2281 106),(R Z6871 u40 40),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3101,(R Z7460 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R (R Z4908 u32 32) u79 79) u96 96),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R Z1420 u32 32),Z5838,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6992,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3359,(R Z7642 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z938,Z5131,Z938,Z938⟩,⟨(R (R Z1600 u79 79) u96 96),Z6222,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u53 Z2728 53),(R (R Z7144 u64 64) u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3596,(R Z7790 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R Z7848 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R (R Z5239 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z1752 106),Z6350,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2753,Z7179,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z212 65),Z3879,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1143,(R (R Z5436 u32 32) u96 96),Z1143,Z1143⟩,⟨Z2003,(R (R Z6672 u40 40) u64 64),Z2003,Z2003⟩,⟨(R u57 Z2953 57),(R Z7347 u40 40),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z514,(R (R Z4422 u32 32) u96 96),Z514,Z514⟩,⟨Z1329,(R (R Z5640 u32 32) u96 96),Z1329,Z1329⟩,⟨(R (R Z2371 u14 14) u42 42),Z6910,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨Z3199,(R Z7516 u40 40),Z3199,Z3199⟩⟩,⟨⟨Z725,(R (R (R (R Z4987 u32 32) u79 79) u96 96) u120 120),Z725,Z725⟩,⟨Z1481,Z5989,Z1481,Z1481⟩,⟨Z2613,(R Z7035 u64 64),Z2613,Z2613⟩,⟨Z3441,(R (R Z7684 u64 64) u110 110),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3749,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,Z5290,Z1018,Z1018⟩,⟨(R u4 Z1834 4),Z6430,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2789 117),Z7205,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4080 u79 79) u103 103),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1177,(R (R Z5513 u32 32) u96 96),Z1177,Z1177⟩,⟨(R (R u106 (R (R Z2187 u74 74) u105 105) 106) u110 110),(R Z6743 u74 74),(R (R u106 (R (R Z2187 u74 74) u105 105) 106) u110 110),(R (R u106 (R (R Z2187 u74 74) u105 105) 106) u110 110)⟩,⟨(R u57 Z3012 57),(R Z7405 u40 40),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1368,Z5684,Z1368,Z1368⟩,⟨(R u107 Z2439 107),Z6934,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3246,(R (R Z7556 u40 40) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u1 Z823 1),(R Z5034 u79 79),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1524 u14 14) u32 32),Z6090,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2670,(R (R Z7076 u40 40) u74 74),Z2670,Z2670⟩,⟨Z3501,(R Z7720 u40 40),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3793,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1070,(R (R Z5347 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u53 Z1888 53),Z6528,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2872,(R Z7251 u40 40),Z2872,Z2872⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4201 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1229 u96 96),(R (R (R Z5587 u32 32) u96 96) u103 103),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2264 u42 42) u43 43),Z6827,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,⟨(R Z3075 u64 64),(R Z7438 u40 40),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4528 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1389,(R Z5740 u103 103),Z1389,Z1389⟩,⟨Z2490,Z6968,Z2490,Z2490⟩,⟨Z3317,Z7603,Z3317,Z3317⟩⟩,⟨⟨Z899,(R (R Z5102 u32 32) u96 96),Z899,Z899⟩,⟨Z1566,(R (R Z6148 u40 40) u74 74),Z1566,Z1566⟩,⟨Z2707,(R (R Z7117 u64 64) u74 74),Z2707,Z2707⟩,⟨Z3577,(R Z7756 u40 40),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3835,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1118,Z5396,Z1118,Z1118⟩,⟨Z1951,(R Z6598 u64 64),Z1951,Z1951⟩,⟨(R u57 Z2928 57),(R Z7287 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z384,Z4308,Z384,Z384⟩,⟨(R u121 Z1279 121),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2299,(R Z6883 u64 64),Z2299,Z2299⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7476 u40 40),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z709,(R Z4938 u79 79),Z709,Z709⟩,⟨(R Z1442 u96 96),Z5854,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7003 u40 40),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3376,Z7657,Z3376,Z3376⟩⟩,⟨⟨Z950,Z5165,Z950,Z950⟩,⟨(R (R Z1604 u79 79) u96 96),Z6253,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u53 Z2736 53),(R Z7156 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3613,(R Z7796 u64 64),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R (R Z7822 u40 40) u64 64),(R u1 Z9 1)⟩,⟨Z961,(R (R Z5195 u32 32) u96 96),Z961,Z961⟩,⟨(R u65 Z1698 65),Z6298,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2741 117),(R (R Z7161 u40 40) u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3860,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1125,Z5406,Z1125,Z1125⟩,⟨Z1966,(R Z6654 u40 40),Z1966,Z1966⟩,⟨(R u121 Z2934 121),Z7295,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z410,(R Z4328 u103 103),Z410,Z410⟩,⟨Z1300,(R (R Z5629 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2320,(R Z6892 u74 74),Z2320,Z2320⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7485 u64 64) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z714,(R (R (R Z4953 u32 32) u79 79) u96 96),Z714,Z714⟩,⟨Z1447,Z5872,Z1447,Z1447⟩,⟨Z2585,(R Z7015 u64 64),Z2585,Z2585⟩,⟨Z3412,(R Z7667 u40 40),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R (R Z5244 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1788,(R Z6377 u40 40),Z1788,Z1788⟩,⟨(R u53 Z2758 53),(R Z7187 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z225,Z3884,Z225,Z225⟩,⟨Z1161,(R (R Z5442 u32 32) u96 96),Z1161,Z1161⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6700 u64 64) u110 110),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2976 121),(R Z7364 u40 40),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4441 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1339 u74 74),(R (R Z5645 u32 32) u96 96),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2405,(R Z6916 u64 64),Z2405,Z2405⟩,⟨(R Z3209 u110 110),Z7522,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4995 u79 79),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1496,Z6022,Z1496,Z1496⟩,⟨Z2646,(R (R Z7047 u40 40) u74 74),Z2646,Z2646⟩,⟨Z3470,(R Z7693 u110 110),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3761,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5316 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1854 68),(R Z6470 u40 40),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2809 53),Z7229,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z296,(R (R Z4106 u79 79) u120 120),Z296,Z296⟩,⟨Z1182,(R (R Z5518 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u107 Z2224 107),Z6762,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z3036 121),(R Z7417 u40 40),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4462 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1374,Z5695,Z1374,Z1374⟩,⟨Z2461,(R Z6942 u110 110),Z2461,Z2461⟩,⟨Z3263,Z7576,Z3263,Z3263⟩⟩,⟨⟨(R u65 Z851 65),(R Z5042 u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u78 Z1534 78),(R Z6106 u74 74),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2677,(R (R Z7081 u64 64) u74 74),Z2677,Z2677⟩,⟨Z3528,(R (R Z7729 u64 64) u110 110),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3801,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,Z5355,Z1088,Z1088⟩,⟨(R u117 Z1917 117),(R Z6545 u40 40),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R Z2884 u40 40) u64 64),Z7262,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4243,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1235,Z1235⟩,⟨(R u107 (R u106 Z2270 106) 107),(R Z6838 u64 64),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨Z3091,Z7444,Z3091,Z3091⟩⟩,⟨⟨(R u78 Z686 78),Z4624,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1394,(R Z5752 u103 103),Z1394,Z1394⟩,⟨(R Z2501 u110 110),Z6979,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3337,(R Z7628 u110 110),Z3337,Z3337⟩⟩,⟨⟨Z911,(R (R Z5120 u32 32) u96 96),Z911,Z911⟩,⟨Z1571,(R (R Z6168 u64 64) u74 74),Z1571,Z1571⟩,⟨(R Z2717 u120 120),(R (R Z7127 u64 64) u74 74),(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3585,(R (R Z7765 u64 64) u110 110),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R (R Z7836 u40 40) u64 64),(R u1 Z14 1)⟩,⟨Z968,Z5207,Z968,Z968⟩,⟨(R Z1736 u42 42),Z6322,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2745 117),(R (R Z7168 u74 74) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3868,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1129,Z5411,Z1129,Z1129⟩,⟨(R Z1974 u110 110),(R Z6662 u40 40),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2943 121),Z7304,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z436 u74 74) u105 105),(R (R Z4370 u32 32) u96 96),(R (R Z436 u74 74) u105 105),(R (R Z436 u74 74) u105 105)⟩,⟨Z1311,(R (R Z5633 u32 32) u96 96),Z1311,Z1311⟩,⟨(R (R Z2346 u105 105) u110 110),(R (R Z6900 u64 64) u74 74),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨Z3177,Z7503,Z3177,Z3177⟩⟩,⟨⟨Z718,(R Z4976 u79 79),Z718,Z718⟩,⟨Z1471,Z5962,Z1471,Z1471⟩,⟨Z2605,(R Z7024 u40 40),Z2605,Z2605⟩,⟨Z3418,(R Z7676 u40 40),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),Z5251,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u107 Z1805 107),(R Z6400 u64 64),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u53 Z2762 53),Z7193,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4064 u79 79),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1165,(R Z5461 u103 103),Z1165,Z1165⟩,⟨(R u57 Z2100 57),(R Z6712 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7386 u40 40),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4446 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1346,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1346,Z1346⟩,⟨Z2415,Z6923,Z2415,Z2415⟩,⟨(R Z3234 u64 64),(R Z7535 u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z5005 u79 79) u103 103),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1500,Z6042,Z1500,Z1500⟩,⟨Z2661,(R (R Z7052 u64 64) u74 74),Z2661,Z2661⟩,⟨Z3489,(R Z7699 u40 40),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),Z5334,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),(R Z6492 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2820 53),Z7236,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z304,Z4124,Z304,Z304⟩,⟨Z1195,(R (R Z5538 u103 103) u120 120),Z1195,Z1195⟩,⟨(R u107 Z2235 107),Z6794,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u121 Z3040 121),(R Z7428 u40 40),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z618,(R (R Z4468 u32 32) u96 96),Z618,Z618⟩,⟨Z1378,Z5706,Z1378,Z1378⟩,⟨(R (R Z2478 u40 40) u64 64),Z6947,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3302,Z7586,Z3302,Z3302⟩⟩,⟨⟨Z882,(R Z5055 u79 79),Z882,Z882⟩,⟨Z1544,(R Z6122 u74 74),Z1544,Z1544⟩,⟨Z2683,(R Z7095 u74 74),Z2683,Z2683⟩,⟨Z3546,(R Z7735 u40 40),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3823,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1101,Z5362,Z1101,Z1101⟩,⟨Z1941,Z6557,Z1941,Z1941⟩,⟨(R u57 Z2917 57),(R Z7272 u40 40),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4264 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1265 121),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2275 107),(R Z6855 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3098,(R Z7455 u40 40),Z3098,Z3098⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z4699,(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1410,Z5826,Z1410,Z1410⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6989,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,(R Z7632 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z916,(R (R Z5125 u32 32) u96 96),Z916,Z916⟩,⟨Z1592,(R Z6210 u40 40),Z1592,Z1592⟩,⟨(R u53 Z2724 53),(R (R Z7139 u40 40) u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3593,(R Z7784 u40 40),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z7840 u40 40),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),Z5232,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1744,Z6342,Z1744,Z1744⟩,⟨(R u117 Z2750 117),(R (R Z7172 u64 64) u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3876,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1134,(R (R Z5431 u32 32) u96 96),Z1134,Z1134⟩,⟨(R Z1998 u40 40),(R (R Z6669 u40 40) u64 64),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 Z2948 57),(R Z7337 u40 40),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4380 u103 103),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1316,(R (R Z5637 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2356,Z6905,Z2356,Z2356⟩,⟨(R Z3181 u64 64),Z7510,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z722,(R (R (R Z4984 u32 32) u79 79) u96 96),Z722,Z722⟩,⟨Z1475,Z5978,Z1475,Z1475⟩,⟨Z2609,(R Z7031 u110 110),Z2609,Z2609⟩,⟨Z3425,(R Z7681 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3739,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5264 u103 103) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),Z6422,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2786 117),Z7199,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z263 78),(R (R (R Z4071 u32 32) u79 79) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1174,Z5506,Z1174,Z1174⟩,⟨(R (R u106 (R (R Z2184 u74 74) u105 105) 106) u110 110),(R Z6733 u74 74),(R (R u106 (R (R Z2184 u74 74) u105 105) 106) u110 110),(R (R u106 (R (R Z2184 u74 74) u105 105) 106) u110 110)⟩,⟨(R u57 Z3001 57),Z7399,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4451 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1363,(R (R Z5659 u103 103) u120 120),Z1363,Z1363⟩,⟨(R u107 Z2428 107),Z6930,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3243,(R (R Z7553 u40 40) u110 110),Z3243,Z3243⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5011 u79 79) u103 103),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1518,(R Z6077 u40 40),Z1518,Z1518⟩,⟨Z2666,(R Z7066 u74 74),Z2666,Z2666⟩,⟨Z3496,Z7710,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3784,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1065 117),(R (R Z5344 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1874 53),(R Z6510 u40 40),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2845 117),Z7245,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4140 u32 32) u96 96),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R Z1208 u32 32),(R Z5582 u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u107 (R Z2239 u105 105) 107),Z6816,(R u107 (R Z2239 u105 105) 107),(R u107 (R Z2239 u105 105) 107)⟩,⟨Z3072,Z7432,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z631 78),Z4502,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1386,(R Z5733 u103 103),Z1386,Z1386⟩,⟨Z2487,Z6959,Z2487,Z2487⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7599 u40 40),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z890,(R Z5077 u103 103),Z890,Z890⟩,⟨Z1553,(R Z6142 u74 74),Z1553,Z1553⟩,⟨Z2694,(R Z7109 u74 74),Z2694,Z2694⟩,⟨Z3566,(R Z7747 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3829,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1114,(R Z5370 u103 103),Z1114,Z1114⟩,⟨(R Z1947 u40 40),(R Z6577 u40 40),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u57 Z2922 57),(R Z7280 u40 40),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4288,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1274 121),(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2282 106),(R Z6872 u40 40),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3102,(R Z7468 u40 40),Z3102,Z3102⟩⟩,⟨⟨Z706,(R (R (R Z4924 u32 32) u79 79) u96 96),Z706,Z706⟩,⟨Z1424,(R Z5839 u120 120),Z1424,Z1424⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6997 u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3372,(R Z7646 u40 40),Z3372,Z3372⟩⟩,⟨⟨Z940,Z5135,Z940,Z940⟩,⟨(R Z1601 u96 96),Z6226,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u53 Z2729 53),(R (R Z7146 u40 40) u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3601,(R Z7791 u110 110),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,(R (R Z7850 u64 64) u110 110),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R (R Z5240 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z1755 106),Z6354,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2754 53),(R Z7182 u40 40),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3880,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,(R (R Z5437 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2067,(R Z6690 u110 110),Z2067,Z2067⟩,⟨(R u57 Z2955 57),Z7350,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4424 u32 32) u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1335 u74 74),(R (R Z5641 u32 32) u96 96),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z6911 u40 40),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨(R Z3205 u110 110),(R Z7518 u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z731,(R (R (R Z4988 u32 32) u79 79) u96 96),Z731,Z731⟩,⟨Z1484,Z6002,Z1484,Z1484⟩,⟨Z2623,(R Z7036 u64 64),Z2623,Z2623⟩,⟨Z3443,Z7685,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3756,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z5293,Z1023,Z1023⟩,⟨(R u4 Z1838 4),Z6442,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2805 u120 120),(R Z7209 u40 40),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4092 u79 79),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1178,(R (R Z5514 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u107 Z2220 107),(R Z6745 u74 74),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z3026 121),Z7408,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4458 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1369,Z5685,Z1369,Z1369⟩,⟨(R (R Z2451 u79 79) u103 103),Z6935,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3247,Z7564,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z840 65),(R Z5035 u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6094,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2671,(R Z7077 u74 74),Z2671,Z2671⟩,⟨Z3503,(R Z7721 u40 40),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3794,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1076,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1076,Z1076⟩,⟨(R u117 Z1903 117),(R Z6530 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2880 u40 40) u64 64),Z7255,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4202 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5590 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R Z2266 u42 42) u43 43),(R Z6828 u64 64),(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨Z3084,(R Z7440 u110 110),Z3084,Z3084⟩⟩,⟨⟨(R u78 Z635 78),(R Z4532 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1390,(R Z5744 u103 103),Z1390,Z1390⟩,⟨Z2497,(R Z6970 u64 64),Z2497,Z2497⟩,⟨Z3319,(R (R Z7619 u40 40) u110 110),Z3319,Z3319⟩⟩,⟨⟨Z901,Z5112,Z901,Z901⟩,⟨Z1567,(R (R Z6154 u74 74) u110 110),Z1567,Z1567⟩,⟨(R Z2713 u120 120),(R Z7119 u74 74),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3578,(R Z7757 u40 40),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3837,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1119,Z5398,Z1119,Z1119⟩,⟨Z1954,(R Z6600 u64 64),Z1954,Z1954⟩,⟨(R u57 Z2929 57),(R (R Z7289 u64 64) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z387,(R (R Z4317 u32 32) u96 96),Z387,Z387⟩,⟨(R u121 Z1280 121),(R (R Z5625 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2308,(R Z6884 u74 74),Z2308,Z2308⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7477 u40 40),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z710,(R (R (R Z4939 u32 32) u79 79) u96 96),Z710,Z710⟩,⟨(R Z1443 u96 96),Z5855,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2560,(R Z7005 u110 110),Z2560,Z2560⟩,⟨Z3382,Z7658,Z3382,Z3382⟩⟩,⟨⟨Z952,Z5176,Z952,Z952⟩,⟨Z1659,Z6266,Z1659,Z1659⟩,⟨(R u117 Z2737 117),(R (R Z7157 u64 64) u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3620,(R (R Z7807 u40 40) u64 64),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3639,(R Z7831 u64 64),(R u1 Z10 1)⟩,⟨Z964,Z5202,Z964,Z964⟩,⟨(R Z1706 u105 105),Z6302,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u117 Z2742 117),(R (R (R Z7162 u40 40) u64 64) u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z175,Z3861,Z175,Z175⟩,⟨Z1126,Z5407,Z1126,Z1126⟩,⟨Z1969,(R (R Z6657 u40 40) u110 110),Z1969,Z1969⟩,⟨(R u121 Z2936 121),Z7296,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4344,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,(R (R Z5630 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2321,(R (R Z6895 u40 40) u74 74),Z2321,Z2321⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7486,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z715,(R Z4954 u79 79),Z715,Z715⟩,⟨Z1461,Z5914,Z1461,Z1461⟩,⟨Z2598,(R Z7016 u40 40),Z2598,Z2598⟩,⟨Z3413,(R Z7672 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R (R Z5245 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1789 u43 43),(R Z6378 u40 40),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u53 Z2759 53),Z7189,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z228,Z3885,Z228,Z228⟩,⟨Z1162,Z5451,Z1162,Z1162⟩,⟨(R (R Z2080 u103 103) u120 120),Z6702,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u121 Z2977 121),Z7367,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z546,(R (R Z4442 u32 32) u96 96),Z546,Z546⟩,⟨(R Z1340 u74 74),(R (R Z5646 u32 32) u96 96),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2409,Z6917,Z2409,Z2409⟩,⟨Z3211,(R Z7525 u40 40),Z3211,Z3211⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4998 u79 79) u120 120),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1497,(R Z6026 u64 64),Z1497,Z1497⟩,⟨Z2649,(R (R Z7049 u74 74) u110 110),Z2649,Z2649⟩,⟨Z3471,Z7694,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3762,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),Z5325,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1857 68),(R Z6478 u110 110),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2810 53),(R Z7232 u40 40),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z301,(R (R Z4108 u79 79) u120 120),Z301,Z301⟩,⟨Z1186,(R (R Z5519 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u107 Z2225 107),(R Z6763 u64 64),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 (R u107 Z3037 107) 121),Z7421,(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4463 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1375,Z5699,Z1375,Z1375⟩,⟨Z2467,Z6943,Z2467,Z2467⟩,⟨Z3291,(R Z7577 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u65 Z854 65),(R Z5044 u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1535,(R Z6110 u74 74),Z1535,Z1535⟩,⟨Z2678,(R (R Z7089 u40 40) u74 74),Z2678,Z2678⟩,⟨Z3530,Z7730,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3803,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1090,Z5356,Z1090,Z1090⟩,⟨(R Z1919 u103 103),(R Z6546 u40 40),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R Z2885 u40 40) u64 64),Z7263,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4261 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1239 57),(R (R Z5595 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 (R u106 Z2271 106) 107),(R Z6842 u40 40),(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨Z3095,(R Z7449 u110 110),Z3095,Z3095⟩⟩,⟨⟨(R u78 Z692 78),Z4639,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1398,Z5818,Z1398,Z1398⟩,⟨(R Z2502 u110 110),(R Z6981 u64 64),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3341,(R (R Z7629 u64 64) u110 110),Z3341,Z3341⟩⟩,⟨⟨Z913,(R (R Z5121 u32 32) u96 96),Z913,Z913⟩,⟨Z1572,Z6174,Z1572,Z1572⟩,⟨(R Z2718 u120 120),(R (R Z7131 u40 40) u74 74),(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3586,(R Z7767 u64 64),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R (R Z7837 u40 40) u110 110),(R u1 Z15 1)⟩,⟨Z969,(R (R Z5209 u32 32) u96 96),Z969,Z969⟩,⟨(R Z1737 u42 42),(R Z6326 u40 40),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u117 Z2747 117),(R (R (R Z7169 u64 64) u74 74) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3873,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1130,(R Z5412 u120 120),Z1130,Z1130⟩,⟨(R Z1975 u110 110),(R Z6664 u40 40),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 (R Z2945 u105 105) 121),(R Z7306 u64 64),(R u121 (R Z2945 u105 105) 121),(R u121 (R Z2945 u105 105) 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4371 u32 32) u96 96),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1312,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1312,Z1312⟩,⟨(R Z2347 u105 105),Z6901,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3178,Z7504,Z3178,Z3178⟩⟩,⟨⟨Z719,(R (R (R Z4979 u32 32) u79 79) u96 96),Z719,Z719⟩,⟨Z1472,Z5966,Z1472,Z1472⟩,⟨Z2606,(R Z7025 u40 40),Z2606,Z2606⟩,⟨Z3420,(R (R Z7677 u40 40) u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),Z5256,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1814 u103 103),Z6402,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2763 53),Z7195,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4068 u79 79),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1167,Z5485,Z1167,Z1167⟩,⟨(R u57 Z2102 57),Z6719,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2981 121),(R (R Z7387 u40 40) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4447 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1347,(R (R Z5650 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2416,(R Z6926 u40 40),Z2416,Z2416⟩,⟨(R Z3235 u64 64),Z7537,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z5008 u79 79) u103 103) u120 120),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1505,Z6046,Z1505,Z1505⟩,⟨Z2662,(R Z7053 u74 74),Z2662,Z2662⟩,⟨Z3491,(R Z7701 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),Z5337,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1863 68),Z6493,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2821 53),(R Z7237 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z310,(R (R Z4137 u32 32) u96 96),Z310,Z310⟩,⟨Z1198,(R Z5539 u103 103),Z1198,Z1198⟩,⟨(R u107 (R Z2236 u105 105) 107),(R Z6800 u40 40),(R u107 (R Z2236 u105 105) 107),(R u107 (R Z2236 u105 105) 107)⟩,⟨(R u121 (R u107 Z3041 107) 121),Z7429,(R u121 (R u107 Z3041 107) 121),(R u121 (R u107 Z3041 107) 121)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4470 u103 103),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1379,(R Z5725 u103 103),Z1379,Z1379⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6953 u40 40),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨(R Z3311 u120 120),(R Z7587 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z885,(R Z5056 u79 79),Z885,Z885⟩,⟨(R u78 Z1545 78),(R Z6126 u74 74),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2684,(R (R Z7101 u40 40) u74 74),Z2684,Z2684⟩,⟨Z3547,(R Z7737 u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3826,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1103,(R Z5367 u103 103),Z1103,Z1103⟩,⟨Z1942,Z6561,Z1942,Z1942⟩,⟨(R u57 Z2918 57),(R Z7274 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4268,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z5601 u32 32) u96 96) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2279 106),(R Z6868 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3099,(R Z7457 u110 110),Z3099,Z3099⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4714 u120 120),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1415 u32 32),Z5835,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6990,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,(R Z7637 u40 40),Z3355,Z3355⟩⟩,⟨⟨Z917,(R (R Z5126 u32 32) u96 96),Z917,Z917⟩,⟨Z1594,(R Z6212 u40 40),Z1594,Z1594⟩,⟨(R u53 Z2725 53),(R (R Z7141 u74 74) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3594,(R Z7785 u40 40),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R (R Z7841 u40 40) u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R (R Z5235 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z1746 106),(R Z6346 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2751 117),Z7173,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3877,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1135,Z1135⟩,⟨(R Z2000 u40 40),(R (R Z6670 u40 40) u64 64),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u57 Z2950 57),(R Z7342 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z493,(R Z4406 u120 120),Z493,Z493⟩,⟨Z1319,(R (R Z5638 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2362,Z6906,Z2362,Z2362⟩,⟨(R Z3182 u64 64),(R Z7511 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z723,(R (R (R Z4985 u32 32) u79 79) u96 96),Z723,Z723⟩,⟨Z1476,Z5982,Z1476,Z1476⟩,⟨Z2610,(R (R Z7033 u64 64) u110 110),Z2610,Z2610⟩,⟨Z3427,(R Z7682 u110 110),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3741,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5265 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),(R Z6425 u40 40),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2787 117),Z7200,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z264,(R (R (R Z4072 u32 32) u79 79) u96 96),Z264,Z264⟩,⟨Z1175,(R (R Z5509 u32 32) u96 96),Z1175,Z1175⟩,⟨(R (R u106 (R (R Z2185 u74 74) u105 105) 106) u110 110),(R Z6734 u74 74),(R (R u106 (R (R Z2185 u74 74) u105 105) 106) u110 110),(R (R u106 (R (R Z2185 u74 74) u105 105) 106) u110 110)⟩,⟨(R u57 Z3003 57),Z7401,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4452 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1364,(R Z5660 u103 103),Z1364,Z1364⟩,⟨Z2430,(R Z6931 u64 64),Z2430,Z2430⟩,⟨Z3244,(R Z7554 u40 40),Z3244,Z3244⟩⟩,⟨⟨Z811,(R Z5029 u79 79),Z811,Z811⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6078 u40 40),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2667,(R Z7070 u74 74),Z2667,Z2667⟩,⟨Z3498,(R Z7712 u40 40),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3787,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1067 117),(R (R Z5345 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),(R Z6512 u40 40),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2847 117),Z7246,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4144,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1209,(R Z5583 u120 120),Z1209,Z1209⟩,⟨(R u107 (R Z2241 u105 105) 107),Z6820,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R Z3073 u64 64),(R Z7433 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4504,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1387,(R Z5736 u103 103),Z1387,Z1387⟩,⟨Z2488,Z6964,Z2488,Z2488⟩,⟨(R (R Z3315 u96 96) u120 120),(R Z7601 u110 110),(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨Z895,Z5085,Z895,Z895⟩,⟨Z1564,(R (R Z6145 u40 40) u74 74),Z1564,Z1564⟩,⟨Z2696,(R (R Z7112 u40 40) u74 74),Z2696,Z2696⟩,⟨Z3574,(R Z7753 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3830,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1115,(R Z5371 u103 103),Z1115,Z1115⟩,⟨(R Z1948 u40 40),(R Z6578 u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z2926 57),(R Z7281 u40 40),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4291,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1276 121),(R (R (R Z5605 u32 32) u96 96) u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2284 106),(R (R Z6873 u40 40) u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3103,(R Z7474 u40 40),Z3103,Z3103⟩⟩,⟨⟨Z707,(R Z4925 u79 79),Z707,Z707⟩,⟨Z1435,Z5841,Z1435,Z1435⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6998,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3373,(R Z7651 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z941,Z5136,Z941,Z941⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6230 u64 64),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u53 Z2732 53),(R (R Z7151 u64 64) u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3602,(R (R Z7793 u64 64) u110 110),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R (R Z7851 u64 64) u110 110),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R (R Z5241 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1761,Z6358,Z1761,Z1761⟩,⟨(R u53 Z2755 53),(R Z7184 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3881,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1157,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1157,Z1157⟩,⟨Z2071,(R Z6694 u110 110),Z2071,Z2071⟩,⟨(R u121 Z2973 121),Z7351,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z517 u43 43),(R (R (R Z4426 u32 32) u96 96) u103 103),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1336,(R (R Z5642 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2401,(R Z6913 u110 110),Z2401,Z2401⟩,⟨Z3206,Z7519,Z3206,Z3206⟩⟩,⟨⟨Z758,(R (R (R Z4989 u32 32) u79 79) u96 96),Z758,Z758⟩,⟨Z1485,(R Z6006 u40 40),Z1485,Z1485⟩,⟨Z2634,(R Z7037 u74 74),Z2634,Z2634⟩,⟨Z3445,(R Z7686 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨(R u53 Z1027 53),Z5296,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),(R Z6448 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,(R Z7221 u40 40),Z2806,Z2806⟩⟩,⟨⟨Z277,(R Z4096 u79 79),Z277,Z277⟩,⟨Z1179,(R (R Z5515 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u107 Z2221 107),(R Z6746 u74 74),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z3027 121),(R Z7410 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4459 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1370,(R Z5689 u120 120),Z1370,Z1370⟩,⟨Z2454,Z6936,Z2454,Z2454⟩,⟨Z3258,(R Z7566 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z843 65),(R Z5037 u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1531,(R Z6098 u64 64),Z1531,Z1531⟩,⟨Z2672,(R (R Z7078 u74 74) u110 110),Z2672,Z2672⟩,⟨Z3505,(R (R Z7722 u40 40) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3797,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1079,(R (R Z5349 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u117 Z1905 117),Z6533,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2881 u64 64),(R Z7256 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4204 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5591 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2267 u43 43),(R Z6833 u40 40),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3085,Z7441,Z3085,Z3085⟩⟩,⟨⟨(R Z651 u79 79),(R Z4536 u103 103),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1391,(R (R Z5748 u103 103) u120 120),Z1391,Z1391⟩,⟨Z2498,Z6971,Z2498,Z2498⟩,⟨Z3321,(R Z7620 u40 40),Z3321,Z3321⟩⟩,⟨⟨Z903,(R (R Z5115 u32 32) u96 96),Z903,Z903⟩,⟨Z1568,(R Z6162 u74 74),Z1568,Z1568⟩,⟨(R Z2714 u120 120),(R (R Z7122 u40 40) u74 74),(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3581,(R (R Z7758 u40 40) u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3854,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1120,Z5403,Z1120,Z1120⟩,⟨Z1957,(R Z6630 u40 40),Z1957,Z1957⟩,⟨(R u121 Z2930 121),Z7290,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4318 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1282,(R (R Z5626 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2316,(R Z6885 u74 74),Z2316,Z2316⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7478 u40 40) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z711,(R (R Z4948 u79 79) u120 120),Z711,Z711⟩,⟨Z1444,Z5860,Z1444,Z1444⟩,⟨Z2576,Z7006,Z2576,Z2576⟩,⟨Z3384,(R Z7659 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z954,Z5184,Z954,Z954⟩,⟨(R u1 Z1663 1),(R Z6270 u40 40),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2738 117),(R (R Z7158 u40 40) u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3632,(R (R Z7819 u40 40) u110 110),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32268 ok32268)
