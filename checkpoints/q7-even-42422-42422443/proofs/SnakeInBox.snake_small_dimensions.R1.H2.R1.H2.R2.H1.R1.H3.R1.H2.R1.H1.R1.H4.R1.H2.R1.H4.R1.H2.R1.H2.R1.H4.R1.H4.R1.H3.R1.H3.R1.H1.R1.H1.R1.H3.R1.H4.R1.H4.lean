import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s40529 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2023655) (lf 8559964868217642598414) (lf 90117)) (node (lf 34636831121423) (lf 86869740339205) (lf 7969885253729721565240) (lf 34636831121423)) (node (lf 1126004372998013082) (lf 774706003366477854) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 103367511432038939215151174) (lf 1022421578413490188) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 1646737) (lf 3211543) (lf 8560009907512451268628) (lf 1646737)) (node (lf 88255274414891845003001860) (lf 8321941509) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161584323) (lf 837764097012875308) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451407) (lf 1022405086678351898) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 2214731789) (lf 3440975) (lf 8191246163922941165590) (lf 2214731789)) (node (lf 12550758539) (lf 8926494832) (lf 12550758539) (lf 12550758539)) (node (lf 14564335817) (lf 927843783054671926) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563297027211302) (lf 1022431476434206768) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214797333) (lf 3539327) (lf 8191210140623480274976) (lf 2214797333)) (node (lf 797232803100295312) (lf 116553870131228) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8781650092566125297862) (lf 954876379156611150) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523751535) (lf 8117234002149041668108) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 1204357) (lf 1040507) (lf 8117288046444081840142) (lf 1204357)) (node (lf 88521357615247) (lf 1035922481221517356) (lf 8560262135479863541828) (lf 88521357615247)) (node (lf 368669) (lf 7600896314765679738910) (lf 368669) (lf 368669)) (node (lf 9076798002144061571222) (lf 1022408384407977998) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 11476787339) (lf 3277089) (lf 8191237155624174780436) (lf 11476787339)) (node (lf 30239724216359) (lf 112159112429644) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377215173) (lf 810743598760230958) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967087265) (lf 1022439171539320858) (lf 14967087265) (lf 14967087265))) (node (node (lf 7674638256168252850316) (lf 3391835) (lf 7305631313796454940698) (lf 7674638256168252850316)) (node (lf 1062946280693907620) (lf 86867458637852) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1679437) (lf 8322236470) (lf 1679437) (lf 1679437)) (node (lf 13282160193960348811304) (lf 1022431477373730878) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7969822190145161576596) (lf 102258473926661) (lf 8560280130087163756576) (lf 7969822190145161576596)) (node (lf 1482805) (lf 102262903357468) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 8486466160781729382484) (lf 14027432137) (lf 14027432137)) (node (lf 13577312605488510992432) (lf 6789122472035066576908) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 1351813) (lf 3293443) (lf 7969885230639977381902) (lf 1351813)) (node (lf 122606218043535) (lf 95665028186119) (lf 8191345279398627213400) (lf 122606218043535)) (node (lf 8523341871) (lf 954849988461625374) (lf 8523341871) (lf 8523341871)) (node (lf 14564384969) (lf 1130488178797658132) (lf 14564384969) (lf 14564384969))) (node (node (lf 774698310208405636) (lf 3408175) (lf 6789095455934860443670) (lf 774698310208405636)) (node (lf 2751782949) (lf 116557159055444) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768226848774) (lf 1035923579323858990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1712289) (lf 1130522264463933472) (lf 1712289) (lf 1712289))) (node (node (lf 46732801187861) (lf 3457383) (lf 8191210137324945391642) (lf 46732801187861)) (node (lf 97318524510375) (lf 1035922479140667420) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724033677) (lf 963872580879171642) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133264657432618) (lf 1022439174492110918) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 102265185853586) (lf 9060433948) (lf 8117396146029278461990) (lf 102265185853586)) (node (lf 9002839869819446395028) (lf 113257214492700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133264076869) (lf 8486529212276024311894) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007219) (lf 8191147079233580695564) (lf 2007219) (lf 2007219)))) (node (node (node (lf 204817) (lf 3244301) (lf 5903651739295679725588) (lf 204817)) (node (lf 10805829777) (lf 98964972896308) (lf 10805829777) (lf 10805829777)) (node (lf 12819218590) (lf 1035914784170360862) (lf 12819218590) (lf 12819218590)) (node (lf 68725718605909) (lf 1022405086409916438) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 113810124972175) (lf 3375425) (lf 8191093041535610290198) (lf 113810124972175)) (node (lf 15637749925) (lf 8456454149) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 927840487741177908) (lf 5436416071) (lf 5436416071)) (node (lf 107598382910851810972958756) (lf 1044959919126413348) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 84023517438318590189256710) (lf 3449251) (lf 8191102054232423186464) (lf 84023517438318590189256710)) (node (lf 8781505959783715651726) (lf 95665967710236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232238784527) (lf 954875279644983372) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941613) (lf 1044959923018727518) (lf 1941613) (lf 1941613))) (node (node (lf 51129505521685) (lf 774706006386376734) (lf 8191210149419573297200) (lf 51129505521685)) (node (lf 11511025036863824265240) (lf 125351037190172) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 134705007206597) (lf 125352782200932) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852564565) (lf 5682263785514463297550) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 90119) (lf 2023641) (lf 7305604285601620901902) (lf 90119)) (node (lf 34636696870935) (lf 783720902088310828) (lf 8191327247407931654200) (lf 34636696870935)) (node (lf 483373) (lf 783713200205316126) (lf 483373) (lf 483373)) (node (lf 122610110881943) (lf 1022435872064864268) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 7379454317793767374980) (lf 3326231) (lf 8117315071340380995604) (lf 7379454317793767374980)) (node (lf 125905692565667) (lf 9060728886) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 963864886579478572) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232641437727) (lf 1022413882771505178) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 5436088337) (lf 3244369) (lf 8117540252421261557782) (lf 5436088337)) (node (lf 3288703013) (lf 8926511228) (lf 3288703013) (lf 3288703013)) (node (lf 1663051) (lf 102263037575222) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 1022439173015715888) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5972959257) (lf 8926396423) (lf 8117450185926272122912) (lf 5972959257)) (node (lf 97318323159184) (lf 126450682740764) (lf 97318323159184) (lf 97318323159184)) (node (lf 8781650092566125265038) (lf 963883577471844430) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927759) (lf 7674521151578461880332) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1335435) (lf 14020088513050675347548) (lf 7969741115451901263886) (lf 1335435)) (node (lf 105014166282391) (lf 94567060602924) (lf 8117504250012521594950) (lf 105014166282391)) (node (lf 8389042221) (lf 7896125284738862252062) (lf 8389042221) (lf 8389042221)) (node (lf 1777753) (lf 1130507969604599822) (lf 1777753) (lf 1777753))) (node (node (lf 7453250302387237781643) (lf 3227941) (lf 7969930269934786052116) (lf 7453250302387237781643)) (node (lf 88859811084653856798556166) (lf 112158642372613) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 95665833558062) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827025) (lf 1022408385615937568) (lf 1827025) (lf 1827025))) (node (node (lf 1812127763) (lf 3539291) (lf 8191075029336124031002) (lf 1812127763)) (node (lf 1062946280693858444) (lf 86869740339228) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 51132727140365) (lf 125352782102582) (lf 51132727140365) (lf 51132727140365)) (node (lf 15638257833) (lf 1022439173955239998) (lf 15638257833) (lf 15638257833))) (node (node (lf 50031738724379) (lf 112155286536197) (lf 8117396144929766834212) (lf 50031738724379)) (node (lf 3825639445) (lf 963882476215304220) (lf 3825639445) (lf 3825639445)) (node (lf 5839167571) (lf 1026937269984641108) (lf 5839167571) (lf 5839167571)) (node (lf 974965) (lf 7674566187574735667212) (lf 974965) (lf 974965)))) (node (node (node (lf 188423) (lf 3482023) (lf 8191291195521168441358) (lf 188423)) (node (lf 8191210140627843104918) (lf 95666438127662) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216705591) (lf 963857189192777758) (lf 69823216705591) (lf 69823216705591)) (node (lf 14564368537) (lf 1022413882368851988) (lf 14564368537) (lf 14564368537))) (node (node (lf 918828891648401540) (lf 3424565) (lf 8117261029244364079126) (lf 918828891648401540)) (node (lf 3288670245) (lf 117655261069319) (lf 3288670245) (lf 3288670245)) (node (lf 127008023060679) (lf 95665968349230) (lf 127008023060679) (lf 127008023060679)) (node (lf 843875) (lf 1130525562998865952) (lf 843875) (lf 843875))) (node (node (lf 83418980840616371656237060) (lf 3391851) (lf 8191291202118238208026) (lf 83418980840616371656237060)) (node (lf 97318524477583) (lf 810743593928343580) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 102262903619642) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941707) (lf 1022438075651555408) (lf 1941707) (lf 1941707))) (node (node (lf 18143888236565) (lf 126452897726492) (lf 8191210143922015158310) (lf 18143888236565)) (node (lf 34638441930791) (lf 116554273030172) (lf 34638441930791) (lf 34638441930791)) (node (lf 51132995510293) (lf 117656066588758) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023603) (lf 8191210129628363997196) (lf 2023603) (lf 2023603)))) (node (node (node (lf 598041) (lf 3211535) (lf 7674539170375017906196) (lf 598041)) (node (lf 3422904355) (lf 98964973010996) (lf 3422904355) (lf 3422904355)) (node (lf 4228325425) (lf 783720896786710572) (lf 4228325425) (lf 4228325425)) (node (lf 68725718605853) (lf 1022413882503069718) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 113811198697611) (lf 3293509) (lf 7010555464011580047382) (lf 113811198697611)) (node (lf 1400875) (lf 1035953267681312868) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 954862085505450036) (lf 5973286981) (lf 5973286981)) (node (lf 134705812644037) (lf 1022424878693253158) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 118208171548823) (lf 3391869) (lf 8117360113933724549152) (lf 118208171548823)) (node (lf 3288719405) (lf 927840484519739420) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644899552838074382) (lf 112158508269644) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194605) (lf 7674485122781442850828) (lf 7584194605) (lf 7584194605))) (node (node (lf 1946329101) (lf 837756401169678366) (lf 8117504237917893689392) (lf 1946329101)) (node (lf 1531963) (lf 8456454172) (lf 1531963) (lf 1531963)) (node (lf 8117540287063797563540) (lf 126452293927014) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007253) (lf 8191020979543525720078) (lf 2007253) (lf 2007253))))) (node (node (node (node (lf 155659) (lf 2007225) (lf 8191048001141289992206) (lf 155659)) (node (lf 52231030431771) (lf 837764097616855084) (lf 8191291221909447508030) (lf 52231030431771)) (node (lf 3959857181) (lf 810734801861902366) (lf 3959857181) (lf 3959857181)) (node (lf 122609976631447) (lf 1022398488803180558) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 1812062219) (lf 3277083) (lf 7231952420594004721684) (lf 1812062219)) (node (lf 125906229469349) (lf 1026922978548154426) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926090784102505085681668) (lf 94566456442924) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038159) (lf 1022424877887946778) (lf 14967038159) (lf 14967038159))) (node (node (lf 11879456911) (lf 3490133) (lf 8560280124589605617686) (lf 11879456911)) (node (lf 90673421184014633310388236) (lf 783713199668314140) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107521091) (lf 954876376337989686) (lf 6107521091) (lf 6107521091)) (node (lf 9076870067985174806694) (lf 1022425979412856888) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12416393367) (lf 94560953008135) (lf 7969930276531855818784) (lf 12416393367)) (node (lf 3691405347) (lf 918836583665713180) (lf 3691405347) (lf 3691405347)) (node (lf 62127843418129) (lf 113258019897422) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449731119) (lf 5903651734897633214476) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1597603) (lf 14093884496544902529086) (lf 7674638246268285353998) (lf 1597603)) (node (lf 122608365609119) (lf 95666437537838) (lf 8560262136579375169606) (lf 122608365609119)) (node (lf 4228341815) (lf 7822347315643144585246) (lf 4228341815) (lf 4228341815)) (node (lf 12691760790363645214744) (lf 1022435872199081998) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 81000833945388945089052676) (lf 3162407) (lf 8117540251321749930004) (lf 81000833945388945089052676)) (node (lf 127005338443943) (lf 113257214492679) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834058006599) (lf 918829989817319470) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 1022421579755667488) (lf 1810649) (lf 1810649))) (node (node (lf 14161191059) (lf 3514795) (lf 8191102050933888303130) (lf 14161191059)) (node (lf 26941189316623) (lf 94561624227868) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 8456634422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909421) (lf 1022431477776384068) (lf 909421) (lf 909421))) (node (node (lf 85231410240267290920763402) (lf 113258757996572) (lf 8191327236412815376420) (lf 85231410240267290920763402)) (node (lf 101716973740197) (lf 112157702848540) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 1026937271729553492) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 8560009903114404757516) (lf 974899) (lf 974899)))) (node (node (node (lf 1237127) (lf 3178761) (lf 8560289127390813863950) (lf 1237127)) (node (lf 1318945) (lf 98959670804487) (lf 1318945) (lf 1318945)) (node (lf 34638307647519) (lf 86868935524382) (lf 34638307647519) (lf 34638307647519)) (node (lf 52233044189211) (lf 1022425976996937748) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 43433863553039) (lf 3178809) (lf 6789122477532624715798) (lf 43433863553039)) (node (lf 7046832169) (lf 117656804884566) (lf 7046832169) (lf 7046832169)) (node (lf 127008023109831) (lf 98964502659124) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892579) (lf 1022421580024102948) (lf 1892579) (lf 1892579))) (node (node (lf 810731505810817156) (lf 3408241) (lf 8560289133987883630618) (lf 810731505810817156)) (node (lf 96218744414351) (lf 927837185984806940) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 1035930177198932026) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958091) (lf 1022438076188426328) (lf 1958091) (lf 1958091))) (node (node (lf 15944730714125) (lf 9060614172) (lf 7010591507102250238000) (lf 15944730714125)) (node (lf 30239992635415) (lf 116556554731548) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530389) (lf 125352647884890) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859795) (lf 8191246158425383026700) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1253511) (lf 3326223) (lf 6789122476433113088020) (lf 1253511)) (node (lf 11476983971) (lf 112159112134710) (lf 11476983971) (lf 11476983971)) (node (lf 466977) (lf 783720901484331052) (lf 466977) (lf 466977)) (node (lf 68725718491165) (lf 1022425977131155478) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 7600842263877932630150) (lf 3227975) (lf 7969822184643240591382) (lf 7600842263877932630150)) (node (lf 11745468587) (lf 125353252061284) (lf 11745468587) (lf 11745468587)) (node (lf 7047159881) (lf 98964368736308) (lf 7047159881) (lf 7047159881)) (node (lf 9003074085041039229092) (lf 1022438072832983078) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 963853893275631750) (lf 3506557) (lf 7969822190140798730272) (lf 963853893275631750)) (node (lf 3288719377) (lf 1026919677798285340) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967751) (lf 1035940072937799756) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389501005) (lf 5682263784414951669772) (lf 8389501005) (lf 8389501005))) (node (node (lf 1302559) (lf 963857190736281630) (lf 8560262124484747264048) (lf 1302559)) (node (lf 34638576115739) (lf 125352782102556) (lf 34638576115739) (lf 34638576115739)) (node (lf 9003002018649834291348) (lf 1022398488668962828) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443416757) (lf 6493929531958414721038) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 548883) (lf 1777849) (lf 7010483402019495477262) (lf 548883)) (node (lf 52231030431759) (lf 963864884028997637) (lf 8117504248913009967172) (lf 52231030431759)) (node (lf 8389091357) (lf 86867458834462) (lf 8389091357) (lf 8389091357)) (node (lf 135804653068439) (lf 1130488178395004942) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 10403029131) (lf 3522847) (lf 8117423157731438084116) (lf 10403029131)) (node (lf 8412526037914533249156) (lf 102263507877946) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840311491) (lf 1035922480751755308) (lf 125907840311491) (lf 125907840311491)) (node (lf 122609909481630) (lf 1022435873004388378) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 14026940557) (lf 3227993) (lf 6493974574551758274586) (lf 14026940557)) (node (lf 130304007577765) (lf 918821190502694940) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 116556688949302) (lf 13758980235) (lf 13758980235)) (node (lf 57731273498665) (lf 1022439173552586808) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14563877013) (lf 98959536390149) (lf 8117540257918819696672) (lf 14563877013)) (node (lf 12148170899) (lf 102260621656092) (lf 12148170899) (lf 12148170899)) (node (lf 14027448525) (lf 113258020077646) (lf 14027448525) (lf 14027448525)) (node (lf 131407076245678) (lf 8117261023746805940236) (lf 131407076245678) (lf 131407076245678)))) (node (node (node (lf 303109) (lf 3162371) (lf 7674674275065304383502) (lf 303109)) (node (lf 105014032031887) (lf 918829990421299246) (lf 8560262142076933308496) (lf 105014032031887)) (node (lf 4228309039) (lf 927828392173748254) (lf 4228309039) (lf 4228309039)) (node (lf 119311441764553) (lf 1130525561790906382) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 95117487743115) (lf 3309863) (lf 8560280123490093989908) (lf 95117487743115)) (node (lf 1035920284480454790) (lf 1026937272199315540) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687948871) (lf 963865986091106350) (lf 56630687948871) (lf 56630687948871)) (node (lf 1810593) (lf 1130512368859136032) (lf 1810593) (lf 1810593))) (node (node (lf 12013756563) (lf 3457381) (lf 8191147086930162090010) (lf 12013756563)) (node (lf 91277957943850287122169894) (lf 954857684640038940) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 112713566560397) (lf 7896134307331279798330) (lf 112713566560397) (lf 112713566560397)) (node (lf 909411) (lf 1044959921273897028) (lf 909411) (lf 909411))) (node (node (lf 102815008776339) (lf 117653515763717) (lf 7969786164642314584102) (lf 102815008776339)) (node (lf 134702591025301) (lf 963883575726948380) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 116556689277012) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 7010555458514021908492) (lf 2023669) (lf 2023669)))) (node (node (node (lf 139271) (lf 3293449) (lf 7010438369321756573716) (lf 139271)) (node (lf 2214830105) (lf 954862085975212084) (lf 2214830105) (lf 2214830105)) (node (lf 105015911243935) (lf 1026907583976079390) (lf 105015911243935) (lf 105015911243935)) (node (lf 104576584816600607743361050) (lf 1022439171136667668) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 81605370723237347941498886) (lf 3391803) (lf 7969714098252183502870) (lf 81605370723237347941498886)) (node (lf 12416524455) (lf 8926396506) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489772093574) (lf 918833288352202804) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731139018789) (lf 1022431475628900388) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 954862087250813060) (lf 3391859) (lf 8191093047033168429088) (lf 954862087250813060)) (node (lf 131404458745999) (lf 1026916379263352860) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 927853681746493516) (lf 1695823) (lf 1695823)) (node (lf 2056395) (lf 999920070199853148) (lf 2056395) (lf 2056395))) (node (node (lf 51129237069837) (lf 9060712476) (lf 8560118009296671146032) (lf 51129237069837)) (node (lf 93696104730989123407757334) (lf 1035945568885194780) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510599237829) (lf 8456634458) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007157) (lf 8191327223218675843084) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1253509) (lf 3277077) (lf 7674566191972782178324) (lf 1253509)) (node (lf 1351717) (lf 125351036895237) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 810742499248603180) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 1130524462816133142) (lf 1826911) (lf 1826911))) (node (node (lf 1140973581) (lf 3375437) (lf 8191210135125922136086) (lf 1140973581)) (node (lf 11745452195) (lf 126452897906790) (lf 11745452195) (lf 11745452195)) (node (lf 15638012103) (lf 1035926878798266420) (lf 15638012103) (lf 15638012103)) (node (lf 57731273252903) (lf 1022421580829409328) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1677910037) (lf 3408255) (lf 7305766425083811184672) (lf 1677910037)) (node (lf 7583703081) (lf 98964502642716) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 7896161339924160348238) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906480301) (lf 7010429357724455305228) (lf 15906480301) (lf 15906480301))) (node (node (lf 52229017165851) (lf 1026907585519583262) (lf 8191210153817619808312) (lf 52229017165851)) (node (lf 105015911211163) (lf 8322416668) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106488855) (lf 1022407284762116108) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 7674521152677973508110) (lf 8523800631) (lf 8523800631)))))) (node (node (node (node (node (lf 155653) (lf 2023639) (lf 5903651735997144842254) (lf 155653)) (node (lf 52229017165839) (lf 86870479306782) (lf 8191246182614638837816) (lf 52229017165839)) (node (lf 1126002723126591642) (lf 774706004842872862) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 103367511432038939215151126) (lf 1022424876948422668) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 1384601) (lf 3227927) (lf 6789140490831622602772) (lf 1384601)) (node (lf 88255274414894044227608580) (lf 8926494774) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13624729795) (lf 918828890305691692) (lf 13624729795) (lf 13624729795)) (node (lf 52232909873183) (lf 1130491477735243802) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 3288473613) (lf 3457359) (lf 8117504223624242528278) (lf 3288473613)) (node (lf 6862972516324592599178) (lf 9060712560) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638077641) (lf 963872580610506806) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777095) (lf 1022435874480783408) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3825410069) (lf 113258757996549) (lf 8560145022098342395936) (lf 3825410069)) (node (lf 97318457409704) (lf 117653515976732) (lf 97318457409704) (lf 97318457409704)) (node (lf 8191291231262545068174) (lf 963883575995449422) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 8191020978444014092300) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 1138823) (lf 1007707) (lf 8191075022739054264334) (lf 1138823)) (node (lf 105014166282395) (lf 1035922479140667399) (lf 8191345268403510935620) (lf 105014166282395)) (node (lf 1024045) (lf 837756400431480862) (lf 1024045) (lf 1024045)) (node (lf 9076770979996205891734) (lf 1022413881966198798) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 13624270987) (lf 3326241) (lf 8560172037099036901396) (lf 13624270987)) (node (lf 56628540153895) (lf 112157702848519) (lf 56628540153895) (lf 56628540153895)) (node (lf 125908377247941) (lf 837765192095285294) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967054545) (lf 1130525562596212762) (lf 14967054545) (lf 14967054545))) (node (node (lf 1204243) (lf 3440987) (lf 7674566195271317061658) (lf 1204243)) (node (lf 8707655931444491223180) (lf 1026907583170199580) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132727140427) (lf 8456454198) (lf 51132727140427) (lf 51132727140427)) (node (lf 15638257893) (lf 1022435875420307518) (lf 15638257893) (lf 15638257893))) (node (node (lf 1269787) (lf 102263507337244) (lf 8560289137286418513952) (lf 1269787)) (node (lf 3557187621) (lf 102263037575196) (lf 3557187621) (lf 3557187621)) (node (lf 14027432081) (lf 963886876006727764) (lf 14027432081) (lf 14027432081)) (node (lf 13577312605488510795824) (lf 7010483400919983849484) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 1613957) (lf 3326211) (lf 8117459183229922230286) (lf 1613957)) (node (lf 122608365592719) (lf 95666572230702) (lf 8560280160873489334360) (lf 122608365592719)) (node (lf 8523341855) (lf 954849990743326750) (lf 8523341855) (lf 8523341855)) (node (lf 14564384921) (lf 1022405086275698708) (lf 14564384921) (lf 14564384921))) (node (node (lf 918813498284261508) (lf 3440943) (lf 7010456384819777716246) (lf 918813498284261508)) (node (lf 3288670247) (lf 117656670388310) (lf 3288670247) (lf 3288670247)) (node (lf 118210990497987) (lf 1035923580129165358) (lf 118210990497987) (lf 118210990497987)) (node (lf 999920078052524192) (lf 1022438072430329888) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 83417800140907063963435012) (lf 3211625) (lf 8117450182627737239578) (lf 83417800140907063963435012)) (node (lf 105015240155307) (lf 94565516541980) (lf 105015240155307) (lf 105015240155307)) (node (lf 121510062301325) (lf 963872582355566650) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958125) (lf 1044959921408114758) (lf 1958125) (lf 1958125))) (node (node (lf 102265185853578) (lf 125351036682245) (lf 8191183122324250886182) (lf 102265185853578)) (node (lf 1098977826827436180) (lf 113258019799068) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 64327672078421) (lf 1026938371106963542) (lf 64327672078421) (lf 64327672078421)) (node (lf 2056439) (lf 8117396131735627300876) (lf 2056439) (lf 2056439)))) (node (node (node (lf 335889) (lf 3260685) (lf 6493947549655459119124) (lf 335889)) (node (lf 88521290481808) (lf 98964368424965) (lf 88521290481808) (lf 88521290481808)) (node (lf 516153) (lf 86869741010974) (lf 516153) (lf 516153)) (node (lf 51133398294557) (lf 1130491477466808342) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 113811198713999) (lf 3522881) (lf 7305658333195195957270) (lf 113811198713999)) (node (lf 12416589993) (lf 8456454151) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 7896161325630509187124) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076771388835266596) (lf 1022413883576811558) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 84023517546404981246148614) (lf 3187075) (lf 6789194540624220913696) (lf 84023517546404981246148614)) (node (lf 8781505959783715618958) (lf 98959670804508) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232104501263) (lf 963882476483821644) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194661) (lf 5460875833932270125068) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214830093) (lf 783713205641134110) (lf 7674728336952530599984) (lf 2214830093)) (node (lf 12416622761) (lf 126450683035676) (lf 12416622761) (lf 12416622761)) (node (lf 121510330671253) (lf 125352782299236) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852564533) (lf 5903624714399380570126) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 155655) (lf 2023609) (lf 7674539167076483022862) (lf 155655)) (node (lf 52228882915351) (lf 783720902222528556) (lf 8191345261806441168952) (lf 52228882915351)) (node (lf 483357) (lf 783713204902936606) (lf 483357) (lf 483357)) (node (lf 119311441649815) (lf 1022438071088152588) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 1138699) (lf 3162395) (lf 6789194534027151147028) (lf 1138699)) (node (lf 125906229436579) (lf 918836587491065914) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 963864886713696300) (lf 1613893) (lf 1613893)) (node (lf 69825364418591) (lf 1022418280818081818) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 5436219409) (lf 3260753) (lf 8191327228716233981974) (lf 5436219409)) (node (lf 26941055082509) (lf 8456732679) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 963882476215304246) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266394310) (lf 1044959919931719728) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5973155865) (lf 9060712453) (lf 8191237162221244547104) (lf 5973155865)) (node (lf 1466419) (lf 7516635164) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 963883578277150798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 7969669056758351577100) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1597579) (lf 69826975096895) (lf 8117315068041846112270) (lf 1597579)) (node (lf 122606352326807) (lf 94566321848325) (lf 8560226107782356140102) (lf 122606352326807)) (node (lf 8389042205) (lf 918821191442595870) (lf 8389042205) (lf 8389042205)) (node (lf 1549287205854937160) (lf 1022424877082640398) (lf 1549287205854937160) (lf 1549287205854937160))) (node (node (lf 1155085) (lf 3260709) (lf 8117504222524730900500) (lf 1155085)) (node (lf 88859811120682653817520134) (lf 963883575726948357) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 95665967775790) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14966988961) (lf 1022413883174158368) (lf 14966988961) (lf 14966988961))) (node (node (lf 10134659219) (lf 3195229) (lf 8560009910810986151962) (lf 10134659219)) (node (lf 1433647) (lf 86869874556956) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 126452159529014) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638241481) (lf 1130525565012131902) (lf 15638241481) (lf 15638241481))) (node (node (lf 50031738740763) (lf 112159112134684) (lf 8191210142822503530532) (lf 50031738740763)) (node (lf 31339638464533) (lf 112156226453532) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107603027) (lf 116556554780756) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 7969714092754625363980) (lf 958547) (lf 958547)))) (node (node (node (lf 319495) (lf 3514795) (lf 8117540248023215046670) (lf 319495)) (node (lf 8191210140627843104910) (lf 95665967710215) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 34638576082975) (lf 963857189998084126) (lf 34638576082975) (lf 34638576082975)) (node (lf 14564368537) (lf 1022418280415428628) (lf 14564368537) (lf 14564368537))) (node (node (lf 1171471) (lf 3408183) (lf 8191048005539336503318) (lf 1171471)) (node (lf 3825541157) (lf 117656804786262) (lf 3825541157) (lf 3825541157)) (node (lf 118211393151171) (lf 837768490630168628) (lf 118211393151171) (lf 118211393151171)) (node (lf 811075) (lf 1044959918857977888) (lf 811075) (lf 811075))) (node (node (lf 117108257235091) (lf 3457387) (lf 8117540254620284813338) (lf 117108257235091)) (node (lf 105015240155279) (lf 95661135872028) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306960629901) (lf 102263037837370) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941675) (lf 1130524466708447312) (lf 1941675) (lf 1941675))) (node (node (lf 18143888236557) (lf 7516422149) (lf 8191246172719034187814) (lf 18143888236557)) (node (lf 34638441930775) (lf 1026937269984591900) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762974726248130400632852) (lf 117656200806486) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056419) (lf 8117450174931155845132) (lf 2056419) (lf 2056419)))) (node (node (node (lf 598057) (lf 3244303) (lf 8117261028144852451348) (lf 598057)) (node (lf 11208532131) (lf 102263507337270) (lf 11208532131) (lf 11208532131)) (node (lf 4228325409) (lf 783720899202629676) (lf 4228325409) (lf 4228325409)) (node (lf 68725718556749) (lf 1022421579084578838) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 113811198828687) (lf 3342661) (lf 8117360108436166410262) (lf 113811198828687)) (node (lf 3154485291) (lf 125353251962980) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 963869283820683316) (lf 7047028805) (lf 7047028805)) (node (lf 128108474179749) (lf 1022425978204897318) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 118208171532435) (lf 3416479) (lf 8191147090228696973344) (lf 118208171532435)) (node (lf 62125695688749) (lf 954862082686615580) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858300615) (lf 112158642487372) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501029) (lf 8117206980551277395980) (lf 8389501029) (lf 8389501029))) (node (node (lf 51129237020685) (lf 918821194462494750) (lf 8191291214212866113584) (lf 51129237020685)) (node (lf 4228341787) (lf 1035953265466703900) (lf 4228341787) (lf 4228341787)) (node (lf 9003002018649834406036) (lf 8456732784) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007221) (lf 5682272792713718054926) (lf 2007221) (lf 2007221))))) (node (node (node (node (lf 286731) (lf 16443580633) (lf 6125039686479826386958) (lf 286731)) (node (lf 34636696838159) (lf 918828890909671468) (lf 8191327250706466537534) (lf 34636696838159)) (node (lf 8389091381) (lf 810734802667208734) (lf 8389091381) (lf 8389091381)) (node (lf 118211661586583) (lf 1022399588314824718) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 2885902347) (lf 3359007) (lf 7969822183543728963604) (lf 2885902347)) (node (lf 125906229502117) (lf 102263507779642) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 1026915281362780204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967038111) (lf 1022425977399590938) (lf 14967038111) (lf 14967038111))) (node (node (lf 14026940559) (lf 3424599) (lf 8560289131788860375062) (lf 14026940559)) (node (lf 97318390292645) (lf 810734797835190300) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107521035) (lf 113258019799094) (lf 6107521035) (lf 6107521035)) (node (lf 1908841) (lf 1022431476971077688) (lf 1908841) (lf 1908841))) (node (node (lf 14563877015) (lf 94567060045852) (lf 8117504229121800667168) (lf 14563877015)) (node (lf 3691405331) (lf 927843783054671900) (lf 3691405331) (lf 3691405331)) (node (lf 12396576851988690042896) (lf 113258154115150) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040911055) (lf 6493947545257412608012) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 7158066364012550996100) (lf 14093884496544902398014) (lf 8117360104038119899150) (lf 7158066364012550996100)) (node (lf 87421577519247) (lf 95661135872007) (lf 8191345269503022563398) (lf 87421577519247)) (node (lf 4228341807) (lf 7896134291938117009438) (lf 4228341807) (lf 4228341807)) (node (lf 1549287205854838808) (lf 1022438071222370318) (lf 1549287205854838808) (lf 1549287205854838808))) (node (node (lf 81000834017446539126980612) (lf 3211559) (lf 8191327227616722354196) (lf 81000834017446539126980612)) (node (lf 127005338427555) (lf 113258019799045) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687899719) (lf 927837186790375470) (lf 56630687899719) (lf 56630687899719)) (node (lf 14832836769) (lf 1130507970812559392) (lf 14832836769) (lf 14832836769))) (node (node (lf 10403111059) (lf 3375461) (lf 6789194537325686030362) (lf 10403111059)) (node (lf 34637904994319) (lf 837764092583575580) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939107644646129676) (lf 8456732726) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893027) (lf 1022435875822960708) (lf 893027) (lf 893027))) (node (node (lf 85232590831888008332066826) (lf 116553869918213) (lf 8191345250811324891172) (lf 85232590831888008332066826)) (node (lf 101716973740181) (lf 112158508154908) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916739) (lf 1035944470984310868) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 8117315066942334484492) (lf 811091) (lf 811091)))) (node (node (node (lf 1368199) (lf 3211529) (lf 5682272796012252938260) (lf 1368199)) (node (lf 2214846493) (lf 837768490630152199) (lf 2214846493) (lf 2214846493)) (node (lf 69823216672815) (lf 86869740830750) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584825608357357961290) (lf 1022431474555158548) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 43433863667727) (lf 3277113) (lf 7010483406417541988374) (lf 43433863667727)) (node (lf 7046897705) (lf 117656200593413) (lf 7046897705) (lf 7046897705)) (node (lf 7896134315035445444742) (lf 837768494254080052) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859779) (lf 1130507971080994852) (lf 1859779) (lf 1859779))) (node (node (lf 954846693886673028) (lf 3441009) (lf 6125057710773940551712) (lf 954846693886673028)) (node (lf 105015105904783) (lf 954858784151683100) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132620) (lf 102262903799866) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958059) (lf 1130524467245318232) (lf 1958059) (lf 1958059))) (node (node (lf 1946378261) (lf 8321728517) (lf 7674674293757002055728) (lf 1946378261)) (node (lf 34638307581975) (lf 116556688949276) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510330785989) (lf 126452159529050) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859763) (lf 8117504218126684389388) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1384583) (lf 3178773) (lf 7010483405318030360596) (lf 1384583)) (node (lf 12013854883) (lf 116557158711350) (lf 12013854883) (lf 12013854883)) (node (lf 401441) (lf 783720901618548780) (lf 401441) (lf 401441)) (node (lf 12839492372788570325020) (lf 1022431474689376278) (lf 12839492372788570325020) (lf 12839492372788570325020))) (node (node (lf 7600842271574581174406) (lf 3260743) (lf 8117396137233185439766) (lf 7600842271574581174406)) (node (lf 11611234467) (lf 126452763590758) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 1026919679409291316) (lf 13490512069) (lf 13490512069)) (node (lf 9003056068993060733092) (lf 1022439172344627238) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 963857191877664902) (lf 3539325) (lf 8117396142730743578656) (lf 963857191877664902)) (node (lf 7583703087) (lf 1035926877187244060) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 112158508449868) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315497005) (lf 5903624713299868942348) (lf 7315497005) (lf 7315497005))) (node (node (lf 18144022454295) (lf 86867458637829) (lf 8191345257408394657840) (lf 18144022454295)) (node (lf 94905178124557991190806554) (lf 126451354222620) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1761367) (lf 1022399588180606988) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 6789077437138304417806) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 548899) (lf 15638143161) (lf 7305631307199385174030) (lf 548899)) (node (lf 86441664369572614550798358) (lf 963864887183458348) (lf 8191291225207982391364) (lf 86441664369572614550798358)) (node (lf 434221) (lf 1026907583170396190) (lf 434221) (lf 434221)) (node (lf 135804116066455) (lf 1022405085873045518) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 11476770955) (lf 3178785) (lf 8191210134026410508308) (lf 11476770955)) (node (lf 8412526040113556504708) (lf 102263507894330) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182403) (lf 94566322405420) (lf 125908377182403) (lf 125908377182403)) (node (lf 14967087321) (lf 1130522264061280282) (lf 14967087321) (lf 14967087321))) (node (node (lf 11879587985) (lf 3277145) (lf 6789122479731647971354) (lf 11879587985)) (node (lf 130304007577741) (lf 927828389891653660) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198019) (lf 117653784674358) (lf 13893198019) (lf 13893198019)) (node (lf 62129454243913) (lf 1044959920468590648) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12416458905) (lf 98959536390151) (lf 8191327234213792120864) (lf 12416458905)) (node (lf 12550824099) (lf 1026922976333217820) (lf 12550824099) (lf 12550824099)) (node (lf 114912858316945) (lf 113258154393678) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856913489) (lf 8191048000041778364428) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 565253) (lf 3195139) (lf 8191183109130111352846) (lf 565253)) (node (lf 122606218076303) (lf 954858787440328750) (lf 8191345275000580702288) (lf 122606218076303)) (node (lf 4228309023) (lf 927828392979054622) (lf 4228309023) (lf 4228309023)) (node (lf 14564384981) (lf 1044959917650018318) (lf 14564384981) (lf 14564384981))) (node (node (lf 112709673787531) (lf 3326247) (lf 8560289130689348747284) (lf 112709673787531)) (node (lf 1035923583082487942) (lf 116557158940756) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98530627489893313900199942) (lf 1035923578652672046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1777873) (lf 1022431475360464928) (lf 1777873) (lf 1777873))) (node (node (lf 14161240211) (lf 3359079) (lf 8117396139432208695322) (lf 14161240211)) (node (lf 91277957943850287122169870) (lf 963864884028997660) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793849485) (lf 927843783860142138) (lf 121509793849485) (lf 121509793849485)) (node (lf 909387) (lf 1022431477910601798) (lf 909387) (lf 909387))) (node (node (lf 102815008776331) (lf 117656804573212) (lf 8117360117232259432486) (lf 102815008776331)) (node (lf 828761849185206420) (lf 113255738097692) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 963886882651390098) (lf 117655261102166) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056437) (lf 7231916387398939181068) (lf 2056437) (lf 2056437)))) (node (node (node (lf 204807) (lf 3326217) (lf 7969669061156398088212) (lf 204807)) (node (lf 2214830097) (lf 963869285229969460) (lf 2214830097) (lf 2214830097)) (node (lf 105015844126878) (lf 1026907584781385758) (lf 105015844126878) (lf 105015844126878)) (node (lf 104576584825607806998102042) (lf 1044959918052671508) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 81605370723245044590043142) (lf 3506491) (lf 8117288050842128351254) (lf 81605370723245044590043142)) (node (lf 15637749927) (lf 8322236421) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489704943750) (lf 7822347327737772490804) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 64328208785445) (lf 1022435873675477028) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1237015) (lf 3424627) (lf 6494001599448057430048) (lf 1237015)) (node (lf 7010555477762724118670) (lf 1035923578652311580) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523139599) (lf 7896161338824648720460) (lf 44535523139599) (lf 44535523139599)) (node (lf 2056363) (lf 1022439175968505948) (lf 2056363) (lf 2056363))) (node (node (lf 6241361947) (lf 8455946245) (lf 7674701315354766327856) (lf 6241361947)) (node (lf 1515577) (lf 117655261069340) (lf 1515577) (lf 1515577)) (node (lf 121510599237781) (lf 8456732762) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389566565) (lf 8191345237617185357836) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1384581) (lf 3293461) (lf 7969714097152671875092) (lf 1384581)) (node (lf 55528894308389) (lf 125353251864630) (lf 55528894308389) (lf 55528894308389)) (node (lf 4765294659) (lf 810742499382820908) (lf 4765294659) (lf 4765294659)) (node (lf 52232909938767) (lf 1022439171270885398) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 2214731791) (lf 3440973) (lf 8117450180428713984022) (lf 2214731791)) (node (lf 12550791339) (lf 126452763705446) (lf 12550791339) (lf 12550791339)) (node (lf 14027399365) (lf 98964368916532) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798918) (lf 1130507971886301232) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214797335) (lf 3441023) (lf 7674701306558673305632) (lf 2214797335)) (node (lf 91882494582086001678942224) (lf 102258474139676) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609439662223) (lf 954876376740692046) (lf 122609439662223) (lf 122609439662223)) (node (lf 130307430383788) (lf 7305577262904345001996) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 18144022421519) (lf 1035914784774340638) (lf 7969876246530466807864) (lf 18144022421519)) (node (lf 102816351084699) (lf 8456634396) (lf 102816351084699) (lf 102816351084699)) (node (lf 65426915254295) (lf 1022408384273760268) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986798679) (lf 7969669057857863204878) (lf 7986798679) (lf 7986798679)))))) (node (node (node (node (node (lf 286725) (lf 16577781975) (lf 6789095451536813932558) (lf 286725)) (node (lf 52231030448159) (lf 86870345105438) (lf 8191291218610912624696) (lf 52231030448159)) (node (lf 9224227823600260169882) (lf 774706005648179230) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103367511432038389123694614) (lf 1022425976460066828) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 1646745) (lf 3277079) (lf 8117306064141126238228) (lf 1646745)) (node (lf 95119098552483) (lf 8926511158) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161600707) (lf 927836089560449068) (lf 14161600707) (lf 14161600707)) (node (lf 69825364451359) (lf 1022407285701640218) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 5435957261) (lf 3178833) (lf 8191291199919214952470) (lf 5435957261)) (node (lf 1417261) (lf 8456634375) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 102260621656118) (lf 15638143177) (lf 15638143177)) (node (lf 128108608413863) (lf 1022438073504071728) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5972893717) (lf 126452897726469) (lf 7674728328156437577760) (lf 5972893717)) (node (lf 97318457409680) (lf 6040240156) (lf 97318457409680) (lf 97318457409680)) (node (lf 8781587041621250719886) (lf 8412679181188222074958) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584210991) (lf 5682272791614206427148) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 1204359) (lf 1007675) (lf 8560009904213916385294) (lf 1204359)) (node (lf 122606352326811) (lf 94566926385196) (lf 8560280149878373056580) (lf 122606352326811)) (node (lf 1024029) (lf 837756400565698590) (lf 1024029) (lf 1024029)) (node (lf 9076798002144061472918) (lf 1022418280012775438) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 11476885643) (lf 3178789) (lf 8117459186528457113620) (lf 11476885643)) (node (lf 56628540203047) (lf 112158508154885) (lf 56628540203047) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 1035923578652377134) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827033) (lf 1044959918455324698) (lf 1827033) (lf 1827033))) (node (node (lf 1543675923) (lf 3473755) (lf 7969714100451206758426) (lf 1543675923)) (node (lf 1062946280693907596) (lf 1035914782559158300) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51132727140421) (lf 1035953265466703926) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108608659625) (lf 1022438074443595838) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 32437673631771) (lf 102258473926663) (lf 8117360116132747804708) (lf 32437673631771)) (node (lf 3557187605) (lf 927853678659469340) (lf 3557187605) (lf 3557187605)) (node (lf 941365585509941392) (lf 963886876812034132) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13577312605488242360368) (lf 7231844329804901122060) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 1105927) (lf 3416479) (lf 8191246159524894654478) (lf 1105927)) (node (lf 7010483411371519295630) (lf 95665833492485) (lf 8560289168072744091736) (lf 7010483411371519295630)) (node (lf 34638576148527) (lf 963857187716382750) (lf 34638576148527) (lf 34638576148527)) (node (lf 14564368585) (lf 1022407285298987028) (lf 14564368585) (lf 14564368585))) (node (node (lf 7527046280383705464964) (lf 3457327) (lf 7305604289999667413014) (lf 7527046280383705464964)) (node (lf 3825541159) (lf 117656804606038) (lf 3825541159) (lf 3825541159)) (node (lf 118211393167559) (lf 95665834033198) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859683) (lf 1130524463487221792) (lf 1859683) (lf 1859683))) (node (node (lf 83418980732527781374738436) (lf 3309929) (lf 8117459189826991996954) (lf 83418980732527781374738436)) (node (lf 97318524510351) (lf 94566321848348) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 963872583160873018) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941731) (lf 1022435876628267088) (lf 1941731) (lf 1941731))) (node (node (lf 102264984453258) (lf 125353386082332) (lf 8560118003799113007142) (lf 102264984453258)) (node (lf 1098979476296204436) (lf 113258154016796) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 51133264076821) (lf 1035945570361720918) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023651) (lf 8191183108030599725068) (lf 2023651) (lf 2023651)))) (node (node (node (lf 598033) (lf 3326221) (lf 6789095454835348815892) (lf 598033)) (node (lf 1335331) (lf 98964972994612) (lf 1335331) (lf 1335331)) (node (lf 516145) (lf 86869875228702) (lf 516145) (lf 516145)) (node (lf 68725718605901) (lf 1022407285433204758) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 96217938911371) (lf 3547567) (lf 8117315072439892623382) (lf 96217938911371)) (node (lf 15637815465) (lf 9060728922) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 8412670159695316156468) (lf 7047028807) (lf 7047028807)) (node (lf 130307766132933) (lf 1022418281623388198) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 84023517546408279848181766) (lf 3219847) (lf 7010555469509138186272) (lf 84023517546408279848181766)) (node (lf 8781505959233624260750) (lf 837768490630152220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 8486466156383682871372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389533805) (lf 5903597691702104670220) (lf 8389533805) (lf 8389533805))) (node (node (lf 51129505521677) (lf 810734803405406238) (lf 8117450194722365145136) (lf 51129505521677)) (node (lf 12416622745) (lf 7516930076) (lf 12416622745) (lf 12416622745)) (node (lf 134704470204565) (lf 126452159610982) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 7010429358823966933006) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 286727) (lf 2007273) (lf 7969687072256372719630) (lf 286727)) (node (lf 34636696870927) (lf 810742499852582956) (lf 8560289150480558047288) (lf 34636696870927)) (node (lf 1024059) (lf 783713205037154334) (lf 1024059) (lf 1024059)) (node (lf 135804250415255) (lf 1022439170599796748) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 1006739467) (lf 3195163) (lf 8117360107336654782484) (lf 1006739467)) (node (lf 99517413531813) (lf 954865384510095418) (lf 99517413531813) (lf 99517413531813)) (node (lf 55530505150531) (lf 1035922479141044268) (lf 55530505150531) (lf 55530505150531)) (node (lf 69825364353055) (lf 1022421579353014298) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 9731956877) (lf 3342673) (lf 8560262110191096102934) (lf 9731956877)) (node (lf 3288702989) (lf 9060728956) (lf 3288702989) (lf 3288702989)) (node (lf 6107537483) (lf 112156226453558) (lf 6107537483) (lf 6107537483)) (node (lf 9076870068535266394278) (lf 1022421581366280248) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10268893333) (lf 86870478536732) (lf 8117459193125526880288) (lf 10268893333)) (node (lf 3691421747) (lf 8321941532) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 963883578411368526) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 8117243009348296425484) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1335443) (lf 69826438225983) (lf 6789194530728616263694) (lf 1335443)) (node (lf 105014166282383) (lf 94566926483500) (lf 8117540278809540624454) (lf 105014166282383)) (node (lf 8388976669) (lf 918821193724297246) (lf 8388976669) (lf 8388976669)) (node (lf 12691760790363645214744) (lf 1022425976594284558) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 42334217805837) (lf 3309861) (lf 8191291198819703324692) (lf 42334217805837)) (node (lf 88859811120685952419553286) (lf 963883579015348302) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670172896167501956) (lf 837765196524503086) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1826977) (lf 1130500274231050272) (lf 1826977) (lf 1826977))) (node (node (lf 10403094675) (lf 3277151) (lf 8191093043734633545754) (lf 10403094675)) (node (lf 26941189349391) (lf 783720896249823260) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947140) (lf 126452293746742) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241449) (lf 1044959920871243838) (lf 15638241449) (lf 15638241449))) (node (node (lf 50031738707987) (lf 112159246352412) (lf 8117450188125295378468) (lf 50031738707987)) (node (lf 3557072917) (lf 1026932871938015260) (lf 3557072917) (lf 3557072917)) (node (lf 6107619411) (lf 116556688998484) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 8117288045344570212364) (lf 958515) (lf 958515)))) (node (node (node (lf 581639) (lf 3547567) (lf 8191327224318187470862) (lf 581639)) (node (lf 8191210140627843072142) (lf 95666572345390) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216705583) (lf 963857190132301854) (lf 69823216705583) (lf 69823216705583)) (node (lf 1777865) (lf 1022421578950361108) (lf 1777865) (lf 1777865))) (node (node (lf 25840603766799) (lf 3424567) (lf 8559982887014198624278) (lf 25840603766799)) (node (lf 7046766629) (lf 117656066375685) (lf 7046766629) (lf 7046766629)) (node (lf 127007486173379) (lf 963869282075590708) (lf 127007486173379) (lf 127007486173379)) (node (lf 811043) (lf 1022408385884373028) (lf 811043) (lf 811043))) (node (node (lf 117110136283283) (lf 3285391) (lf 8191327230915257237530) (lf 117110136283283)) (node (lf 131404458762415) (lf 837765192095219740) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132676) (lf 8486529196882861523002) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958115) (lf 1022439175163199568) (lf 1958115) (lf 1958115))) (node (node (lf 2214830107) (lf 8926396444) (lf 8560262118987189125158) (lf 2214830107)) (node (lf 31339772698647) (lf 1035944469373550620) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974708232082422267924) (lf 117656200904790) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056403) (lf 8191237151226128269324) (lf 2056403) (lf 2056403)))) (node (node (node (lf 79791760605869320014184452) (lf 3260687) (lf 8191048004439824875540) (lf 79791760605869320014184452)) (node (lf 11476967587) (lf 102258474139655) (lf 11476967587) (lf 11476967587)) (node (lf 4228259873) (lf 8486285994806401679404) (lf 4228259873) (lf 4228259873)) (node (lf 51132995575837) (lf 1130507970141470742) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 6420178585566483398790) (lf 3162439) (lf 8191147084731138834454) (lf 6420178585566483398790)) (node (lf 3959808043) (lf 125351842578439) (lf 3959808043) (lf 3959808043)) (node (lf 5973352521) (lf 963869284625989684) (lf 5973352521) (lf 5973352521)) (node (lf 130307497435301) (lf 1022431475763118118) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 711652314142883974) (lf 3441021) (lf 7010591498306157215776) (lf 711652314142883974)) (node (lf 3288719401) (lf 963869282075574300) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300559) (lf 1026932873548824652) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315693645) (lf 8190993956846249820172) (lf 7315693645) (lf 7315693645))) (node (node (lf 6241361941) (lf 927828393717252126) (lf 8117540266714912718896) (lf 6241361941)) (node (lf 3959840795) (lf 125351842578460) (lf 3959840795) (lf 3959840795)) (node (lf 9002984002601856041108) (lf 127558583541864) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443547861) (lf 5903633721598635327502) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 548875) (lf 1908953) (lf 6493974567954688507918) (lf 548875)) (node (lf 52228882882575) (lf 918828887084204039) (lf 8191345265104976052286) (lf 52228882882575)) (node (lf 3959791645) (lf 810734802801426462) (lf 3959791645) (lf 3959791645)) (node (lf 135804653068487) (lf 1130485979371716622) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 5033385995) (lf 3408159) (lf 8117396136133673811988) (lf 5033385995)) (node (lf 6641602578041397330052) (lf 102262098051079) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943860034904068) (lf 1026915281496997932) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14966972575) (lf 1022431474957811738) (lf 14966972575) (lf 14966972575))) (node (node (lf 10805715085) (lf 3178841) (lf 6051252716781923729434) (lf 10805715085)) (node (lf 95119232770189) (lf 86865042718748) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 116554273030198) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243941) (lf 1022435875017654328) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805780629) (lf 95666437472284) (lf 8191291205416773091360) (lf 10805780629)) (node (lf 12550840499) (lf 954865381221548060) (lf 12550840499) (lf 12550840499)) (node (lf 12396716465226540187664) (lf 1026933973194670158) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16040911023) (lf 6789095450437302304780) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 106501) (lf 14093884496544365527102) (lf 8191147080333092323342) (lf 106501)) (node (lf 105014032031895) (lf 837765197128482862) (lf 8117540284307098763344) (lf 105014032031895)) (node (lf 4228341791) (lf 927828390697353246) (lf 4228341791) (lf 4228341791)) (node (lf 1549287205720621080) (lf 1130524462279262222) (lf 1549287205720621080) (lf 1549287205720621080))) (node (node (lf 81000834017453136196747268) (lf 3227943) (lf 8560262109091584475156) (lf 81000834017453136196747268)) (node (lf 783718705347707014) (lf 113258758373454) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 47834057990211) (lf 927837189072076846) (lf 47834057990211) (lf 47834057990211)) (node (lf 1810641) (lf 1022424878290599968) (lf 1810641) (lf 1810641))) (node (node (lf 12013723795) (lf 3391845) (lf 7010555466210603302938) (lf 12013723795)) (node (lf 34637770711055) (lf 918828887084204060) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 918836586887086138) (lf 114912724082885) (lf 114912724082885)) (node (lf 893003) (lf 1022438074846249028) (lf 893003) (lf 893003))) (node (node (lf 85232590957989897477251090) (lf 116557158711324) (lf 6789194543922755797030) (lf 85232590957989897477251090)) (node (lf 101716973625493) (lf 112158642372636) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 116556554960980) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 8191102043237306908684) (lf 679987) (lf 679987)))) (node (node (node (lf 1630343) (lf 3227913) (lf 5903633724897170210836) (lf 1630343)) (node (lf 2214846489) (lf 918833288956182580) (lf 2214846489) (lf 2214846489)) (node (lf 69823216672799) (lf 86869875048478) (lf 69823216672799) (lf 69823216672799)) (node (lf 104576584825608357357961242) (lf 1022435872601735188) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 81604190059559036492267526) (lf 3309881) (lf 7305631311597431685142) (lf 81604190059559036492267526)) (node (lf 11342766245) (lf 117656804900950) (lf 11342766245) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 837768495059386420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859747) (lf 1022424878559035428) (lf 1859747) (lf 1859747))) (node (node (lf 7822230218758660702340) (lf 3457393) (lf 6493992592248802672672) (lf 7822230218758660702340)) (node (lf 105015105872015) (lf 963865983540641820) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 102263038115898) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859787) (lf 1022439175700070488) (lf 1859787) (lf 1859787))) (node (node (lf 51129237069845) (lf 8926494748) (lf 8117396151526836600880) (lf 51129237069845)) (node (lf 93696104730989123407855654) (lf 117653784674332) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330785941) (lf 126452293746778) (lf 121510330785941) (lf 121510330785941)) (node (lf 1728691) (lf 8191291194421656813580) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1646727) (lf 3195157) (lf 7231844334202947633172) (lf 1646727)) (node (lf 12013887651) (lf 117656670355510) (lf 12013887651) (lf 12013887651)) (node (lf 3825606689) (lf 6862999537914772619308) (lf 3825606689) (lf 3825606689)) (node (lf 14832804045) (lf 1022435872735952918) (lf 14832804045) (lf 14832804045))) (node (node (lf 7600842271574514024582) (lf 3293511) (lf 8191183113528157863958) (lf 7600842271574514024582)) (node (lf 12550774955) (lf 126451354222599) (lf 12550774955) (lf 12550774955)) (node (lf 14027399367) (lf 1026919679543509044) (lf 14027399367) (lf 14027399367)) (node (lf 9003074083391570215076) (lf 1044959919260631078) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 963857191810515078) (lf 3359103) (lf 8191183119025716002848) (lf 963857191810515078)) (node (lf 62125695688721) (lf 98963563118620) (lf 62125695688721) (lf 62125695688721)) (node (lf 122609573945487) (lf 112158642667596) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906676941) (lf 6493920523659648335884) (lf 15906676941) (lf 15906676941))) (node (node (lf 18144022454287) (lf 86867458637831) (lf 8560280138883256778800) (lf 18144022454287)) (node (lf 105015911276715) (lf 126452159528988) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232775721031) (lf 1022401787203895308) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 7010438366023221690382) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1108019664322756792) (lf 7674566188674247294990) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 94566926204972) (lf 8560226106682844512324) (lf 86441664369572064459407374)) (node (lf 434205) (lf 86869740535838) (lf 434205) (lf 434205)) (node (lf 9076798002144061571270) (lf 1130491476929937422) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 13624254603) (lf 3211553) (lf 7969876226739257507860) (lf 13624254603)) (node (lf 8412526040113757855876) (lf 102263037575175) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 117111747322053) (lf 94566456623148) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967087313) (lf 1022438072027676698) (lf 14967087313) (lf 14967087313))) (node (node (lf 14027071633) (lf 3342681) (lf 7010483408616565243930) (lf 14027071633)) (node (lf 130303739076749) (lf 954849988058529820) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197963) (lf 1035945568885194806) (lf 13893197963) (lf 13893197963)) (node (lf 62129454227529) (lf 1022424880303865918) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14563942553) (lf 98965106622492) (lf 8560262115688654241824) (lf 14563942553)) (node (lf 12550824083) (lf 1035930175722176540) (lf 12550824083) (lf 12550824083)) (node (lf 14027448521) (lf 963886874530332756) (lf 14027448521) (lf 14027448521)) (node (lf 62129454063665) (lf 6125039685380314759180) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1155205) (lf 3227907) (lf 8117423154432903200782) (lf 1155205)) (node (lf 122608365592731) (lf 963865986695086126) (lf 8560280156475442823248) (lf 122608365592731)) (node (lf 8523341879) (lf 927828393113272350) (lf 8523341879) (lf 8523341879)) (node (lf 14564384969) (lf 1022399588717477908) (lf 14564384969) (lf 14564384969))) (node (node (lf 112711552835723) (lf 3260715) (lf 5903651740395191353366) (lf 112711552835723)) (node (lf 1035923583015338118) (lf 116556554731525) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 95665833852974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14564335777) (lf 1130517866417356832) (lf 14564335777) (lf 14564335777))) (node (node (lf 7748434236364146507923) (lf 3408231) (lf 8191183115727181119514) (lf 7748434236364146507923)) (node (lf 91277957943850287122137102) (lf 94564040146972) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510062301381) (lf 927843786141843514) (lf 121510062301381) (lf 121510062301381)) (node (lf 909355) (lf 1022435875957178438) (lf 909355) (lf 909355))) (node (node (lf 837756402512576650) (lf 6040027141) (lf 8191147093527231856678) (lf 837756402512576650)) (node (lf 1098979476296319140) (lf 1026933971449659420) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1744981) (lf 117656066408534) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 7674638245168773726220) (lf 2007267) (lf 2007267)))) (node (node (node (lf 335877) (lf 3178765) (lf 8117243013746342936596) (lf 335877)) (node (lf 10625473221738958618640) (lf 98964972716084) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12819316910) (lf 1026907584915603486) (lf 12819316910) (lf 12819316910)) (node (lf 1810525) (lf 1022401787874983958) (lf 1810525) (lf 1810525))) (node (node (lf 81605370723245044522893318) (lf 3522875) (lf 8191075027137100775446) (lf 81605370723245044522893318)) (node (lf 11879653541) (lf 8926494810) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 927840485325258804) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280644) (lf 1022438072698765348) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 47832447049751) (lf 3473779) (lf 7010510433512864399392) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 95665028186140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232238784583) (lf 954875277229064268) (lf 52232238784583) (lf 52232238784583)) (node (lf 1663147) (lf 1130525567025397852) (lf 1663147) (lf 1663147))) (node (node (lf 18143888187405) (lf 8926511132) (lf 7969849220534656024624) (lf 18143888187405)) (node (lf 3825655861) (lf 117656066375708) (lf 3825655861) (lf 3825655861)) (node (lf 119311307415701) (lf 1035953266943115364) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566549) (lf 8560280119092047478796) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1253521) (lf 3326229) (lf 8117288049742616723476) (lf 1253521)) (node (lf 88253503491431971867082756) (lf 8926396470) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 94566321930284) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451415) (lf 1130525562327777302) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 3288473615) (lf 3457357) (lf 8191237156723686408214) (lf 3288473615)) (node (lf 11745452171) (lf 126452897923174) (lf 11745452171) (lf 11745452171)) (node (lf 14564270277) (lf 98964503134260) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798886) (lf 1022424879364341808) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3825410071) (lf 3473791) (lf 7969849211738563002400) (lf 3825410071)) (node (lf 97318524526761) (lf 112155286749212) (lf 97318524526761) (lf 97318524526761)) (node (lf 131405532684431) (lf 954876378217087054) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 7674512144379207122956) (lf 1957999) (lf 1957999))) (node (node (lf 34636831121431) (lf 86868935032839) (lf 8117450199120411656248) (lf 34636831121431)) (node (lf 1126004372998078634) (lf 8456732700) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52232641470535) (lf 1022413881831981068) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798647) (lf 8117243010447808053262) (lf 7986798647) (lf 7986798647)))))) (node (node (node (node (node (lf 548869) (lf 2023657) (lf 7010456380421731205134) (lf 548869)) (node (lf 17044242358287) (lf 86870479323166) (lf 8117540271112959230008) (lf 17044242358287)) (node (lf 483381) (lf 774706005782396958) (lf 483381) (lf 483381)) (node (lf 122610110881991) (lf 1022431474018287628) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 1646761) (lf 3293463) (lf 8191093040436098662420) (lf 1646761)) (node (lf 99517413499043) (lf 8456159239) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 963864884297777196) (lf 14161633475) (lf 14161633475)) (node (lf 69825364418639) (lf 1022408385213284378) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 3288604689) (lf 3211601) (lf 8560226081394077073430) (lf 3288604689)) (node (lf 26941055131661) (lf 8456732677) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769540) (lf 102262903357494) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131407143297191) (lf 999895880944042032) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3825475609) (lf 9060614149) (lf 7969876233336327274528) (lf 3825475609)) (node (lf 97318457376912) (lf 125351036895260) (lf 97318457376912) (lf 97318457376912)) (node (lf 8781650092566125297806) (lf 8486466157483194499150) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735143) (lf 5903633720499123699724) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1204363) (lf 2056379) (lf 8191093037137563779086) (lf 1204363)) (node (lf 88521357582479) (lf 94565516541959) (lf 7969930297422576746566) (lf 88521357582479)) (node (lf 3557138461) (lf 7822338308443889827870) (lf 3557138461) (lf 3557138461)) (node (lf 9076798001593970114710) (lf 1022421578547707918) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 13624369291) (lf 3195173) (lf 8191246162823429537812) (lf 13624369291)) (node (lf 88858040197222780681601030) (lf 112159112527948) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 95665028251694) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967054497) (lf 1022407286104293408) (lf 14967054497) (lf 14967054497))) (node (node (lf 1812111379) (lf 3490139) (lf 8117288053041151606810) (lf 1812111379)) (node (lf 1062944631225090188) (lf 86868935032860) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388872717) (lf 125352647884854) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 1130524465500487742) (lf 15638257865) (lf 15638257865))) (node (node (lf 50029859676187) (lf 102263641554972) (lf 7231952429390097743908) (lf 50029859676187)) (node (lf 3825639461) (lf 954875276826345500) (lf 3825639461) (lf 3825639461)) (node (lf 1728595) (lf 963886876946251860) (lf 1728595) (lf 1728595)) (node (lf 13577312604388730732592) (lf 7305631306099873546252) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 122887) (lf 3449251) (lf 8117504219226196017166) (lf 122887)) (node (lf 8191075032088930599054) (lf 95665833492487) (lf 8560289170271767347292) (lf 8191075032088930599054)) (node (lf 34638576148511) (lf 8412679154799943008286) (lf 34638576148511) (lf 34638576148511)) (node (lf 1777877) (lf 1022408384810631188) (lf 1777877) (lf 1777877))) (node (node (lf 918828891447050372) (lf 3309873) (lf 7674539171474529533974) (lf 918828891447050372)) (node (lf 7046766631) (lf 117656670568534) (lf 7046766631) (lf 7046766631)) (node (lf 127007486189767) (lf 95665968250926) (lf 127007486189767) (lf 127007486189767)) (node (lf 827491) (lf 1022439171941974048) (lf 827491) (lf 827491))) (node (node (lf 83418980840614172431630340) (lf 3359083) (lf 8117504225823265783834) (lf 83418980840614172431630340)) (node (lf 105015240155303) (lf 94566456066076) (lf 105015240155303) (lf 105015240155303)) (node (lf 121509793800333) (lf 963872583295090746) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056429) (lf 990906273875329104) (lf 2056429) (lf 2056429))) (node (node (lf 837756402512576650) (lf 126450682527749) (lf 8117423167627042734118) (lf 837756402512576650)) (node (lf 31339772796967) (lf 963886874261880860) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972254741) (lf 1035945570495938646) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 8117423153333391573004) (lf 2023635) (lf 2023635)))) (node (node (node (lf 335897) (lf 3162383) (lf 7010456383720266088468) (lf 335897)) (node (lf 2617548835) (lf 98964368424967) (lf 2617548835) (lf 2617548835)) (node (lf 516129) (lf 86869875327006) (lf 516129) (lf 516129)) (node (lf 51133398229021) (lf 1022408384944848918) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 113810124955787) (lf 3260741) (lf 8191102048734865047574) (lf 113810124955787)) (node (lf 15637881001) (lf 1035953267547095140) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 954862085371232308) (lf 5436416069) (lf 5436416069)) (node (lf 130307766132901) (lf 1022421580158320678) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 118207768879251) (lf 3375485) (lf 7674638256163890004000) (lf 118207768879251)) (node (lf 1450033) (lf 918833285130780700) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 963882478765523020) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194637) (lf 6493893502061884063756) (lf 7584194637) (lf 7584194637))) (node (node (lf 6241394717) (lf 837756396002066439) (lf 8191237171017337569328) (lf 6241394717)) (node (lf 101716906541208) (lf 8322236444) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003002018649834406084) (lf 126452293828710) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007269) (lf 8117234003248553295886) (lf 2007269) (lf 2007269))))) (node (node (node (node (lf 548871) (lf 2007257) (lf 8117261024846317568014) (lf 548871)) (node (lf 52228882915343) (lf 94566925910060) (lf 8191246185913173721150) (lf 52228882915343)) (node (lf 3959857197) (lf 6862999530218191224862) (lf 3959857197) (lf 3959857197)) (node (lf 122609976631495) (lf 1044959917515800588) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 1812045835) (lf 3244315) (lf 8191147083631627206676) (lf 1812045835)) (node (lf 125905692598437) (lf 102260621656071) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042086981) (lf 94566322225196) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913148743045081579550) (lf 1130507970409906202) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 10805715087) (lf 3424597) (lf 8191345243114743496726) (lf 10805715087)) (node (lf 3020201997) (lf 774706000279355420) (lf 3020201997) (lf 3020201997)) (node (lf 6107553867) (lf 112158508154934) (lf 6107553867) (lf 6107553867)) (node (lf 9076843046387410583718) (lf 1022424879901212728) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805780631) (lf 94560953008133) (lf 8191246169420499304480) (lf 10805780631)) (node (lf 3959873587) (lf 8456159260) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434573) (lf 113257214591054) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735087) (lf 8191029985643268849676) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 1597587) (lf 14093884496544902529118) (lf 7010555459613533536270) (lf 1597587)) (node (lf 122606352326799) (lf 94566456066055) (lf 8191327255104513048646) (lf 122606352326799)) (node (lf 1564735) (lf 918821193858514974) (lf 1564735) (lf 1564735)) (node (lf 1549287205854937112) (lf 1022431474152505358) (lf 1549287205854937112) (lf 1549287205854937112))) (node (node (lf 80999653353768227677749252) (lf 3326245) (lf 8560226080294565445652) (lf 80999653353768227677749252)) (node (lf 127004935774371) (lf 113258758094926) (lf 127004935774371) (lf 127004935774371)) (node (lf 1630279) (lf 837765196658720814) (lf 1630279) (lf 1630279)) (node (lf 14832836817) (lf 1022418281220735008) (lf 14832836817) (lf 14832836817))) (node (node (lf 12013707411) (lf 3318163) (lf 8117315074638915878938) (lf 12013707411)) (node (lf 34637904994343) (lf 810742494416699420) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827885064449117683724) (lf 8322416694) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1049465172316979368) (lf 1022425980218163268) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 50031738707979) (lf 113254932381701) (lf 8191246171619522560036) (lf 50031738707979)) (node (lf 93091568007182266614972436) (lf 1035940071326973980) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6107586627) (lf 1026937271595335764) (lf 6107586627) (lf 6107586627)) (node (lf 974931) (lf 8191075021639542636556) (lf 974931) (lf 974931)))) (node (node (node (lf 1171591) (lf 3383707) (lf 8191345238716696985614) (lf 1171591)) (node (lf 8191210140077751713934) (lf 98964972421172) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216705567) (lf 1026907583170691102) (lf 69823216705567) (lf 69823216705567)) (node (lf 1777817) (lf 1022424877485293588) (lf 1777817) (lf 1777817))) (node (node (lf 43432789811215) (lf 3473719) (lf 6493974572352735019030) (lf 43432789811215)) (node (lf 3825606697) (lf 117656670666838) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 98964368441396) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876195) (lf 1022418281489170468) (lf 1876195) (lf 1876195))) (node (node (lf 117110136316053) (lf 3375473) (lf 8191345245313766752282) (lf 117110136316053)) (node (lf 131403519221903) (lf 918829986595848220) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117504253868195217548) (lf 1026922977944174650) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056431) (lf 1044959922079203408) (lf 2056431) (lf 2056431))) (node (node (lf 51129505521691) (lf 7516422151) (lf 8191345251910836518950) (lf 51129505521691)) (node (lf 34638307680295) (lf 116555749425180) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726246480931749908) (lf 1035953265466703962) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056371) (lf 8117459182130410602508) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1187975) (lf 3293455) (lf 6493974571253223391252) (lf 1187975)) (node (lf 12013838499) (lf 112155286749189) (lf 12013838499) (lf 12013838499)) (node (lf 466993) (lf 783720900679024684) (lf 466993) (lf 466993)) (node (lf 68725718556701) (lf 1022424877619511318) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 7600770206283894702214) (lf 3211591) (lf 7305739397988488773654) (lf 7600770206283894702214)) (node (lf 90067113590792198824411146) (lf 125352647884805) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047094345) (lf 963869284760207412) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041039229124) (lf 1022435873809694758) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7895918115861830975622) (lf 3473789) (lf 7674674284960909033504) (lf 7895918115861830975622)) (node (lf 62125695688745) (lf 98962086723612) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609573945543) (lf 1026932873683042380) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315693613) (lf 5534689831825006821388) (lf 7315693613) (lf 7315693613))) (node (node (lf 6241361933) (lf 954849991481524254) (lf 8191327243009885143088) (lf 6241361933)) (node (lf 3959775259) (lf 125352647884828) (lf 3959775259) (lf 3959775259)) (node (lf 9003002017000365523092) (lf 1022395190134030348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547829) (lf 6124994650483552600078) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 286739) (lf 1908921) (lf 6789122473134578204686) (lf 286739)) (node (lf 52231030431767) (lf 954857687928700972) (lf 7969930296323065118788) (lf 52231030431767)) (node (lf 8389091373) (lf 837756396002263070) (lf 8389091373) (lf 8389091373)) (node (lf 122609976533143) (lf 1022401787338113038) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 9597722763) (lf 3490079) (lf 8191183112428646236180) (lf 9597722763)) (node (lf 8412490009117514285188) (lf 102262903357445) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747289283) (lf 1035922480617537580) (lf 117111747289283) (lf 117111747289283)) (node (lf 122609976598687) (lf 1130517866014703642) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 11879456909) (lf 3211609) (lf 6125039693076896153626) (lf 11879456909)) (node (lf 97318390243469) (lf 837756396002066460) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 116556554731574) (lf 13758980291) (lf 13758980291)) (node (lf 57731273498697) (lf 1022438074040942648) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12416393365) (lf 95666571690012) (lf 8560226086891635212320) (lf 12416393365)) (node (lf 12148170915) (lf 963872580610506780) (lf 12148170915) (lf 12148170915)) (node (lf 12396716465226405969936) (lf 1035941172449427534) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16040714415) (lf 7010456379322219577356) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 172037) (lf 115457101795695841518534718) (lf 7305739393590442262542) (lf 172037)) (node (lf 122606218076311) (lf 837765192095219719) (lf 8191327260602071187536) (lf 122606218076311)) (node (lf 8523341883) (lf 8486430102297896402974) (lf 8523341883) (lf 8523341883)) (node (lf 14564384981) (lf 1022439170734014478) (lf 14564384981) (lf 14564384981))) (node (node (lf 81000834017453136398098436) (lf 3260711) (lf 8191345242015231868948) (lf 81000834017453136398098436)) (node (lf 8486285992611741450374) (lf 113258154016773) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630151012419) (lf 954858786836348974) (lf 56630151012419) (lf 56630151012419)) (node (lf 14832771233) (lf 1022425977802244128) (lf 14832771233) (lf 14832771233))) (node (node (lf 14161207443) (lf 3424613) (lf 8117360110635189665818) (lf 14161207443)) (node (lf 91276186993368266130636814) (lf 927836086473162780) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724082829) (lf 918836587021303866) (lf 114912724082829) (lf 114912724082829)) (node (lf 892971) (lf 1022439174357893188) (lf 892971) (lf 892971))) (node (node (lf 85232590957989897477251082) (lf 116557292929052) (lf 7674638259462424887334) (lf 85232590957989897477251082)) (node (lf 134702591025317) (lf 954876376337989660) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134467) (lf 116556689178708) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 6789194529629104635916) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 57349) (lf 3260681) (lf 6789077440436839301140) (lf 57349)) (node (lf 2214846481) (lf 927840488210939956) (lf 2214846481) (lf 2214846481)) (node (lf 69823216607263) (lf 8486529181489698734110) (lf 69823216607263) (lf 69823216607263)) (node (lf 104576584825608357357895706) (lf 1022438071625023508) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 81605370651179753903570950) (lf 3359035) (lf 7674566193072293806102) (lf 81605370651179753903570950)) (node (lf 11879653543) (lf 125353251864666) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 837768495193604148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 1022425978070679588) (lf 1876069) (lf 1876069))) (node (node (lf 954862087049461892) (lf 3482023) (lf 7010501426313609642016) (lf 954862087049461892)) (node (lf 131403384938639) (lf 95663551791132) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 927853679464792140) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859755) (lf 1044959922616074328) (lf 1859755) (lf 1859755))) (node (node (lf 1946378253) (lf 8321728519) (lf 8191183127821809025072) (lf 1946378253)) (node (lf 93696104730989123407855638) (lf 1026938369496236060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 8322416730) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056518695862450) (lf 8117540246923703418892) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1187973) (lf 3227925) (lf 7305631310497920057364) (lf 1187973)) (node (lf 8338730055520019054755) (lf 8926216246) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1441185969377509408) (lf 7600869300864496861228) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 14832795852) (lf 1022438071759241238) (lf 14832795852) (lf 14832795852))) (node (node (lf 1187857) (lf 3342663) (lf 8117423158830949711894) (lf 1187857)) (node (lf 11611234443) (lf 126452159528965) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 1035926878664048692) (lf 14564270279) (lf 14564270279)) (node (lf 1892455) (lf 1022418282294476848) (lf 1892455) (lf 1892455))) (node (node (lf 1253401) (lf 3383707) (lf 7231979448788838760480) (lf 1253401)) (node (lf 7583703085) (lf 98964368424988) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 112158642765900) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676909) (lf 6789068428839538032652) (lf 15906676909) (lf 15906676909))) (node (node (lf 34636831121435) (lf 86870479028254) (lf 8117423177522647384120) (lf 34636831121435)) (node (lf 105015911276699) (lf 126452293746716) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232775720983) (lf 1022405085738827788) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 7305586271203111387150) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 1138821) (lf 1024123) (lf 7969714093854136991758) (lf 1138821)) (node (lf 88521357615255) (lf 1026915279751708679) (lf 8191327254005001420868) (lf 88521357615255)) (node (lf 1024053) (lf 86869874753566) (lf 1024053) (lf 1024053)) (node (lf 8191327264458147414166) (lf 1022407284896333838) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 10403045515) (lf 3244321) (lf 8117450179329202356244) (lf 10403045515)) (node (lf 1368103) (lf 954875280114745420) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 94566456721452) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827037) (lf 1130524463084568602) (lf 1827037) (lf 1827037))) (node (node (lf 14027202705) (lf 3359067) (lf 7231844337501482516506) (lf 14027202705)) (node (lf 792728653582860428) (lf 963857187447488540) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 927853687049044106) (lf 117656066375734) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13282128667113555558440) (lf 1022425979815510078) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14564139161) (lf 8925921308) (lf 8191345248612301635616) (lf 14564139161)) (node (lf 837768498751226002) (lf 102262098051100) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14027448465) (lf 8412679184486756958292) (lf 14027448465) (lf 14027448465)) (node (lf 13577312605488510992464) (lf 6493974566855176880140) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1220741) (lf 3260675) (lf 8191210130727875624974) (lf 1220741)) (node (lf 105014031999119) (lf 95666437832750) (lf 8560289163674697580624) (lf 105014031999119)) (node (lf 4228243487) (lf 7896161313535881281566) (lf 4228243487) (lf 4228243487)) (node (lf 1777879) (lf 1022401787740766228) (lf 1777879) (lf 1777879))) (node (node (lf 112711552868493) (lf 3457325) (lf 6493947550754970746902) (lf 112711552868493)) (node (lf 1384489) (lf 116557159039060) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 1026916380874407982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1777825) (lf 1022435873407041568) (lf 1777825) (lf 1777825))) (node (node (lf 1220629) (lf 3424615) (lf 8117423161029972967450) (lf 1220629)) (node (lf 91277957943849737030778894) (lf 1026915279751708700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306155323589) (lf 954865383906115642) (lf 130306155323589) (lf 130306155323589)) (node (lf 614443) (lf 1022438074980466758) (lf 614443) (lf 614443))) (node (node (lf 86871821664394) (lf 8926216220) (lf 8560081975002093977638) (lf 86871821664394)) (node (lf 1098979476296319124) (lf 1035941170838618140) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 46734814781461) (lf 117656200626262) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007251) (lf 8117360102938608271372) (lf 2007251) (lf 2007251)))) (node (node (node (lf 598021) (lf 3195149) (lf 8191029990041315360788) (lf 598021)) (node (lf 10805829785) (lf 1026919680013271092) (lf 10805829785) (lf 10805829785)) (node (lf 12819316894) (lf 1035914784036143134) (lf 12819316894) (lf 12819316894)) (node (lf 51133398294605) (lf 1130488178931875862) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 96217938927759) (lf 3350935) (lf 8560009908611962896406) (lf 96217938927759)) (node (lf 12416524453) (lf 9060712538) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 927840487606960180) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280612) (lf 1022439172210409508) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 84022336846697872777953286) (lf 3252619) (lf 8117315077937450762272) (lf 84022336846697872777953286)) (node (lf 8781442908838841073806) (lf 95665833492508) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 954875279510765644) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023323630321834) (lf 1044959922884509788) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214830101) (lf 9060728860) (lf 8117423173124600873008) (lf 2214830101)) (node (lf 3825655849) (lf 117656200593436) (lf 3825655849) (lf 3825655849)) (node (lf 134704738771093) (lf 1035953267077333092) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566517) (lf 5534689832924518449166) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1384593) (lf 3162391) (lf 8191075026037589147668) (lf 1384593)) (node (lf 88255274378863047984037892) (lf 7516635143) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624713411) (lf 94566456148012) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938719) (lf 1044959918186889238) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 5435957263) (lf 3408207) (lf 8117459187627968741398) (lf 5435957263)) (node (lf 12550758563) (lf 8322416645) (lf 12550758563) (lf 12550758563)) (node (lf 15638012101) (lf 98964503232564) (lf 15638012101) (lf 15638012101)) (node (lf 108203214755541699262988326) (lf 1022425978875985968) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 5972893719) (lf 3506559) (lf 8117423164328507850784) (lf 5972893719)) (node (lf 97318524526737) (lf 113254932594716) (lf 97318524526737) (lf 97318524526737)) (node (lf 131406606491791) (lf 954876379022393422) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584211047) (lf 7969660049559096819724) (lf 7584211047) (lf 7584211047))) (node (node (lf 52229017165847) (lf 86870479208478) (lf 7674737348549831868472) (lf 52229017165847)) (node (lf 1126004372998078618) (lf 7895981169550786134046) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232641372183) (lf 1022418279878557708) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 8191029986742780477454) (lf 7986667575) (lf 7986667575)))))))
set_option maxRecDepth 524288 in
private def p40529 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b29b5c06d26d609f29d1c93712c225b29d0c191011138e61a382b69c2b4e8471c8e190c2e07cc70a53a183f607d472f86171d454e7e7648e831c3a185c1038e62a73b245443fc96310fd4e6e3278088a6e7066c9b9495992d625643db53998abe17e4556537b84ba4dec4415397a72605149cac91710eb259443a539389d218d29c8d37510a54e3e092816090bf064c0b641b7836e217a9c6c4d70b154e2e678868119bd4e261eb897b119b25844665387883a108463c53858fc6256e4b0895b0f6d4e0e31a938190d624664af8918a6ff011c048825d01aa226c9bec96310cd4dee4af889ea6a74dec9a98dbca6f719f43438d90a6f310dc21e8d06a6ef1fd43c385870b0a19e4257883725ee1bea483c90726eb259442f5373823602229b8c11d01114dbe33e86811b094db6036827f26d7229c42953698cc22f829b3c4e310ad4d869b08854a6cb13b40c486350b2e4d8e48c936192be242242bc06d10ae25349afc91b0c694d761d083e6a6b7013c1b248a992be22a29acc11301114d5e0ad821aa6ab067c04441c38f9a1f0c9aa41c18386009c0e053558c7e18829a9c6811b154d460be818b0c0517c692887dd0e6a20a22f4c5e90f7e17c29a7c48508fa179a489c96112254c363c0867d0fee4c3246ec8e511b94d36467894192ae25029a5c36906754d261b3835ca5b31da496c48478d92211a9a3c7f50f0e20ba9a2c11101dd4d0e25c86faa5eb25d497a53418f820e6c2f3849700654cfe38a87a0a67b073c0f09066a67742640ef917ea67314542a6533789fe0222445c96311154ac6958806c91ab24bc46a53358b5a180a994c63726514cce3c0884e92971e04417474192961d02998c81f0fee20ca4b4c5c5242521164228968a65f163c3d152df904614343b892dea65b03ac2c3532b89461532427c82312ea213c97a532388764c8a994c5b10c41247e3e087d50bd5213e48f882f109e1ea44b38828a64f25dc48f52f59046195c32a873b25e920d64108834a64b1e3441a532382ba43e2990c7f9106525d640f897512f2213c42289671242195c32a87350f5620a298fc133037d4c760998174870b16cc2da803287070e1403f83828c4b032c2c3461f8c4a1f1c30f48318f1e20843fc845310614c6e28e851b00654c664108829257e4c5e41087f50f0e20c2380c6c90e014c56368879309a2201438853138a2a4b92988c2db05aa1bc2987c6d10daa0ada986d255105d251e42789470e8125263a08339129225ac46049278d9e1f04929927905b61bc2425c84b124d4c2e3248088a61319a498253078ee21994982c68110424c144148967109e247c4ba88e2a60b1a04287878d10421ea43d5882f24ca194a981c96b1241145e28c851700654c064179265a4ca248297fc02f037d121e0538487027600ca97ec347070d4bee1bb87a0a5f31c5437e52f7918a25ea97ac7af105d4bce36986d500654bc63fb8687105d4bbe4b788fd92ae23f2976c1b9037600ca975c7a125d325a44b58950a5cf49344a752e58ef24a5a971c50d10424b7a970c5ab0cbe194a96fc979108a24844ba884f12ce199441487ab0ca54b763c092db904220c296cc3770f454b5e13982bca5ab03ac17d845906c14b4e17d8360a5a31b3c3bb9296a57f4afc4ba52cb90420bac96548c3918623164b0893e90930bac1b58338908f12e4380477d8d921df43a8883112ea25ec4be884f108e21244a7893f118a1c0419c833d095e1cdc06585830b1a1e8a967c327259b045c1c352cb88820da4964c83725760ce2417c821105d14c63298531258f247c4bb88f8a58b459487481f322694b0e176837306714b0648f92bf92ee259a95ec95711894aee462895712f94ae615a879505714ade02982b50f2a49e295ac03d255a0542959c06d11a64ac64a68856a55f11f426a43c580820b54135829887770eec3e083c4836f259444e41b5836e00440da52ad826204bc3eb52ab872a0ff2954c03f0fd21fac0ac519d8f921f5430e5197a32e46742779190a32f13c42769196a54f00fc0cb8088a54b1b44383875ea54709ac14b52a18fd60efa94fc05509061454269529da2f213948c1529b9d6e138475d529989e613d42a65297904e0bd43af51538f2614543af42c985860b248a9529580a60b640445293825a0542948c12d032e0542947c6150c1e1f5a946c19b04c54a2e02a84f901114a26413845ea50f0f9c942c7eb07854a0e09683b502a14a0606080c324ff1de4190527d822a098a060c03d0181229e4b288a6a4f30b5493c527b8026000413e876f050149e6029826b057149de02982d7057549d600a8009000201b425d885111db258c47652738b420222938c2f5064e0c842018099022e030a937c8210ff2115441b526d8a060222935c12b02ad49a63cb858aa4cf200c320861c91af25dc46b5265908a25e2931c4cb006549861ca83c2a4bf09241a582468ddf1b3c37748e390421e34287882f0f5e194a426c84d11c549760ae821aa4b70a4c92cc6cf09461bd246cc96b11b1495e410891f1242213c422896712f220a4398882e8f67219c4b189048ee720844198979108a2484286877324ae1ecc329525790421e3c175883124ab1d044bc896b1291494e1cd82b8a4a3208c2d586610ca5493e23e84f30fce1fa4254524d92ee25d2925c48309b5492603e80830711) (ReplayFast.packedGroup 6 0x17c2a0ac83b10d1504e43f8842a82319d425185b10c6e1fb42f3532b8b3214543ba86752655503e3ba932aa81b027c077540b826606f2a04c5990a2a1602a03c771105150163ba87ed27ef128c37753dd8ee219949d592c110514ece08980f2a75716b4332850d0ca54e96172872ea73f16ac9c8c50f0ca54e3e099816ca71b187c30e85b902d94dde24786dca6e7244c3005365822203ca9a1c6610be14d0617587408b071d442c1532188fa135a498c50d12611df6410877ca61b20849bb52e3873a4d02970c03527214b2e410930ca59320849644531904614c2938c82724e14ad60279404a507008c9c64e159c2a4e7a2f8c81f0be14a060ca92b49c7300f4940497782124d924b5c7fb268525963c792ca92c71d9497148e38d02238a4b0c6c927ed257e0f093dc92bb209c9d5495780924e3a4aac6c9274925360298e38928b0b8c9b9493b90424eca493c053124d24de0c883e690931e14424493590424c82498c82325c124be0cb92828dff1b2437f46dd8d8e1b720a1c03702851bee36486fa84ff00e413f428180720a0213ec03904f9124e01d8492892300ec24840b3806a02ca05ac035016902be01a80ae816300d405840b7806a02da0b1c04902c50586024816082cb01240b2415f8092057a0a3c037028d035602380d481b3011c06c40d7808e035a06ec04701b9036e02380da8553012c15442ab80960aaa153c04b054d052601b8148892b00ec24a428380720a0a156c04b0559051601b8144897b013425e44bf809a12fa25dc04d0975130602684c09067208441946fd8d921bf2495c96b1269242e4bb893a912725dc44942ef929a0bba41fc94d107d239e4a688e6916f253445b48ab929a22aa431c94d10c521b64a6886c91e7253448548f1929a23ca41ec95f107922d64af88b49107257c441487792be21da472c95f11e122664728898922324c448848979262225a3a0c9570e8124764ab895491932584464490f92c2243a475c961126d237e46f88ea921b237c48e48f791be2432463c8df11ed22f64978944917324bc46348b1925e22e2456c92f115920ee4b2883a911b2594495485b92ca223241cc963107121664b188b08f6f25743db42ef917a0bba036c85b00d9214e42c806c90a3214c036484390a201b200ec843003920fe41f801c9083210400e483d907a007241dc83b00394be63bf86c925f124864bc896b1242196a992c82126490fce41283f29053207c4144837904220da32bc8230cad196e411865a8ca7208c32946559046195232cc8230cb11b7e36386de8dc31b1c37046e38d8e1b8a9f8c05527e14fce02a93f2a7df013c9f7485f80a2217a9a2c04f26894b5e02992d6a56f0b5495b52b980a64ae2988c6cf26214abe02a92aea5ab1e5c96a531d80a24c72978c78d25e14aae41392aaa5470b549515291807e4a42949c03f25250ad602982b4856f014c15b42b980a60ae215ec0530579135e02a84d689b7015426d44d580aa1352269c05509a5136602a84d8a497015492542bb80a60aea14bc041052d494e0299252880b209c20240c7807a031a061c03d018509de36a827689131b4c2444157807e055a0a9c03f02a5054601f815081e3013c07840f5809e03d2388c6d10e2149ae01f926a82df01440b7417180a205c20bac05102e905ce028817281e7013c07940ed809e03b2077c04f01dd031601e80c4819300f40644155807e05520b6c05102d9056601f81588de31b3c37846f38d9e1bca387c6d10e1d1c36368870c8e171b44385429580820a5214ec04105390a6602082988537010414d44a78086129a252c043094912ae02184aa8953010c25444ad808612b21fec82707f90ffe41383fe8803209c2004403904e100a37ac6cf0de94fd602793f4a7d7207c9f5530f80a64c3a927c043249d20e641c801c98130cc4604540581da0284a01c0a30ebd5006a00837306ee31c2a00ccc506d2326a9ffc4d70da612143eb53fd8eae0c0417f87d727f716dc2dc8032a7f31d5c9fc5397830a00ec9cb53f98eaa02a497953f78f0e1bf29fac1130ada4fba9f9c56b27e3120c26a53ef814603ba9f6d3ed0d0e1a3462553ed98761a2c6c553eb904620846ed53e5a7ca4fa602a861ea7cf1b1c3648ddca71b00ac28e938ca7cb200c30f8621090a13529f1c5b10bd94e9e3f493a6a7c33f1c84c81dd22fd4f7e28e80e701514e6e326939aa79b4f345d98d5f0cc635a29eec1c903ba3e629edc7e90ba61f5a9ecc6430c3d4f5e7d1907303d645fa9ead03f2422157c90753d3a2f240642af917aa7a3449c86d820720414f3e0118025037d4f369e6866d0cce36aa9e6cbd10cbe2f9a7e5d09f228607447e553cba49a24ca9e3c6c90f161ff49e353c9933e19bc53953c7854a1bf29e2ca8b0cd62a329dfc03f00864efa9e1c43d086e29aa45fc957117d4f0621e8a0ea77f191c2f453bd83a23a029ddc4b91e814ee601f8041276f1fac93053b5a23241bc0e88f9ea76716b433e86549207255c48153b18cfa20ba9cbc5c7272d4ebe110928ca69b4d349d7493f86d224fa9d7c38d07ba0f529d6c2c11de94eae1a2834b08094e460369391016d24fe1758338920324fc4b08900a75318ec30e493992ae24e29d3c6470bd9219e023896310ce035a9d2c7870df521564af885500d9228e486825d11be228a9b0c59526c2)) (q (ReplayFast.packedGroup 6 0xcaaafc06500d60cc404682a92a9b02cc9ba88b2aa9316642cf84a70e4a4cda374c56f0c2e134a321c099018515ae321917d09d245dc271917908fa13b48bd84f1230601f4038806909ba3ac475986e90b7a5534839924f2ac615bc2b985710ad6166425386d70dd61b948ab875f2aca1f543e385d30b624ffc8bf870522ba099cab3819122da0eacaaf954927ad559e80c918121a6093409285f7042a31144ab8c291102199c43a8144aacb190c8be84e322f213a48bb86e92a9a493c2f5864322fa13b435a917aaac711f426985b10bd614f42d2554d8dd2190c8be84e922ee138c8bc847d09da45ec26e818d0bae5534253859909a6135440286a90c415536374864322fa13a48bb85e322fe0634869814b09c645e4276917b09e2460c03e806909ba3ac475984a30dca16942b785730ae215ac8c09019049a1d7c2fb82152ab2552488e8fa3011e0764328954caab302940df46e98c8645f4274917709c645e423e84ed22f613c48c1806b09ba3ac475984a50952166436b86eb0dd2134c26a91570dee2014382915d04ce5564839818d032e4ab4869916d079a0aac45988a705020e840ab55598c8645f4271917909e2460c26e84e922ee11f426a870522ba099c276917b0a6a3acc758853f0e061d7c26985f30a7a45fc2a08fa300fa01a409f81eb0b8a557c1d5916d0322434c09281452ab221cc80c887f014203bc0f88956aabf01a403582812aa6052294ec8591149190e94e917b09de460c273917709c245e432184dd0c96557aaa9c8ad10f54a760cc819321a6554c3258815253955861e682670555557e23e95230e4612a294ec55900ca13748c1929d09d615bc2b991772302406423e8215094a14842a0853d1f464f5caaec08d01ae02c4aadd37510d15566839806900ca14842a08fa327ae02340a294f50161554e32195532aaf1aec8bd5555828654140b0555389ba13842739179288a45daaa8c08d01b1553e2ed8152aa9b04a40d981611106223aaa5c097021a03baaa4c09b2a8f04640615263a7f654ac30e816b24c5551616e8298a5d74bac4145543a636540aaa0c2df052d4cde0219336aa7f1174075845eaa7b16b42d48daaaa771cc496d553981fa03ec8b355378122035aa9ac10901fe4052a99c4ed1e9d54c679e8eef0df23d5aa97c5c5028954b673985f71e9954ae9fd8620aa531fd498b92f712a9549e3e495258faa1882a91c4f326415486133827caa3f0c5c14b551d880e106c20e8b32aa371bbc24f9320aa330d2ca8bc111070154561ce946eaa270e54a37c40328de0ffaa88c19902b1543e17a8400aa1b157c302550b873a100aa84c18f02e5541e08780f2aa0b21d444055038f261d7aa80c099037d53fe04f81bea9fb043406454fb840e4062a74c43b29d153e61c694a4a9ef10141ce8174a98f0b34958476d8eda531aa7ac86310f153ce03e8386a9e312142dd54ef8a1a14caa73d2b129cd53b60d18402a9d704ec2dd802b037d53a60ae87ff29c1539e48d8630a9cb4ff41fe54e3826605baa70c3dd071a0f5aa4cc43f05d65262a6fc97f12e220d441987310f5220a2a6ec15d07ad53463f887d6925324a442588dd12fe5342a6dc83b10d20362a6cc07d02a54b263c792c8a9af1e4c40284d10e15535622a8934a9a71cfc1f954d1889e20d4419873d0f620fcaa67c78f106953361788360a9970bc43af54c98b561952a63c48f0dc5531614983c2a9870e549fe92aaa9830f6c1eb54198fde5062a5fc829257e20caa5ec3270a8e1bd2a5dd3fd080552e62cc94b78a2a51663c99458a96b1fbc37754478fce511aa59c097006552c6400871099831e3c66052578fbe495c97a54af831a05b2a56c2930de152ae1528338a9534bdc9e354a7900a1c32a52c6c90ffa256aa51c39507fd52861cd82b4a93f25d441953418f224d02a4ec3010801526e389870ca4b71fb492d549981a61e4419d549790aa21aaa4ac75d0649524e0ae87ff2669334e0c981728823334c67d84111aa5334e215841919a5524616c82baa91f0204253548d8bd617a43f684a6a91716c42f554898bf248caa43c4970bcd52161ca83bea8af1a34a2b5483a21607ec8265481831e05b2a3fc29328fb1ddc37a547b8eea12a2a3cc735105151de3cb875ea8eb0bd41fe5473872a1f5aa38c6cf0fad51be17d8460a8db212c4bf8832a85350a4697546b92f2211441454698ed61f6c4145467814203d2a32c2f52555518e17f946186020e12a2fc09b018151761438320a8b716aca2754479002511aa2cc4d10b01204e3c987bf0f72134438588130c394fde39193f6a8af110c992545589021292a29d2570ca61cd439d8829257e20baa27c7dd0cc217c492b865312f2513aa28d24d0ca6513e39d882ea89b1c4c257870aa88f1c8c988c70b0e1e1d0c3ca9311288e0ad2a25c7950e1551261378294922324444b8544784d61bc2a22c47d09a5510e2d885e6a8830b6c15a543f92e220a2a1ec19707cd50ee1d98150a8734c0c329449f8eea127c377543792b225e2a1ac2fb06c950ce04f80eca86304cca17c19102d950b6173872ea8570bd42015429884a2e2aa13c2e307cd509642988b1054d508e0cb8150a8430bec1fe541fa24217e4892541d813e03d29fbc77527ed506e9568150a6ef1db49bb541985260ef2a0bc979260624c22f8d303108a) (q (ReplayFast.packedGroup 6 0x191c33a84a30bce1bd42f485b5051656c24b1cb5f12c62d5aae5c7231039530625c92f10d0e25f4481856492c72d745b087a9260e1e045a889630fba2d4c32387ad0f521f6433c867d16aa200c2d8861d0c4212bc268815b16962d6c21e92db2a5225ec38988cd29822072ae4c71306ce1e82acfc43d169550ae28692ca87db25e4981897b103e26544cb85a70faa16c45aa8b570fee1a1c287865b034650ac5a49461169a567c1f6925b12b61b1c5ac54618faa5614a308402a857104c2148b4d28562cb2ae3c5992671496e3bc925aab8b10bc96d55c388aa4972ad0c3672b4157063e483bcab571c4c96d83772b5625f2adfc3952b7d56c60a785172b6156fe93083bd032e054aadec7c9080556ee1498777064156e63d086df2b6f24ac4a853cba7961b72adac4a3169d56ce92692da92c7258c41755b18eea15342aa86ef02321cb43958088ab5f0ca4192828705ee00caad6c7150db956ae48e87a0ab5302fc19255a78ff22d2aad2c7c71039568e973882eab4309e4190559f969a105c59654ad8eee52b2a61c82729855676016802702ce54aaacdd2ad2b0556661d5827caa07135c269929f2a05565e0b88137826e04d43eb5595812e043406080c32a9603b4ac9c5150f2e532aac8c0190022157c06b84bb118e21c2ac7c02d044e5202ac6d5771085562e0928146ab131d0c3a88550a96352c439745578aae1d242a755878a9614ec3af48a38212228c2c9558587360bfc201556589be11ec0a295650921560e0ca8152ab0322b4474557f8df20aa2abec7770de155ee084889f121209742c981f10ab2552aabcc6f90552130445dc8c7117555de43f885902be0a9c0f8832b01d955d6080803500920494428887526d955ce3a5875d0aa555c60168029038955be0ee80b6a6db07740a25101824e07240a24a4b876a05522c4c8c71111160e2c1858891730134024910086f7214c45c837a946f110421984391a1128ce5258a37089228ca38ec04b0072099c9b682a910b22294421871d04fd237e24888df10c953ce04194f2aadb057c00b82a6aad70b8c1c355698f721f1c2f555678e861d442a954cb8ef2532aab2c8df10f94db601c871b0e2a4db2ab1c09110cd557ea8881530fd64ab2975c76525d5555e2728854aa9b021c1c355498e921d7419055478a6e15143af529d859600e4024817d2561460e0c281250bf2058a13ac541023200ac061426584ca45f413a918309de555a8bcc6eb095104e609c87d6a2ef04940a2515d828a54144ab4c0984de0a62374c2d505691a3e2ee81528b37050c00880ae8ad71f9c37842ab825a054a13ac265102a45f2132c06900ca01ac26e84f109da138c274918322f645e48bb847d04ea434c15581130232047c80c8fa322ca023413284a70dd21b5c37585590ade455c8c0830b0bee085406b886b110622a40b0801704fd0996276917b055604647d181132032023408f916500fe09d486984e922ee010c271917908fa0154278918300d2019426e8eb11d66148429a853f0b36134c26a85f3100a1bdc38187050ebe45742b5955f0166099400b826710c2455c44186eb052e0a640b084a905ee1fc410385b100661f5c09c911c8ad70c1418591570dd609b414b42ab84ea434c274917709c645e423e805509da45ec27891830ad601a403584dd1d623acc99b82db05c20b9c172915d22ae45b48b28267079a1a3c29085410a6a14fc7d1830b181240642b984d309aa17cc37b870305561d7c45880a1110e03bc0f88164981301940358331011a5534153468f85b6457486982e722da0f3417291650b4a15bc2b98571230240641268363042a302213ac4e922ee138c8bc84ed22f61374347917f0a7a09d480c87258ae6044c2d2427589d245dc276917b0d1e45fc29e86e90ab209d4045808d2a8e3e8a374c4f1230613a48bb84e322f211f426e84a70dd6455c36b84ed22f601ac26a85a50dee1c1408c811f22ba3e8c8b2826706624a7213ac27510d613a48bb84e322f211f426e84ed22f61ba48c0856b00ca035c0f8820f271e447213ac4f1230613a48bb84e322f211f426e84ed22f61a3c8bf853d094e1bac8ab86d7008601542b5806b10ee22a413a87050e4a457404482670232047c13f8fa30616459213ac68f22fe13a48bb84dd09c645e423e84ed22f614f425285e320e613c48c184a70dca17842e985bd008601540348eb11d66548c95793f30c3615c43af87d7026a09d4019809b014a3e8c88e892d824e07440a2468f89c645e402a84e922ee13b48bd84f1230615ac03284dd2a924abc2ac857320321a3c29085410b363e8c99b808d05b60b84172915d22ae4594198830b2aa2556c059468f89da45ec271917909d245dc26e9549255e15cc80c85710ab2548c30d86130be64fcc23e86e923021974021805509e2460c31480651d623acc25284a70fda1b942f587d70ebe04ac13a80330116029488e8651041e1a3c06b886d1259552626e84ed22f6138c8bc84e922ee11f402a84f1230615ac03586f70e061c148ae95492ac6168c0898119023e129c80c8fa322ca1b5c375833122ae099c94ec30b05524a7413f556389ba138c8bc84e922ee11f4269804300aa13b48bd84f1230615ac7588eb3266e169417082e50a42150429a853f22ae45947d1875f04ce0c2caaf9019014203c407782f902d6) (ReplayFast.packedGroup 6 0x5a4e958887902895a46086809701d95a3e0f18dfead0b1d5c3e986cf0daa1ef419283212bfe5a12b46c1012d17023c0574ef788e211cc77b56898d9e1b54aa25687821603f47175685877e0a62b41c18d0256054ab40c3a9074e3912b3fc083051a0562b3eceaf08de3aaab3dc113012e59e62a180c2acef0b341638eccaceb00ec01c8ed4ace713bc2758f30a6d7099c9b5567183be073471f566f82020424703459b90ea166ab36c5e30a8e12aab35c0370076393ab34c1112ccf0d2c1c35665804601bc06156258f8a1f4430e874d0eaa16047218ebb1d6e3afcb128d791d8d598e1da9606acc3012c0238e20acbf025c078437b8f3a0deab2ed65d1e160b0c77a565d85a20b1c771460789ee181ab2dceb503923a42b2cce510bf238f2b2bc1c92cab049c9cb56539e921e7478256519eb6073c750564f82f6060473a95ef1ca935e62ae85f51af159360c7964b8452098ab24c74d0eaa16342c08e7b1ce215742fa8d831cba591e3288e76ac8b06540ac564382fe17dcb20c161273b4e74316563f825a055ab1ec1cb2c7957be0c695eeac7b040404781f3015e06de0db825cac77138442856078d9e1b54b0356399e263c3c2938dfeac6f009c06156358db23ad2b19c17b02c158c602680491ce158be2e481e116d558b63e287d10da21b4c31186210ade1352b15c4751e0158a639f8658ac4f1b3c36a82e10531589675a85c71d7d588e2ba954a8bb31b3c36985d90951588645e88528c0f1b44369860709ad0dee198837aa69b1ff421c93c7054a4d3229ec53d2c3f13ec253561d879a3982affc03f2bfd586e0cb8158ac331b3c3688bcf179a1c545e556178d9e1b445ba8b730e2a2dc26d9c6cf0da236c46db87151b65585636786d100ea01cc39756139ebe3b2c0e781e12c023a9472d807125255846b088e0b03ba395ab08c1e103ca37c2b07d5fb103958367618f1708ea3c12b00cf5f039e5802b05c19f01120b8c16f8322ac132164421560785be0a62b02ceaf1d4e0eac72156039e823d542fc8e7aac033a947af81e103ca396c70795ff825a57f604c92f2abf71b3c36895f9810a020c39755f78bb65442afac4b91e8552b63f794acabe718c4478891aabe31ddc37755ef82560542af6c87d121a18b2af5c47d0951186e473891a8c27184c30d87d6abd3227443a8142abcf0b6415c55e5825606340b855e384d60a52af0c117018157761cd82ff07f9574e0ca8150a8831c44a20870aab8b1de419355b5901620443eb54d1822a154aa50c10f2865093e028804f049d51c62d6865aa89f1fe496d429d85be0a72145c28b16b950fe0168298a763100c11e8460a6871b444028b56a61b17b42a385ea96af16c4a68496b8d9225aa5aac18f02dd2d4e9608658969f20a4960939085170a2c5b0499788ce4782409c84b0eca50fa38ec2cd0e390fb60ae90dc879f06440b9428b96ae0fb45af876505160f3c4148665169e14544098b5b0da21e4c97284231659204e3c08b5f10260fb41458765079e20a49d88b55169225f449c89790b5a1fdc3328b4f0b3214543308b530cba20844ca89970d92191c4ac838b2686179cae3854f28c616d4a3087430eea02641fe81bf16b210bc11c871526194d0e1459342a7632d7c3328b4f0b32145434893b128b224cc5ad924d289d0f3e4098781132a265c4138967249a2d245aa83cf0faa1f1ca388b5b262e10bca725471904e1e045af8967249a2d245aa83cf0f8e265c4ca88130faa4ff42d383ed12de24e49d88691264e24743b294d70e261e7c2c694590a1219640d18b4b080a1fe4ae243cf8f02259c9268b4916aa0fb44098827079e2d6c36884d129ae1e4c40287110fae0b6ca5043cfab6a2d4c2d5878112ce49345a48b5512de25044b6881310420a2c41386c90fea4c5c4ad838b079e1c545ac880328e156d61f6878112ce49345a48b550d2218dcad3944f16b5569e26888050c39513eacf9316a7631a445af876505161974330866516a62d3c28a85990b6218dca2c85e716b64d0e24584a32b5a2d625a4c7f727610fb65af876516a22d249a18b57260a574c5a985b116aa1fdc97885a70516513c9838b4f07da2d4a9a1cb5116921e049a195a7105d4d0eada8b5316be2d244bc9303108a4d0c5ab55b58c8e2d7c3b295dd2b69577e3bb8324abbb2d7c32e930516ad56d65af876510262d243c088270bd6179caee8b5b0da220043eb92ad16960e543fc9423105e20744be871312722474ada55dd9026179c2f58b5f0eca2d243c08827268e25f449c8903123a56d4aee87130e2a2d6440e86cf0fae4ab41ca9422abbb56d438a8b591006128c5aa8b4f0972163c2858564ab6b122c145879f0dba2d642c795b49027569c40987e916a52d263408b5690272d2433c8b5f0eca1e0414595dd105225bc4b689671282493496d8b570cfa16ac9828b5516a2577c1e7881316b50f3e410828b0d9225844ad83cf1695577e38994d716b61c543f38b58abbb574c5ab4b4996be569c20f8b490fe22d5ca2d8b52a2a71b448a952598fda4962aedc7eb072a0ef2aecc43d25b5575e38a877f25f5575617a846107f9574e3308b5eaba3218405755cf900a1c2a97dc76925f55736a2a84a508fa1872ad8c93912490a2e1458b590fb62d7a4b1c4ff094d0a2e3ec8995132e258c5a7877516be1f743ef8b531692)))) (q (q (ReplayFast.packedGroup 6 0x2cab71c0ff2dc55b9607f96e4897b13ac25e56cb82fe5b2ab4bc2c12d2d593e0c4964eac7b05ecb1e55fd807a57f29b6c18126d9557607c955caaff0b1cabf5599859656622f8c6610be118ae08b862aaf2b15d4bca578b89f25e2abbfc2e12efd5dae27c976aaecf13ecbb3574f8a325d3ab7cc10d2df15ba616f96e8adf70634b7d468f83321a3ab73c4ff2dcd5c8616d9720aa430b04a9056b984765ae2b46c1cb2d19292e0cb8a4a92d71e244b5555181f25542a8fc2dd2a3d54e607f9538aa6b042ca9a53f78fce4fda4b0c7f512c1255e0bc895692ab1fd44aa494d85ae2532497c03f125d2d361458b4caf2f0434bcb56d3812e5b4abd1c195055557ae27995eaacbf0434b2f45d989fa1762a3fc7ef28fd51162799444a7e713d49f952b784d64ada957c4f3255d4a8e02092a2af431e5c0758364a4ab1b2492a9316af3f07ec0ff903aa8d751aca27576987325da2af6c1852bd95e763408656a6ab499441b462f85c64d52315c2dd062e0e221dcc19702b20ee41db40698c5601a4317579b8fda1bcaac0c4eb0db2030c0608521060a1254ac097908bcb175c2f287d6af3317e40948162af2f025caa5879701d957ce2fa95f30bea157425d579584824ecabc9c04902fe2152a5ac295296a0a5abc8c2c70db2099c13f578f810e02043cb8386af1b1a5c30f540385fa0d5ca01578b8e0a135206dc561042a036abc4c1130aea5e1e11d940caf0b1d242c357838c7e187abc0c7970b095dfe3758298aa5f049c0c281d52a5d5df62b08592aef70b4c0c58854aef317d43195777831618d2bbac1172ea15dce3d98592aee30eac0a445438232150c321576f8e861d4c190526d85ca49b2bb6c0a7014a1d7abb5c7030ae21352b97c1192e5d5da61cb8032aecf14fc37684a68dd309ac374452d8ee21434332852ca6e3063c9b8461b89ce170429284918c361242a39c82728e55d96285852caec70dcc3d057618da61b443e887c50c3a36fe27a84d4989b364c6268c3d0cf631526c9cd931b1a1a0c6df4d938d1219fc6c94363832a098a1adc3630ea60d6abafc7850675570e364877f128d49beae18899130249baba5d74b0a995d563459754a8f751ec2a9454f8a9e154c3ba95eaaebb4bcc927847d0fae0e6c019575b92de24e437157598da61b3c25457578ff22e32ad6c7632b595d56a6a95c3112e25faba9c1152ea30264060574f817a0bdc054496992d2426aba6d04d246e157c917574b8ef203042ab57498366222c439517782f245da9a1c15326860542ba3c65117a955e607780ed0ab20cacabc48d587c223540af5745ac421c7aba1c4d32dae135a09cc13b02715d060469740a4b31dd492c574181f202c218ac3150ebd5c362ae970cae7f020c03f8262ae7b099c153573b8076139c9584021804a00840cc8501011106de0db80b0ae7313dc044573781225b8ab9ac1cb006a04240bd81f300925ca2b11c2412c455cce27a857309a55cc6958891b0c651c2e400870aae5f1504061572d83e2098ab95c161111224343195729a562228412e5679823259e2b93c80f101204da194c5f32c650c7e18f874b06515c962c484beae470884aca461b8c3618b2b90c705057157a6af4825cae3f0744b87571d89fe12a2b8dc4f909ad5c6614a95f105315c5e2a380c2ae2b0454061571388fa13cc2525711820a149c058570f811e02c2b86c4e109754dee0bd81f326f6058246ac8d5110d5c2e16c83e6a9c7087ca715709811a5c1e07c80d6ae0b04dc0b7570384765652b80c13302e15bfe04b810d01855bf623d85ff09755bee095823f02dd5be6aa584592cbd5bde170928a940f04ac0b84a05940e281404456f5813238e2b79c12d2a9d555e0269556ade300840128088803f007c0118088876f4ab40a943b1876e0ec43eb56ef89c215742c94609846e18222cdd3750b355bb60a892a925595bae401880109ad5ba61d88298adaf1e4c38651018302440204dc09b013a1d7a304c6092dad5b9e37584a6adcb158410180d6a2f313fc8bc55e385aa578ab71c55f01ad5b861039536ad2700dcb4956df806e06142769692adbb089caca56db97362dc42098bee897b11ec37c84bcadb308e4a19468f825a1a3ab6bc19329c55b5658d8b210d022caab69c10d01815b4601e8115011115b62b685770ebd5b3e24084aaa79b4f34b6796d10cde19ac5d556d1ad9e2f243388d5cad9f19a43308665174d0d3e2bc857d0ebd0d161a2834f0ebd5b3611b94e2ad9717e40b056c9824e0eac0a140b3861602cab63c4f90e0a4fc2b62c267116222b413e8369054d531e01c817f009213c4a6356c3824e07540c285c52bdb57b40a256c1805603c2aa7c1992a9d5afe01480ecad7b0b041338280ad770b9c16f86f0ad7315eca0656b78b6218ec3f485eca2bb05e4092820b03aa4572b5ac8f12562001c25d526d823e49b2b59c09101a95ac60ef81cd1ee15abe0f181cd1be95ab61908327022e030ab55ce470df23942b54c5f91cfd5a9e36f892b925624f2ab7c1012add5a960ab8153076a066440e56a3813e4bcaafed6652bf95a061b283869d9f5a0476783ad1c955a8607d8e2ead3f1e7475d569d8fa21ef424585c70bda58622edc5db2d055a6e72181851d7d5a660bc812502bd59deb398f3909ce3d3a9d6d677275a3b82b4bc3ad2a415a560c481811ca9) (q (ReplayFast.packedGroup 6 0x61fe2128b30ac130f5c1ec839100965824154587db0fa1ae435a9194b0fb48ec360919eb0f7023c08081cb036d61e6234847522fd61de0938142abd3049c0c095e88b9f00dc01d85ceb0eb52b45cd58738fde52ea8bcd179103961c60d5980891871b24461586f80fa58dac36d2ad02ad61ae2c7976487630ec46aa840b17f961a63f08767302e4ddac33c46b22d161962e39198b0af1e0cc2b586381320712c30c02702a5617e1118262b0bb1e5c2c0585b82124deac2cc1390389615e2c7879eb0ab072489d4c5583523152a4dc785257a2474424949b25f5230e3fd895a8dfb0ce446186fcb03b4af448e83390f42526e14f949a908322b442057b5872e5ed2903c12d02a9197e32f981ca3f72154abd5093a3f6424c90358538b56198cc28c50f0cb140968d19025042a437abdac2f32f695a9628a96a4b09f155c279854eb09b010401e831eb09706940d58be6b093102c2048b44838f00ac0e35847840640bac22c4fd0d85610e2d084a8b08351fca5684ff094935b63b387631ad960fe2cc983d8a2a154a0e3c02f038d60ee6118409180953163f794c4b073133c8ce5837a2d240cc0fd90eab06b5b4c1255833810601f41c05831a2d6446410590ceb05f0b8c1c0582d850e0c9ac15d0d9042a407a28fd19f0b8a466a23fc47f0a3d47ee90385c50b9247eac14d02121b608548cf579faf3e60a2849d0910b82424ac14d17521a2085480b579faf3e43d41018ff2b04f446c8ba820b21a1609682a907f042a3f8ac11cfaf1eca08547c35821832e0aaac08c41d182547be17a83950805479e8f991ef0b82479ac04c5ab0d06143c32d532f8f064cbab53c2031fe15a962cc8586ab73108460255b185f61002ad4c421191d364e29c85490ebd0ec6c048deb2b521ad45868b090b7a6084bef87eb076204b415595bf010a0a4c1438de30fc2604c3bc85171b264bfc0df84a9013215426c9c7630fd656fc13c9807199234cc1b987852d4e37a440096a50e2656e21d8d4650fd60e545fe86b50d721ac434f8b0d1612209c2de9261077e0a4c143880b102e0f946998de30fc219dc1d88c6708c2094c6c98027026604e4a9598111cc1364e3bc82f502da145c0df8099013e0c942a8834d2bd64a5c2c397831b263b1a1d8cd3304f22c345848827300e06e40dd8cc90dd24bcc01996a7076212143878de8ab53608cc048deb161a2c242de8bfd2fbe1facad497a3025a0aacadf808507ca0a4c14395b10ef2145c6ed8663304a601c97f81bf095202642aa58259bd63324a798373303747542389168ab63378c2de8d77095a19b4247981aab535f7ca3287eb072a2ff40d18b0d16120bd44139261077e09e4149828d101620641f28de30ec6376c33195b11aee1de493997eb304a088c946846106fe56a2c12cbfd0d8608f463381bf04a63b0c09c55b18fc2123cad8981d8b566072c11d80930430bd420183952fbd607e4018620b03b143432c51d18136030a8b6d1d108e645b2c0dd1fd08e24622c0cd6ad01320c9ac0bd5b70f4156c6ad886e2b02b145499658138b7a19dac08c15d1b994f8608b80c8a11b1d0c3a8854c998f331c84681e127c1603e3c287a0b01b1c8cc05c8010e19602664f842117f94bfe01592feb00f1164be05805a232075c7cf580380da23dc2c958018fce1c8ca2397ff8de21bcc279847d0eea1292bf1c081010a098a9f0d08d03aa44629ebd3e127ae07840f28f78a11b418c0e7906e998f45a484681c9226d327666397e319395d162779744affb425489d81d11f855fee02a84cf00654d2614f9348aff30464ba857f7a6061962bfac7151bd15fce2c68556afe3242c4a757ef8236098abf6c2e50711331e1bb8369198d480690490f10bfe4802bf5c0a70132154a903d207212a171c8fe57e98b561962bf3c051009e0932bf2c11f07115f8e1b98c72afc3467442f8626afbf2ff4beec41d19fd5f6ebed84390876302abedcc1d087e32a2becc8230b562562bebc11107115f5634a80eb04955f4e21d8d32afa347b484685c723c94cc6221868b26614cb63cb932caf9f10f4a2757cd85f6116420257cb88861a1441957c988861a1441a5439969216b433e943912f15f1e04c80c6aa830e54be3812d24c255041df57c7872a56fc14b808305be054c1df57c5814e06fa467c2ed071e0a941ea8339257a233aae0c7b92b815176179945caf871e541ae95c90e195f0617d92aaaf7f03842c157bd825605babddc3cf02e606341df57b98ed61f6c36f57638f0a5d8abdbc2fb072a0accbdac28704ed49ce2d19272af670bd419057b1af565612bd7c41d08362ce2bd6c4f909a54cfe1b9933eaa8b1de4ae2954506495eae014802d037d5ea601482f32d595a9e3b187152d4e5e9e38a93c6ad3b18a4b4e55438da2550a931c69724c552ee41394baa9cb209ca7252e38faa4b8a92ac82124a951ae3b2946aa97b1dd4a5e449189d21242b62c2cb2d8923560be88d4ad0b1d14b4256b5809a5ad29fec82727f94ffe02a93fe8a63143429857a580fa0aaabbec4ed2ef95dee278977aaef3138cbbc57638eca5d8a9bdc12926f549be345926eab2303fcac8559d80f25672abac17b2ae952be09594aea9831e34a60551b8eea546aa27c781289d5e660bf9798aeef13c4bbb577183065dc29b8c05126e15b260c196c8ae6f03fcb9b40b38206) (ReplayFast.packedGroup 6 0x19fc9d552efa5de61aac85c7153215654e3da83f2a583197c96096e8a8f31984a3c5951809a012cbf4594f895e0a7cbf453558f1a1a04417493b8cfa4d5449d562183466022390d6210e4165363c097c8a817027ca05594b8f021a2c3fb882eb2931604ca3c4f709ad65161b9932eb287200c40e59418916179ac9fc11b071164f63469324b277199ca1c59398f0250e2c9bc7f7129564d633d93dcb26703ac99692690b3a135ac98c38d0fca2562c97c8350be225e2aecc7f92bb135461138582973b35442128b9cb25b13142c1592b8cae499449a434185ae09c41a082b4b253110c5d1536b85824daaab6c883116a55b2c93c08d01a964960b9816d100604dac91c4fd0086013c088862eb2430654949591f873a1012c8ec395104e0becc0384032eda06fa41fc83f112206c2a3bc2fb28ed631e42598c6a72316b433d9390b2375ee49d19468a9df199ca775919ab92000ca735917824a5a4ac7ac50d0e81124e2758492b0931034c24577d81fe5df206dc0ff01b556462709590ab3b01c4ace58d18fee63d23f7c6cf0fdd1db63f0876cafd31fd4bf456e98fba63429bbc7e126ed35b63b28d6c84df09bcb74558d809656323bec7f50ef95d7602a975caaf30b1cabc59159b7a198c5ee590d810a6432c89c271057964461468320b21f03ac934590d80fa1692c85c77f0f3d172e34885caaaab0494aaa532f8ece4cbac84c40b081a2ff2414d3a31051641e17982b4b20b102c2038b76b1fb11f425354d391b24c0ca6958a190ee45dab20c7810f3d57260bf9640908300e442096bca6171e7cc50852e89431fb42f785eb09424c2aaddd4ad2b9256ea3f8c7f10bce17ac24e98fca9a7534c32d5903904a1e3c1768740915f24344575901b20207bc0f38fa2b20345fc0f18fc6a82f505c41b58bdb1ee1a04c5e58ff98a605746de58fd829e0222c7dc48b0bdd23763458dbc91b723744c088db109616b433e88370e76196ac7cc621100a4abac7bc78d0d0220dac7ac78d0d0e20dac79c10b10a161ce3c7987292d325a490a58f185e20d7a189c31306321d7ac39c78d19695d960f39072a9731a44a5c44998eea145c24c8032abbf0bd4aef449989321532399c5ab0e650dae175836b0621573e3ca95ceab67122cbb2553b872a61ca39cc13502e91cce330953b0e661ce4ad98828b1df19acc6f58b98cc61a140d398b9105d63b611d94feb1d71d9441458e985c64a9ac73c4cb09116396021803d0aa95136285879f289a1592c71c13702e9326617c8c98b1c319bcc6fc78128d558a60d4962907e554ee40f895912b625e44b6953ab1bb1e3cc6dc93b31b349945a458d78f022d22b8ac0992e291e462878790a6e74dcc4bd58d58ea60c92a9dd53b10515fa63c38700a8f34c0c42294792fd1634e08780eeb1a319aca0358cf84a6449aa55c2eb06d252aac66c041007e0f0abdec18d2f79632e26888050f265102c64c441317549563c39254a1d3459487481fb205d631e4b89406a9330da4a4c49498d921e2c1528948a6034c0449858c583561a144948654b1870a9438058c18d024e7ac5fc67d28b562ee3c792daab6756cc4b357cb8d0a62ecbe558bda4ca4e42c5dc1a731734994a6458b7849a092404f80f0b16b1a14a2d58b385ae0e02aa6c0812a9962c62af8600b15f40f487b81fb22fd504ea098160b0b35db4c2c58ad83d23e42c55c4d50c3d603e1b9980eb15313f425658a786e61e143d1589f80de00caaf4c1c92bd105560cb8154b137107c2128b78b087154cc218554b12b13c4b9845cb8b321b0a1d8c3b10b9610945fd58158d2a6052461c5a91185172e1d8840d0b955f0e0d581a517d1172e2e5989b0761529638994a499330accbe145cb8762172c64c9894b0a31ad42aa54a587b6207264cc7dd0eca623c4148967264e25b40d194a519314756c3391d4a94b623cc4f842f28ca0bd441387dd103e16ac32f9851084a5292249c6d909255fa633097e8aa1b05743ff950d04396296129925cab4b1efcad2589783a23eb22e5c5cb0762623cc4f87dd0eca20a44b393270cf2625ca6454a5a94a2de2c51c7970b0d53763ff94dcb1431c4c24586ee8b97172c1d8989f884a2fa2c4ec4ef0b25172e1d885cb313710945d1589989d25cc2c0ac5993029172e1d885cb19315f5617d8459080132662118425168d172e64c85cb0762624420f97d4a94b2e3c5da8bc5071a1de48a994a517ed5f563ee87651052259c9938827084a62545a68b79176a068cc0394c930a22cac5e2867f0f2e564cb528bdf0fa21f1404f863f263e188264cc3b10fba1d94c489898992b325438a8c9892e71164bea45cb87621f74c488765105225b44878973109a259c993896f123a4af41b987852ec61e8cc4d98970b95626e3ee8765313320a44b393270cbe625e0d198948b9713bc2d585cf29921964c28873f0a260cec19c80ff058e164cc4b890526fa5b9423b818b0306172ac4bc5ab0cb2614439f8593067624240238854b12b107c211842516f22d1c8f78ba2b1271f043e4881cb1230ec4c47c6610cde2fa2c46c207209d1e463c88740a5674acc1f0588b80a6015438848b7854e22dc44242b7810e0adac28c5ab30a16226330866f17c9621e21c88488fdf1fbca395867b0ce477a424c2a5109162160fc81f50ca61cfc19d5883920e164ac40d5230b01))) (q (ReplayFast.packedGroup 6 0x54cc7ab4db389ca138c7ab453d8d9e1b4c29e4d959e9e1be47764d6f9d521be47654c959032598c24687d10f7a3254bac9a0d0bd532562468075192a2064b3182790086205c3e887bd0762679c6b786ad0d3e17ac6d98ecb2c022f4a6b7c4f309f61d343aa85811ade36cc6c08f430aba3d826b7c48b0fa21b3c3de85eb093a1974bad8de11b2a163c6b759e7891a13cc27d8c95343e205c3688f4f1dda3cec21286f933ce2fca64ac8190d9e598c24688170e9a1d543e886d30f7a0ec46dc85eb0d6a19d434f84a71aee13cc2c08d9b1bd6163c64a8f4eaeb71dac3ed975b28d136c61d88db0b44313ac2788f32b43f1b4436a95e6b42b135479757c79e5e1b6476b52719c0638242e38df09bcf685cbe64afdb42a2c32526ca8915fa0a945264db7b3ce2fea6bacde9084a2fda246c48d2c0e0ed43e893a733921234b0383b5102e1f4479c8e5b10324e9c7ab85c71aea2f4a64ac6cf0da25fd238bcea52cae396a37fc2e32fc9123624687d10f7a1bfc40c87170bce17b401f8675192a1f4c3a2927132fd3256cf3842119291c5ece486ff87621bfc38b8d75884a36e238bc8170dfe1f443ab87d30e8a1ef4cbf88190806179c35c86751d966064be381e31c1d1bfe1d88bd313ba1f443e987450f7a2ff4cbf88190846179c5a3867524e112363678de1160a1b446f39675102e1f443de83b11b6e123438c87171032179c35c9a1d17f6096412d92b1123618d479986d91db512361d888171e7236dc69886d11bce1ff43678de1160a1f443de88191bd63d5c2f384e90cba1ad435c869f0cea51a47a79a1d1ec235d44b78189021212344a086352be6246c37f82a32e756876b1a8ecab42f06e4d0b5a1b8eae1d341af835d0eae1f4ccbf840308b2686609694feb42f06ec9795a15884a277acf0d9e11e05684e0ac9423342319d4b1b5a0f847a100ad06c7d10d9e1b4ccf593a6b4171b3c368850328594bb60c896f1285d3036655843b181929263ab87d30daa1b4c5248cab149a10c465792ed080908c63e287d1046208a431053bda77a07740e58e3eb3ab1b3c36a99d4b413380c2948f30b40f4c342535a059c1e39fcb1e8ea4b40737dc755830b1d4d627e36a86d300ee627ad00ce891d1611d474059ff9cba385c0fd8e80b3fb3a14744830b1be967ee75383a71d5d4ef69de8e42b3f30b5c98759f788123552cfac3b11b7167ce24585ecb32b143ccca59f18a82129a305c6d10da6182c26b59ef9d9a1b6477445dd8bba369acf6c18f04c531ee3ab87450846107c1908c7ab3d719d42535635ac6a3a9abfad7f51bc567a60738586b3cf1b3c3688bf70e2a2fc2414c8290db967963bf87831b2d65064a8884512a623ac3e887bd0fb651a436e865d3281678e0868088b3c339242e38efcb3bf0b6c98759dd8d9e1b44cedc08100fe1cbacb9c6d10da665cacecc2d70711325636786d11929369e27e97588c9b1f143a687550fa61f2c36887bd103a676432686bb0d4a4ffc2c083b11b663d846d38d810cf636b2cecc7c50f7a18fc40e567d8f8a1ef4323881c9def3bdcb3e59d78f8a1f4435686bf0c39675616e8296aca7594c7af569f9d965a7c75559d38e2a3d82ce8cedd0db23cd2ce7c7550fa21b3c3a286d30f7a13ec27e85530bd612aace6c55901e55a8e09996a2b397182c2c059c9876236cace3cf0d1df211d475854c38fd66334a6159c58d26187ac17c11b305d4d662809358b3871d9498259c1a68e4bdcbf459bf8cc219bccdec41f16dd62de31f86930d8662dc089824cb3771c54a9457858e865e12cdcc7770e4615aac5bc6930c7e1b0cbc1824d0ae662dacdbd23b209e157c91959b58b32160acd9c50b298166c62af9120b35f07ec8c6855f23255bde02096f6a6970bac9a557a98eee0a24bd459ad80a2015431359ab887a4c5abf0c7c92fc15056a0a80d6b3531de4ae3580db01a1ddc39186e90ad51446288865ab34f14a42b0955cae730154b9c58e58eba1d2cc7259a58a2a125cc73473d9f8e07a484c433d8a2a16642c24337867a1cf419b54078cca501acd1c0ed2866527246dc1f5207d0fce33e85ad11b6534c1f989790e7a20dac51c5153145668698b92f712c1667e27a84d6b33b1fdc3458836b3371fec42359998cc65322ccbc51d01ce162accac6830cad4e8e08883868edb5ba49d1876cb327643cca797a0b3231124a27598f8fd61ba415a82d9077966361708296b3170e6c17f840492930bac1b48948b313126c2f748478f12211aa29c5ad0cfa1fdca29579d8a1e5e72a85c1572c7e542acc3c7f90d0a527acc2c933249a4b72a62d1ef072a5314a0c925b3041660e04c8032a8db51b432b49018f1e110441b4569afd224042b459818492027c126597fb2122e8c2128d54b2fb1fac020803f078165ee3f583bd07720f0a41ec877107a016c0a15979923a603a93fc2f524fd65de330866f17a965d6025936ab2e713e426a430384da0c0acb8c76b169d65be2128bb4b2db1d742a6596b88a6637acb4d969188219f461f59698d0a1a2c6ce59678d761afc8ca5451a64e5142cb2c443087a2c52cb1c4cb0b0124d621e8934b2c31104a6754df8cc2494442594deb2bf1d742bc8364b2bb1a542c1595b8d024c92977c7630cd6123c97796e8b17f1fdcc5f59598f0220d25a7c5ab0cc22d3acabc71512d565560d1865ab0d7) (q (ReplayFast.packedGroup 6 0x234419582e5070d33d60828f3091a323440c3818b1d6a1afc79948d199ea234478d82c500961b3c36a8e4b2a3e5a2470183a1006a4aca725c04b1daa59d4133942491a33c6c468803f058a012c3aa87570d9e1b541e683c91cde3c74028812b295e4bcc72581f1047e08d40548eb51c563a44a8f81871bce5accb3a94969e371b3c36884dd274a3ce4b3b86bb34413c2e2708f2e9bcf03ec0808e2b1c0608fc1a5809701ee03b2468c3db077e23441e68e6f1c9e3b541d582670f7a060cb3582c500961f1467a8ddf10864dac42c830505522bf479c86f91e5e379c27b881c9bcf1b4436984d70c1617ccb988f329bbf1b3c36884dd1baa4e9479c4dd589ba68842728d378c163cba1dfc7d30f7a0efcb4448d19c9e060c1628ed504ce0eac153885911a20f8267ac2c501ee375476a82671a6e3bf42388ddf1d6a216467a82a71cde0f240c7964b1e3934de083810b1a6d377e45288d11baa3b5403082c508e23ad46ef8e2b01f2380c6f395e1004e392c1f083a10756574c7274e4b879a0f247378f1d031e08a40b64ddf914a375476a8ddf1bcf0c141d395209bbf377c2318f1c9bbf0d2c1c14dd59baa11bc77e4dd58d9e1b54a8f8e0308e2041469bceb50d823cc2698c0972bc134b60c081429a53675418281e3015d348e04686d10da65b94b838f310ab2158c6df8f2e9a334ffc7974cf5858a0f341534cef88ea3ad2651c43d1945303636886d506560cd415e8ee8950b03ec0838e22949333d4326c1f303ea384a214ce690256392205dc429150a193405d843119ae107c6aa464d885210bc3ab87d307f902ee5428429087202ec214842f1492303205dc0bb0fa665f4214842f0e9a1d5c36786d10daa33bc93c835d06ca67541be837f2a3e013ca32864d2bf649b499b87550e8a15445428429017610c469b84632c7133be05d87d30f7a0ef2668c43b08623092544cf1b07923bd2542c64d0d9e34a4699876b150a0d9c3688d2d0e262054698877f0f420ec4ca08d18950b2a1405d842919de3c6c2348f0a950b10a4217874d0eae2bec1ae8cab150a2a24214842f0eae1f4c51b843f080a685c60f48cf845a098a214c64d119e334469987130da234b43678d290fb6646c13c842906ce34c43bf92ea99a3233c5c788cf18ff34cc3348d22885302ec3ab87d30e8a1ef419083bd18fe10a46684dc78da21b546dbc2d7057136366c680531b6d2d865b08eae9b6f1d343ab845926b636326cbc6bf1039193605d864c9b1b1f4c6f34cef81761c4c6774d758bba207267cc10f06c533d673082071c3533beb3e99c88c9b59f43264c95807e1b54369809f025a00ca62ad7c318aa2caa630c45f047e04f257ed9dd2fd92bee36886d505b60ae2467c8cf31365f7a526ce671cfe1be473848cf95fa1f4c52688cf0eae627c57d990901761f4ccbe875718c232bc1fe9a1708c1318605d87d332fa1ef41df812d25e6027c36883bd24f21d343ab835f06ca67541bf8d5517fa116463394af06c6094c64a8b61ac3a3aa257dc0bb0fa665f43de83bf025a4bcc04f86d1077a49e413c874d0eae1b3c2128b6117e20d7c3b5836717f636dc3bf98172f7129363688d74919f1b4436a832b057a293422e8ee7054a37a436886d506560af4526845d1dce10344674a4d8eae1f4c20186d10daa0cac15e80bb149a3b947738461044611c47544a4d99de0cac05d86d1149a0a9457d9a1708c231845fb8f0d04a60f347588e6b031e5fba677c32b01761b446778a4d054a2bec67a9a1708c2671c77c94a10662389a67ac7570fa6100a677c6d10daa0cac15e8ee3017611bc7724c959d5e077cb4795ff1c9531eeaff806f2ea1233e5ce82a5195d12363fe878b088a233a05dda1f102e32549d6848d00861f143e886cf0da602ec6d39759095657ac03a84dd09f6672477a8ee11eae3d0c7a7804b007231ec677861d1ec217d42ae8d8c99df1ab4765818902124ac41d8935e98f73d3c290874d0eaa1b3c3a286d30b020cf4356869f1d96610c0c49601021247ea05dc48d343e205c3e2874d0eaa1f443e987cb0d9e1b4436987bd0b7a02ec40c8d71094e148433a85eb18f615642cc8cef27fe16043568d9719ea33e26cbcde12a6235bcbad964f021233f62c993630c6933d620f8de899df1a44af7932898f735c43e287d10da21b4c26a8c7b0c461874670c693295d31ee368819707ce0b8c64a8ce118f637a2670c8170da235c436984d519c2065c1f382e3192a687ca988cef083e3732677ccef1e8617e4af78e7e99df1b3c677841f1bc533be38a8c7b1bd5338636786d119ea33e467e8ce119de1c54afa4d71810a021c1f340bb8b7a687c40b8c95275a12343e2874d0eaa1f4436786d307420f8c1f288190176129c26e84fb09e6679c35c869f0bc6160430e8d712a625d6c6b781890c6a0424b55891b0016000c9584d718d9e1b446ef8de91ae237546cb8dc70fb664d2b55d5310c6a245c43a81472d56396acf3c48d0d9e1b4c253808100ea32540219a1f0fa21d5c3e987450f7a17ac0a692f333ce0c9c1c4997f34360ff420181bb08c1679e3ab87d32bfe627e201997e8177123402187550fa21d143de849d0cea17ac0a699e70b46627c05d8552b3cf2bf4044575b9b2a3cea6b7cd6f1d6d54ce17187550fa21d143de85530bd6045c9534de19bc213c42778f449bc3) (ReplayFast.packedGroup 6 0xcac160864103e208a435999271cde3cccbc9886a9a5b066c0e8985f1d2134a668c8eb5023612c41719a1f0e9a1d5cb404d19896238ac67a8e03011a006c4539a1f1dd2033402584b326ea00dc0c08d2903ba3b541608855113e09741008f1d03e250940fa8e6f28623a4267ac6d50d9e547c76a82e3343e3ba400d88a710ea04fc3e987bd07860eb4b4b83052bc20264748812703a6050c0bc89371cdd329e0938d2c8963006c4539a1f1dd2033443a804f194e3b542588eb5030233d401e809725e6048c1d681df028533d6d0f8ee90036229c0668ca709623ad40c0887526ea1d543a28e030aa2077467a83052ade02bcd0480111e6a604c0a24cf582220b8c1c44ca7809e0b8c00d93750d9e1b540209607052e547c1d083051c0607a42cd968b02f23a44b518e6e89630444171801b114e687c77480cd09663b5413382c109620e04a8c8f1d0c8200dc110822701ca3a44737812702f20f4cac6464183365fba258cee91daa0b04133819b05c60c149ae827c819b3cc436786d5021603fc0828efd1c56380ca8f8d311daa0c14b4b401bb43e220409f80371dd2012c3208e6f02f2525c653885100363cc40828d191c05006e00d8ee90c8239bc0bc9497006e012c4408ca710a203dc0928cf5065603dc44088ef0a0213d42818f331e5e3ce4b6585f90df207c406684c1339a38aa00dcee90c8239bc0bc9497006e012c4408ca710a203dc09f84b11c06346400d8f309a331f4c36786d50216042477e8eb505c6547c0cd9286803722043208ca71cde3ba445988ef19ea140427a85031e663cbc79c85f92afe1be400d84be99eb3ba43208e6f02f2525c01b804b1102329c42881250f8a1f4c3e586d10f7a33d4799962d27fe3cbc8c196cb07a607c478e94251dfa041c9ad4cf59dd219047378179292e00dc0258881194e214467a94a10d463cda67ac12502f2255c0b183d31e3a509477e81070d7a3ad2653ce6f0da21b4c26e84b3181a206c79c84e51e5e135426b856f0ae617cc79b8e2b042a255a606c4dd0f8a1f4c3e586d10f7a329c79944b19dd219047378179292e012c01b87c50fa61f2c36887bd181a12c4042819f03363ccc75a810110a212cc653c4e32c5a3462606c86901ee21442598113023a38ac75a81fb324d12ce6ef8f3089633ba43208e6f02f2525c092804b110200dc3a68757181a3bf46538e2b09623c741ae83d32d3207c410494331d2112c66538e2b0206214426e88810f8a1f4c3e586d10f7a33d40b085f329424ffc79b8f2f0486138425984b11e6215d461b4cf583e23c2c79b81ff26b5329e0818869324e08547858f36981b19047378869181a38ac07c92b3324d30363208e6f024a05e44408ca71e3a509460681610486528479b4ca79dd219047378179292e012c4598881006e0f4c153969904ce082410b8ed51d223cdc0208f1b2f1233d44284c0d85c60d2c1f3951908b65b648f7464190d206446068f1d194e375477e8e4b1bce380c3208e2b047e0d2c076802702d9379e6ea8efd05c6064409f87d30d9e1b54a8f92868c8321a46068f1d194e375477e8de709ba0644774804b006e03e4c9381f102e6190479981852c39379e72582e303220144976808903e208a411f803d1d6a38ac7018de7324d392e36886d30102044408f81171c563cc470195510ab2157cd0a4dd5981a3c740c88ee9009600dc3a687570da21b4c1b382c31c960d7c11f817302da009c8fd8dd50102038c087811309aa3ad47988f2f030258ea6eac191181a3c743ab874d06ce392c1af823f02e605b401391fb1dd20b0c02580372bd23ad40c08dd510a157a60c88c0d1e3a1d5c3a683671c960d7c11f816d004e03bc0b991fb1dd20b0c02580370f8a1a44af48f33271a06142b9885109da3cc2af4c6910e9a1d5435e99caa3f71f1407b810b020e03bc7988eb50aea15cc35e938c9c97303478e8e4b01ee040c08380fd1c063ad47158097045203b26eac6cf0da213746ea942d1e71392e7748037102e3ce46ea926d030a20647994ca7981a3c740c88ee9009600dc1958ca71dfa0b0c1988e2b047e05b401380ed01ee043c0898eb51e6206044288ddf89da59dc40d8f32994f303478e82e3126e0e84195846103e2392c11a8eb51d22379caf44c0d9dd2329c606832f1c563bf408882e306560e1a653c42f0e9a1d5c6ef8efd06ba592c79891fb017610f465351fb8f3a47eab25cee91bbe3bf4161804b006e205c79c8dd52c9621440839638ac970604b1cc6c11d69377e6ef80baac3b525c4284ddf85c610bc0c88ee9009622cc01b86d1102e377c79c83e710320b1c799818510a203dcb0e8f310dfe0e1cb1c94651e5e1be41568449173958e63ab86d10da613d4b7884d52f4205b2b0ec109020a03fc75a8e031c56089c93e55f5820a2142ae9c10904b9525e16391fa9e173c2ca4b8e2b03f63ad2785d4971d6a041c0f988511d225e2479896b91e1552862f986d10da617dc2ff8f33328e3cbaa4bc6a70d563ccc79884ed31e550960f892b31c5604441a596d91d2207cc9add28d1d694ace0fd82151d6a1ab479b526d80960b1c4284f1b85be3c6c8fdc8171e713c6ed10967309ca047cb9c8f2e91a3393c6e38ee90fa61b443de83db11a20efc1528ed507820eac5b94e4b8452089c78e8c0d1c55365e72583db0f8a1ef46cb4e4b8236))))) (q (q (q (ReplayFast.packedGroup 6 0x182475a854d1cde079c0fd95fd1555303606686a5019a1aec00d8f35181a3ad40e788d11c563cdc32887550e9a3cc42c385611775303635f80cc9557380c4688e2b019a006c79a86a30c0e3cc4d048f2f0abe5572468c0cd11a21a9479b48d19556006c3a2875511a2153402780171c9e32547488f3503b23c6a555c01b1e6a013c00b8e4f192a3a4432887450eaa23442a696ff34122eaa468c6bb01990dee2fc937a819b006c79a80171c9e03341bd812d1d2223440e7963891a33ccc00d87bd0fa2179c00b8e4f2d0639bc0668aab06f604b47488123181a3cd43e288d11d6a1aac79b86212e8d2aae2f985f919dd234676a85db82fe5caa1bdc01b0f7a1f442f380171c9e5a0c0668c0d1cde3ccc79a958302a63ad40428ed52c5a266c79785f906f63a4409481cf17aa5724330991486f73ccc00d87bd0fa2179c00b8e4f2d0639bc0668153010a58b44cd8f2f0bf2065c7878d312b063ad4606817f00923cd469481e71c5626e407d9730819b006c3de87d10bce1d143aa854d279a3cd200dc37b002e393c4688e912de63ccc00d84ed0199006e00d80cd8d6a3cc200dc0171c9e234474896f31e6634a4715812d0bb6163434f8f37019a006c5558e6f00a25a0caff85bd1c0618b49c08d229557005c7278d291c563cdc2b0801b0e9a16343aa85871e6604b406680fb0f8a1f4436886d302b6188426d8aab1e5e5de402386d10daa245448d937d10fe4ac40b28161057e004415c80d505423ba2468c69f0bb6005c72786b11e662344b4186750d6a014400b8e4f007e04ac979808b2d0616f479b81f91e62033469b81090c5a245448c937d113e5b9412e8e2b03963c6a468cf370d623ccc0fc85db1cde52844688889121a1ad4798935b89da18ca2edc0170bb6393a976c7c50fa2014402a8622a567013ca59528789b6141a78ed5fd1c053bf6a63935e9dab005c72781f303f63a446948e2a9bbf04ac9794dd5b0c203026dbc3eb07a62dea6cbc3a12bdd34a60278c9499df3cbc4cdc6d10da6667a468c129294205822edc17b031239bc2ed8f3282c74dd4b4540cd9e6e005c727803f0e9a1d5436886d30be652842fa8e6f1e5e0144bde84db33d24bca00dc0171c9e00fc0ff82031cde38ac02896a2802f006c78781631dfa33bc4688e03022a033400b87550e8a1ae43608f350a9a34a2468c0cd002e07ac79a81dd06f71ae475a416380363c3c36886d502c6365c6db8ee882c7033400b81df1d69033600d8f0f027e0b3c1658efd077e3b5200bcdd51e62006c7878183002e39bc0928ddf028621e40b188ab0199058e09280491e62006c7878183006e1b44369887310f221fc95884dd2cee138479784d70be6058c1e68afb1dd1005e6ea8f3100363c3c0c1813f006e014469b899b11a621e49438f1d1c56011c42888a706f63b541d596c902863a44091801704fa3ce4701830b1dfa23441f04f398daa1b4c01e998286f737547989287006e34dc00d8f0f03063c74715804710a24dd44cd887900a204fc3a687570d9e1b543698041077e3bf41bd83a10286048c008812700663a4404c8e03015e0c14cc692a31e723ba41af879d06622d721bdc01b027e0efc77e80471e1e060c01b86cf0daa0f14b13829b1dd23ce4182837a9e3b266c43c805100363c3c0c18f1d1daa0104b518e91024e0ea40a14f1d933621e478e8efd1baa3cc49438d3700a2006c7878183006e0eacb6481431d22002c00b96a310a200f44538e03061609f278ec05100363c3c0c1813f077e3b541d596c902863a440918f1d2d454a1e00d8f0f01ee042c07f810502123bf47158e031d6a365c04b82271dd20d24076499b9baa3cc4455899b019b042c07f80cd1dfa38ac77491fb85ae460e1a4930e933700dc6ea8f311a6e006c787818313364ac278dd6ff1c05266e0258ee900363c3c3678f1b078a3b541d5899a9e3704fc3e986d10f7a49e41e04d3789ba13b42708d371e65392e0478103015d377e00d83a91e1d3756b1c801b08e23c3a698c6cf0da20afc1698f390a061cba258c3050705006e00d8efd096234c2696c559097512c636084b0803712c400d96391baa12c40ee81e11c06150c79a401b9baa006c43a813f0fa61b3c36a87bd1a5a380c01e80992a3e3b541e183ad1bbe3ad40c081430246049497980511cdd34b6258801b26ea392c6968e2b011a379c0574d2d9a5a375400d8875009e027c78d8eb50302050c091812525e639bc78ec079046605b278dc19b04425fba725cd2d0962047c6ea801b10ea1f143e88061020203e40a18eb51c56048c092819b04425e2404f8e6f01de05bc35e85730c3934b6258811f1baa34b408080f91d6a4ebc7154d2d80364dd472580af002220646964f0b86965b62696c3a12c0e3b542589a0b1e720b346968f3334420614b4985c50d6a3cd2725c4b11bcf0c1437f4ddf8336509a6eace911bbe3752696c04b1a59377e258801b10ea1af435b8f332a5e3cd26eace91024e006c43a8eb52cb606040a183a12c0e0eb476a4d2db43e3ba2258c4b11dfa34b4698c4731d6934b609f87550fa21d143de86b91e6a17bc2a693cc9a5307540f58e910c86380a68cc11519eb066cc2f44b3821e4a32258c01b114e687c77480cd09664dd401b84b11c5633d4701808d1a323ad408d8d291a5a5d040579a09060a3cd4cea982f1daa) (q (ReplayFast.packedGroup 6 0x1c545e049af802e19743aa84af0e9a032c2c6858509c203fc023927d17763cd49ae8e4f136226bc3e887bd1c5617747458e989e6b3cd45d24e8b822a010c290849d0b265b4448482bf11522154bc9818b1cba3a2caf79663128a4a541d08e851d123a1c1849520a6bb2eec5db8661178549f63aa84af0e9a032c2c287c50fa2380c93e862317721ab475a527d9e1e005a79bc7550e9a032c2c6858501fe011c36786d11d023cdc7018e61177a2efc4d895ff1e72390c091817924fa13f46d385bd2d260afc38c872f1d9549f6721865d0fa21ef42f58ebf0b8a2eda79bc0ff1bee0234294988301613c7616d835e920b1d54257874d019616342c28f1d12093cd63328bc29e3b2f0c3328bba920b1d540d184af0e9a032c2c6858509c203fc3ab87d30b2624149be973708062e4c0d58bba8f6704541b140db802e036c3d98e8111a23c740ed8ec29e6303fc065874d0eaa1b4495795230ab2161c2c98617120a2924ab14f1d8d9e1b4cb368f1b83a6390a468ce8103ae37da3d9c0db0f66005c35c80cb00861d5436787450da21b4c78d92af1e3a01d426e84fb09fa673c9fc8553024604ac25585bd0d5a3ad47988e931d2a3a842af88d09e633ccc0ec8f511e6239da799cdf31c123cc610395c89e5f17e4a734f1d8e8a1d5436786d3094e1b042a94e4f80861f4436786d3010a020c038807d033a5d6472784a69e371d543a680cb1e361614355858a9e371d5436787450da613cc25385990aa51ece06580170e9a1d5436882250f663b5695795230d22161a3d9c0db0d5a1eca727c7f10fa21ef424e85eb032a5bc40a847b38eaa005c112874d0196161472787c50fa21b3c3698ed51e3a1774b36861d11a21ecc2908f1b1e62005c36786d3095616f4107973710d6246479780af1ea13cbe2fa80689e3702bc79f47b38fa21f1430e87550e9a032c2c28f2f1e763cf478d87b32ef93cbe7978f319e8a3d242fa86511b053cbe1078f3091a31f443e2861d0eaa1d3406585851d323a4c4688e9c9e3b005c76a82251c9e1b3c36986b91e3a13f425385211e5e38fc0f68e9c9e5f083c7978f3f1e923cc607f973710e223dcb774f2f841e07547298e5101fe1384bb997369e3b1ef43e287d10d9e1b4c30e85eb0956148478e8e551ea2075474c4f1d8eaa1d3406585851e3a3a4c74a8e3f1d3a17146bc4f1d8eaa1d3406585851e3a07543288e510bea360a78ec20f1e7e3d24bbe87b32e6d3b5676a8ea09e3703fca9b96e103e25ef4b244ed58d9e1b4c0e981db1cb259b47ad4e4f844a18263688559255e1ab406642258d9e1b4c27d99f081b7032c00b874d0eaa1b4411286091c9e3b5404c972f0b0e4abc06687c51daa380c3e886d1002e1d343aa80cb01325cbc2c392af0c4e39bc02180db0da2005c9578eb51e1f191c6d34ee99eb63cfc2ff8e7681b71d343aa80cb0b0e2ab46c18d8b0cd2395c7ad8f491cee08544ab8c33110a088cd0b886d1e4a34e406d844d01753b5600b87550fa21b3c3a286d30f7a1ae4ce79759094e17ac35e8552819b03347a6855f1e8120a63ed876b10513ad6b018eb50bea17dc7384eb59e7a17fc73a4e91831e538a727c609044a011c06580170f8a1d343aa87d10d9e1b447638e43006e34c42c38ebb255e03fc2b08eb72536393c32e85d91d7e18740c285f51b0a361c6c5876b0fb651a44b789390dba1c5438c93609cdf1b3c36980990a8e523cb8b4e4f9c8634c4c2287d10f7a5d64715c6470bd5380e02881331e7134c636786d309f614f42538ec30a8234c2304c225002e1f443de860909f614f4bac8d578d4617aa69bce431d8634c60f58df68c131ab43044d238d9e1b449d24609844a005c72186090bb207b47614609844a390c06580170e9a1d543e886cf0da61ef4304858509e657ac253930d03d237da304cebb1d7e089469180170f8a1f4436887bd255e3adc2af86091e7204cc3118e610bf2361c6068d6f19df687c40e4c0d8fa21b3c36987bd09fe681cb8e4609844a390c6fb81eb0d3e3b0a112c0170bba04b464a85e30c1233bc60682251d86348caff81ef1bed348e75d8ebf01961d343aa805100aa4bb4730858527323ada112c12d192a178c3aa86cf0e8a1b4c0ca82251a46129c93e85529a470654112808104c53036677812d192a178c7ad8ec718f657f46064c7b832a4a4c09687550e8a154cbf58c7b038a06fc111946499df04b464a85e30d9e1b4c27d84a70a821aa47ad8c0d83de3832304c017025a32542f186091d861b0433c8755025a32542f180cb0e9a1b442c392af019a303264ad759010a054a606c5dd0fa219e43e286d1255e187409680430d9e1d1436a86d31ea23cfc2fa8d87155a4bccbf584a7010e13fc7af86f905723bc2304c679002e1f143a687550fa21824aff809900aa66b4b978581019a2ab45578aab8cfa02ea304c6790cba005c2ee86cf0e8a1b44369860909f6129cc1f92af2ec21b0475f8eb70ac623462fa8d830cd2362a304c6790eaa197400b80cb0e9a1d1436885870aa64abc05780cd8ac2158c79d40af815e355c3388d90815f199c3348d58802f033400b86bf1d69006eaad80ae802f033435d8c0d1d22006c79a81e711a238ac3048f370406005c727812d0eaa1d14798854d334e3c72304c0171c9e3034748812d11a238ac066801b1e6a1d543a286a70d46) (ReplayFast.packedGroup 6 0xeb40f683d316c53a463a687550da209040b5988089fb5bfc765819f1d4e0b3401c8ebb09de13f4958891b10a221d402786d30daa010c04b80330246390c2a38e911b4e16f40a388192c093a467618e4309de3afc2e2863489fb1f4436786d30f7a01340248eb71cc213ccaf5860b340d067e765804f0eaa1d14748819f1d5e0b4c76a8f1d1c860efc74580370306154c0868f311d7e369c27e8ebb1d56042cb4f8ecb09de010c368863b0c96548c0448eb705aa01346b787209e631f143de862910393c760cf8d758f8a1ef46ba4ed5833e1f143de85d91039067e7658e911d761b3c36a82df2c0e598c14b83a11c86067c75f81851daa3c742a396fe9e3b00dc18284ef0eae1d146fb8325020a07a42cd926d23063aa276acebf1c863b2c3e887bd1d8617ac2e281ed2c31067e02780430eaa1b3c3a286d309fa17640cf84a733c6154a748c04f00861f4436786d309f614f40899759094e3a4416f96070112067c3f84e91844a37dc748830533aa0c347554e919d5e0b4c36880db1d6e139402686cf0da613ec2538521044a37dc05a85dd1c860efc69881831d5638ae08192e0816b1b3c36984fb094e1484bac85bd044a37dc29e8ec30fa21ef475f85eb1a523a040ec808f016a218448c97769aaf177472186cf0da6129c29097590b7a37dc0218d5710f2218c45580b7016a040c0098eab2b32648c7574d579c86013c3ab87450da245dcbb88e611d5e182c0c9960b252a35bc5a04c3785ce4a9a40dc22509f6348c5df8df71d56040c36786d3094e1484bac85bd0bba206c7218eaf1a62060c05b886110ee05241d096272c092efe36786d5060a6634d014b518d9e1b4c27f99eb2e3918c625386098eaa1d1408e94d081b715cc95740d9802e036c06c8631002e1b0430448e59e9e157c7a1486f9c0a158c70646318da2156495780430d9e1b4c75b855f0ac63aec76384fb0a7a0894bac84a71bee16f4290974110c2246443785dd1d7e138c4728e610bf205fc31848e58196014409593f9046e52ba437c7d10f7a355a06cc0db002e03644378eb711ca1b3c36984f3094e1484af586d12a464abc02a80cb0e9a1d543e887bd1d76161c30386171d7e39842768b51261a57fc7988e8096a314842de87550e8a37dc2a997410bc62184c508e4291cb1b3c3698eb709e6129c29095eb0da24abc3e887bd0a7a08942b78df71d8e557410a81f11cc2182ca5785ea90df1b0406580170e9a1d543688ed50eaa1d340658585002e21bc472801709fe241636786d10e5d2396065874d0eae0b9416d8eff1dd60d7c1988b5090df032c3a6875510ba16147a186cf0da221ba42ec74d0eaa1b4476a40d981b6032c00b874d0eaa1b3c36884af120a217447280d90b0a3d3c437cbbf1c562ef206ec7c50f7a207206cc7d10f7a13ec29e9759186e065406c86cf0da613ec25385212aba07c408e826281b313ecbac82250a7a12bc02387c50fa2383c27280dd1bfa03f416880d910de3a4478e8df10bba1aac30e4f1d8fa21ef409f8c378d7a17aa437c4fb2eb216f41128df310de37c4555c179322d21be1128df30d9e1b4c27d84a70bba3824b1685f90b322ee206cc0fd09f65d642de8225008637d406c8df3040e5b84435887711062aaa06ccdf501220b4407e84e5023a011c065805126e2063c9fc8123025637c4b4981831bfe4a5416f8dfb1bf20cc413380d92afe22c443740dd844a383c27d97590b7a032c0218f1d1bea024479b80dd00c2035c435887711062aac6f9805127f225140958dff030637c206ec2251bea3cdc272853d09f65d642de86cf0da6129c3a286d101ba0caccfc8dfb0df20cd47008f33045260fc61b4f339bea12bc6f981290d561af475a8f329e3b12bc78e40dd89f65d642de82250196010c6fa8f3701220374435887711062aac6f9805127f2048c09581451be13cde1078f358d56383278ec6cf0da613ec25382250a7a1d14c1f86ab0d7a3cd2472c4af09fe239407c80fd1e3a08946918dfc9e3b1b3c36984ff094e032c3a687550b0a381c2a38e4f13625b4417282db1e3a3c041988eec955745dc0948df12d963cda472c4af01962394555935f011a49f29afc0cb095e2aac47286cf0da613fc253852101b221a49ba80b124fb1b0478e4f378bba382278ec6cf0da613fc253874d0eaa1d5c2c28e070a8e26c47278b511e3a5b42555c4ff1a45239627f832b33be1b0477683311a463c0242ec6cf0da21b4c75d84fb0a7a0894bac84a71bee148401a808d01f202c4aae886110ba07c49be80d906562394cef8ea906624e9475548e590ee23942de80471d9613945558ebf0bba390c8bb8e611e6e3abc0c182d310a93cded0f8ecb09ca12bc6b784c10be60f3a555c4e5008e1f443de86292ef617ac75796631d4e0b34bc994af1cc1241625780db01961d343aa858d0b0a241455586cf177a3cdc389882917853cde3688bbf0d9e2ef47158eca955724143aa84af0e9a032c2c6858501b6005c35c86ad1e6e369c555863717712aae5dd8aab1eb53cde7ad84af0f8a1f447a8861d0bea2ee279ac7c50fa218747488eb5177126be7a885f91ced241625784e101b6005c48289af1e6d3a2e3e886cf0da61ef425584a709fa17aa4d7c65d0eaa12bc3a680cb0b1a161400b86cf0e8a1b443698bbd177e26bc2a984a7174a13fc2948e0f1c57))) (q (ReplayFast.packedGroup 6 0x13f615f930f27590e060fa937e867b0424b5041838abe228a0a3c74d0eaa597c07682430b0103667528f4f1cfe616c05acf572d523d0a059c017016602d406c81470d7e393c08782630f8a1d343aa87d10eae1f4c36881f1045a089c110822f07fa1884a918eb50d8237842c08183067a3d2479f8f251eb615741f58d38867b060c75a87c50fa21884118833d1eaa076cba3433d833e592473941839d6a1f143e886211d323a747498e5d1d423a54118817f2b920064af941478d7202ca06cc01701b202cc05a86b9028e38cc7458e110e9a1f4436787bd0d821afc3568e2f1c6217ac71b96a50b8a57ac71699d71af1051e36885dd1c62060ca918e2d028e17d43568e368307675c360885c828f1b44a918e2d1c76177471884f1028e389c35c83810b7a38cc3a686cf0da613f425385d91c2e1b0419e81831c5d17663608c7a89fb1b44a918e2d0b7a1774718874d0eaa01d427d849d1c5e16140c18e172bfe37bc2948ba91ace19a46b1418389fa384cbde822b030638da27ec129041257221c0ce330bba38c40ca87c50fa21b3caf581532d065e8c71681231c26188c70b85f904125724118d9773229051e35c81950bba1b3c3698e33028e0e0413185bd0d821ab41188229044612acaf58e2f336a38dc70b8e2d1d6a060e328855d1b05051e36786d3010218c205ac0b301b2005c36786d309fe5c7425385bd016a20540a385e30c12060c1c0c1951c62098c36086ad03e208a41118e2f10ba384c70b84ed1d6a067e09495c8830713fc6918e23102e38942348e26828f005c0598815030502d605986bf002e02cc05a814703071b3c369971d0fa21ef435c85ea828f043c02784ff1a461b3c36984a72e3a1d543ab8745032a178c99b85532da60b8419040b58d8202ce06c80170fa21b3c36987bd1c3602cc27f971d016a348c40b81470a7a206c2f54147802e036470d80b50d9e02cc27f86d10e5e3abc75582cf1d76042c7218183006e1b4c367971d0b7a13fc253804f00861d543a286d505b60b847548ea72c0a012c0cf8ebf0bb2154c04b80330246051c43c887b25625b1494d83cd0c1639820cfc04b1d56042c72180370c5213b46068bbf26d502d636786d3016613fc253971d009e010c3aa87450daa17742f18ebf016a3aec2a984ed021a025c01981230256052c0a68e61266e589c0bf82bf05ce0b6c1728ea71d5e3aa47558039079a099c085958c816b1b4c36780b32e3a178c7618d291d02177475f84ff094e1484368822501b6205c6918df70e5e3adc7578eab177e076415f804d09c6062c71540b3809e02cc27d8113016a067cc748d74833f067c05980b51d9613ecbac853d0fa21f4c3de8e430bd634c4c9196050782585a05ac4fb2eb2044c112853d033e3a9c3e887bd340602d472185eb1a62355a05ac2251bee3aac08187570e8a067c1919a031d961b4406d8eb709ca013436786d309f6129c290853d1d86044c75382cd008617746948ebf016a3a0475781d9011e065c97080b1252a05fc4308ea91ade398445a82670552323419586512f2a3b1a059cecb033e3a9c1668039009e010c36886d51d7613bc27e85dd1d7e0e04755969f1e62042c05988a92f26398409592f3012e680caf38ea91b2e5482059c10b1a523a04430890901662aac76140b38d9e1b4c2f1966d095637dc290808f01652aae2cb85210a525bfc6fb438189fa17743e287bd103a13f402786d30daa010c75d8381020a37dc04b8033025639842ee8ebf0d9e59b40cf8ea723f63aa413381111a523b2c27787570fa61b4417192a709e63adc6b785f92af21b0c12180bb1d621014429c43717390e060cf8ea723f63aa4133811109fa177475f8d291d963aec27782cd0072013c02186d50da60e046fb80970066048c0958e6102fe56341e983cd1d623abc1a5956a87033aa402585dd1d7e3b2c75d84ef1d4e0b3401c86cf0da63a449588853123622c41c08eaf155612ac2de9776955702ac7548ecb059a1d5436787450aa6178caf596831ade558473043819d9613bc75382cd1d52012c01c8e9110a622c405582670eae0b8c95384f31d6e35bcabf8aab065657141c04e918bba3afc0c5817f1d5e398417192a709e635bc555849d2d052aae74086cf0da21b4c25585e31d8614a40ec8bae89fb3b2c75d84ef1c8613f46fb810515563a440c181851d5e648c75f4e91833e3a9c8fd8ea904ce012c76582cd0072010c36786d310a24dd443a8e911d025c7c76a892c9d2347ec7548111009e1b54369809f2d4600cc73081232b1a0f4c7858eb095573aec27e8df7020a390c76584ef033e3a9c166804f00861d5c3a2969f34060c8c5138e912d4639840f481790d9e1b4c55592e11dab16f429084aa9d2337dc9de8b4289fb390c27e8183030a3abc40c8ebe89fb013c36986d50086025c0198123021a390c75d8ecb033e3a9c16687d10d9e1ef427e810b1d5647ec75482671d220cac1a584152d463a0476a8f1d028621cc43c8859115655fc13e8eb7060a13ccaf5860b261a53f278ece43075a3a9a76ac1d52e2e3b0a20aceb11d4e47ec75482670246025c0868e430eae1f4c3de8e6107a655dc1e183fd10e622941d69697028610546654e91a3f63aa402786d30daa010c04b8033021a390c75387d10fa61ef4b2f80ed2dfe151c7618e911cc204f4b6c83c31d62) (q (ReplayFast.packedGroup 6 0x2eb438a8bb0848302cc0a580170d9e1b4c3a280d90eaa154c25384f309fe137425585bd1d160624120862d122e246c9ba888d09fa18240f381e31c15182647981090c62182401a85291e7e013495882d3059a3c5cb318edc8c1338140268609177d18c636786d1175e2eb438a859689fb02cc08480170d9e1b4c3a287550aa6129c27f8075095616f402196011ebe383c31880b7084619ca120c0b30296005c36786d30e8a03643aa8553094e13cc27f84dd010e021425585bd1d161f143de8241103a1b4436a966305724eb21bdcdf92cc637fa120c5f306f6090401a84fd0c13598c2388dfe86f7281cb1842418312042442b42258ab21a620a5c0170d9e1b4c3a280d90eaa154c25384f309fe13740428075095616f474580b300863d247a28e071e9e3cec0c4803503ca0404026814b044a539c2f985f90bea060c7398f4d2d9a4fe2112c2d3059a3c4cb318ed8830717cc2fc85f51ce63d3412097bc829704b4095837b1d29036605980170086089406c80f70212041c19e8f491e02013c04b92f303ce052c112804f23f65bfc7a486cf0da2060caf5975b1309060e11287c50f7a1274a99881c82971b3c369971d181a0b940a5933681b302cc00b82250fa21b3c36887bd191a378406c8e8b0bd61484bac95eb00ea18240c18f571ebe3d3c7a18e5b0b8a2f3447280b50972380c2c98ea5121221dc88048e58b8a57b4b6181231e723a920c1c6090d9e1f443de80d90bd61b440c1898511ca58624c2cbf5130a2f324c1c983179526163308be291cb239438a8983a6d22fba472d88917f1226e1188bc68307182436780170fa21ef406c85eb2bd602ccb4a8225191a37843e28f511cae3cfc01b804d03063a747018623135e23920c1c6cf002e1f443de80d90bd657ac79f8f51044a3d243048e8b0a4202ccb4a8d79191a378444d89830be617d47ad81831c6609040b9418383ea060a4c1c0b3002e08946468de101b25a5474585210c123d2436787d10f7a17acaf58f3f130618cc7a84983922a24649be957b18f638ca472c6cf0da22f644728bd6913739dc4d7937a8c13005c3e887bd01b217acbac80750d9e57ac64682250166010cb008609113625de74e81c91cad226e0e781e11c7d182642e96950fa21ef42f58de10f8a1b3c3688e030c4658c43048381113619bc6e18dc5159a239638c97309137077c72b460990ba59640f0860890bb3d440f08e5487031b3c3688da11b3e1c546d140d99af2323400b822501661d343aa80d91a520aac70195ff0b7a015497696650b0a14841c0885d1c7602d44728aac90bb015470188a31bc2217447b890d0c6a3d147188f3d0abe164a42ec7550e9a01542c28053008a380c4518de10da2226cb2e806d1306261c4c2885d2eb5226e70188a30d9e1b54a8f81e71a610e06976805500a61b3c36889c9138a26eca98975b016a1c544bb40d99af2005c1128c8d1bc202cc6d996630702593c0ac95ef0b7a35d406c864d91363a9206cc017044a378405980d90c9a246431a8e751db6012401c82cd10a9193644f825d03e6193473996ff0a4255ea6bac0b32c9e37846ba489b8da23a647428e5d00720b3402494e70be617e4a918e92870302cc1c081cd1b2d0e063e987571b66100c1d09663002e08946468de101661b4436a83811d323a140c4803907c60ae4743804b26d6108c2eec40917410e066d996631af2005c1128c8d1bc202cc12880430eae1b3c36886d501b20f8c36182b9275a17746ef88a31c4e4bcc0a697592bd60204b188e3907020e1c195834b113609740f981f71cd5226e44d889f10b2215401c80051dae55fc7664e27809e01141c04ddf80a2377a2eed3ad002e08940598027012e59841c088a302da1a4c0b843819bc202cc1c08e311c3e00e42ee40d9802e08946f080b300861b543698f5701b20624028812b070200cc04b8e3a9b67323406e4d9783ce3a7206cc0b3002e1b4473f80d926f617cca914d79802e323402187d10d9e1b4c3de8085010601c403e9759094e1fc42f5814b284603726bac251002e010cb098d31039e3a647428efd1cb934c67a88edd1dfa39da646c6cf0da6005c27f84a7016609443688d311919358e276859326c618b2646c0b3002e13fc646890505ce0b946abcf1108ea3bfa646c6cf002e13fc60680b30da23234397825100e60b9c17295ff3401323664680b3002e13fc1288d57039e241417382e52c19355e05986cf002e13fc11286d11aae1cbc17382e52c563c4a6abc0b30d9e1b4c00b84ff094e1484b8e85bd09c601340c486cf0da21cbc15f82e10c6a245448d891926fa4ac4abd8c7b0072387a646c6cf002e13fc05986d1285a4e946464d31a55e172ca914c8d9e0611d478a4c7b83ea5cda1bdc37b1ce52efe27e8e0f1c1237e40c482cd29cd2aae6f78e091be6381469485f91bea07cc0cf48b5820e04046fe48a191462282454cdb31e7a13c47a148a3831205ec73a48a1a5622144450937504ba02c46f981f31be921ee27e96311c7638c470f8def1c2638b42788189059a0404797485d8f3a388c2af8efe903701340258eea8c633d3c2948e0e8c1326bc79f45dda5625cc445085f304ba07c4bde864c8bb306240c38f1489fb00e401a8df88703011c05980170da207d41c0825d0656226c450937d2a6e156495784fd256200e476c97371dad) (ReplayFast.packedGroup 6 0x19c03182bf01ba005c047853d1bc202cc3ab86cf0e8a1b5472d80b52c0e0a5c1d0830503be060c70783250b36227448b825d03e2119c7968241079e17cc31942419cfe68140fd8e3b036f0444785418381ba02c40a5c0b50d9e1b54a8f80dbb43e597206cc0b101ba598c05ada1f275902c606e8017011e14f46f080b30d9e1b4c05a8f450162178cb3681971c120aac74c97352d0639d2058c0b501b63cf406e829b0166005c047853d1e8a04247ab8de10d9e1b4cb4a8e55006e555c428886110ea03642de84ab0a42151c0588e0881b302d472a80b32d2a037406d829b002e023c29e8f45021237840a58e9901b239bc70440d9816a02cc00b808f0a7a3784b4a8e551e8a042406e80db053600dc42888751eae3cf4aab889f03ba55d49b6825d1cea048c0f8942e816b037400b808f0a7a378406d80b30d9e1b4c05a8521095603640c1829b031216f41ed837b10ad060e04780170a7a378406e80db0da61b3c05a8521095616f42f180d90306129c0428081053602cc0c48e6f2dfe030c013808b036e00dc0a5885529ce3a4c70b886b0be617e4b718e5d03e205ba0dbc1891ca238fc708938318f5060e14d80b30312005c29e81831ca600dca7340d9802e14f4059833d2dfe59ba05ac017011e14f40598241011e005c29e8de101ba02d406d81b7053602cc0c483db0bb218241bd84fd10a201b49ba88f7098203647288e930bc6608206cc53d0c62178cb3181972eb203641558081010e165c2af8e851c2e1e74744838923f60e1c1828e8706561c72318c5591ca638fc2cb855f0aba1e747088e591c920444bc344fd853602cc0c483db06f601b447b84fc8c13005c29e86cf0da659b42a38e531ca2157cb7f8e108bb3023c00b853d1bc2037406d829b0166062436786d3006e2144036937510ea23dc05884fd0a8e12ac2de885689fb005c29e8e071c0a5bbc34f8e0c816302cc0ee956f0162004420d8142836f0a6c059818907b6005c29e80430d9e1b4c0db85bd2eb212ac03a80850a8e59bc1bd885100da4dd447b85931e76381c26080d91d2a0774058974124ea38bc2fc96a31ce513060e5970e86f700dc01c803506f637c214dda1f103506de0598189002e14f40db829b19fa060e2f980b30312005c29e80430eaa1d5c36786d31e7601342fa85f91e9a39cc0c896cd1d2a052c729966d1bbe060c054414b8392052a14dc0170a7a02cc120c0f7067a59bc04b9716836f0624316891511da06dc0848107067a3cec78084c123f636520dbc62d1236358cb5a8f3a81b7005c04786cf0da613cccf595ea816b02cc0c48017011e14f436786d10da63d3c08480b5255e13cca9195eb0ab2129c2f985bd0a42358a05ac0b3002e023c29e8f4f021206246f086cf0da63d0c02681b71c1e00d406d885100da21549ba88f7113e09740f880b52eb212ac040852101625d042c9808b1c76156407740b58166062400b808f0a7a06dc70780db1e9e04246f08f43009a00d442a889f04ba07c4428887501ba16f42f194e71cb617cc05a936d0322048c0b741b79e8601340598017011e14f47a781090312378436786d32cda151c72d84ab006e16f4a738851016a21d470191011d49052e093969281b702cc00b81dd0396396c75285e3025a325206cce5305563a52047c08f0166078c04780d90166079c705408f802e052c27d86cf01b21b4404780db0e5e005c27d80b31a4637f417384751bfd036e06c814b002e13ec0478d2315f6090436786d10e5e50b415f8035016622d40c486cf0da6005c27d84a72eb216f436880db0096215c2718599255e355a06dcee308ea3b92047c6cf0da6005c0a584fb094e168c3de87c519de176412087d10f7a005c0a584fb2eb217ac2de80d901661f14368808f1c1e37f427e84f1009e032c06d881d15564a9c1f195ee811f597405980d9116a09040c486cf0da6005c0a584fb094e14843e887bd2eb217ac2de80430da21b5401a81b72c5a548c454881b10a24b849ba830501625d04045808f0c124bcc0a6812d053667f2304c6cf0daa01cc027829710f5176612080d90d9e1b446e3860900a2015497689c9138a26ec52680b50bf21c642ec8e048c131f443de8017029613ecbac85eb0f8a63a440e45d99b8e02cc12081890d9e1b4c00b814b09f6129c29087d10f7a5d642f585bd01b21b4401a8101036e58b4a9188a9103621449709375060a02c4ba099d5011e21ec694864c836f02cc0808189002e010c095818d1bbe05b404581f1036d13f63ab874d06ce0d7c36786d11c1e37bc6fd833116b22d6c38a8b5c8483052c00b84fb0482348c78180b308ea205c78a42418fa21ef400b814b09f65d642f586cf0da6129c29080d91c1202cc080860926ea090401a8f5709fa22a4a988eef0bb249b2304c0b12e82023c7188d291d31176670487570e8a1b442ec9663064e3b6c1878b4089fb052c06c8e09048222a47ab8f3d009a02cc08080350d9e1b4c00b84fb094e14843e887bd2eb217ac02180530c1238c40898d2923f63a64781808f05a202c445088612bde13f43f84609820200d436886d52e82218415c84fd857e0b642ec955684831b3c369801709f6129c29080b30da24abc06d856f0ab238c47aa82032ab9052e06c80b3002e1d5436787450da21b4c2a984a709fe052c1208f571ea2382429481e5175e)))) (q (q (ReplayFast.packedGroup 6 0x7840a2887310f223b447381671b5236bc332849482cf005c24597c7097a67ba033ce7f1dc2019c72d96011e8607fc2ff83ad2aa9057e3e287d11c06189c05887bd002e122c02795ff0bde1f4c36a86cf2a3e0f0c0d1803d012e4bcc8fd80f7268a06e405d815f02ce06d472d8f5f055a58ba0dac0170df2394476b8f3f0b9256020b3c01709161ef43e885ef0fa60f0c7238ecd1de20eb4b17415f8daa02c4367951f007a005c24586d1173a057c0b399d104b626120b3c6d12c0226147af415f8d9e1b446928dc11b9e11243fc838f07e50256027803d012e4bcc05891fb04fa1b54367951f00b203dc3e986d102be0254078832b069625740b3825d050206d47668ed71da202ec37c88528503048c00b86d11cba39947338e71149a099c23d957f173a0dec459425d8da21b4c6df41b5802e059c36c8097012a02c49a2804f007a4bcc8fd86cf0da2377cb11816b133602ecb3881b51cb2391c12e8e50836b025c9a280bb002e1b640f8804f007a4bcc09191fb075a06d212ed36f0df2373a0dac06100c61b3c0a1887310f2222c45596bd05023a1c779801326de06ca0b3c0b1012e03dc04a80f106960cac0af804f007a4bcc09191fb04fa1b54367951f00c2018c73f8ef51d4a3b847968ddf1cb60724156814310e621e442c88ab2e7a54846f38a88812b057c027803d012e4bcc09180b123f609f436a86cf2a3e0164030806500c603dc00b803b0d8a15642ba857304ba059c7a18e7f1dea3a947708ded08f6377c26081f904ce396c79681c9017620ac41682ad028621cc43c88ed111620e445584bb012a024c93d96bd0bfa19f43a086db036a0fc43db42ad9cb61b54367951f075a3b820b3c6d501621b3ca8f827d012e013c01e92f30246057c2ac85750ae6097407b82ad03f2059a156d1fb002e1d5c3e986d11d0e3a1472e8e93097a099c26086f911ea10147468b9d116202ec226957e82cf1b5405886cf2a3e09f404b804f007a4bcc091815f0ab215d42b9825d0fa647ec03180f7002e122c3ab86d1096213042028429017603b4195816733de1b64be384bd1da21be447a8b9d1162112415641678ae615d4027803d012e4bcc3e287d10d9e313c33e8c470c3a059c2cc935906fa53f2260c23f069603b2258c0170d9e1b447328a4d2cf21b64b238dce885303ac36a80b10d9e547c13e8097009e00f4979812302be15642ba857304ba1f4c8fd825100c21d5c12484050176377c2148e511dd63b5c0e484b1115621e425544b1802e12c4bc84429809e00f404b92f3024602c48fd86d50d9e547c02c806100ca005c23d84291c8e0724260887311da12ec2fa86bb1ddd13068fd86d50d9e547c766804f007a025c979812309570eb40a14429802e11ec36886f9097a2e74477837b1da211342248ca486f7005c01d86cf0da2099c36c883b035e373a12ec7d3016247ec02c80f7002e00ec3ab86cf0da23bcc76f8ea11cf63d047b0826704ba11ec36c86f9097a315c6e788ef047e20ec20281af1a9909f62818d2284bb07c40fb80ed06963ca20afc15f03e207cc0ff954b0aea3a820afc0b1012e013c01e92f30daa1b3ca8f81232cf209748fd806100ca03dc00b837b01e215642ba857302be3bcc775847b0bfe036606c816082bf1f443e9815b027a048c058806101ee09f4b19815f1d6a0f3401082e31e3217fc788427d81620194031888711022214456885b11e210a40e784ab1e823b5c3288267036a1024203827c8957056c00b847b097612f42ff8eb51ec214046914429802e3a84b7e8e9286f702c404b804f007a4bcc3e887d302b604f41a5837b024602c48fd804f00c203dcb19815f0be6266c21483d3079a3c7c78696cb05c6065c9ac8f228853048c7738eeb07965b2c7728eef05c600821bdc0b106960cac02791fb0daa1b3ca8f8063110e22c41bd842908ce3b9a214c6d50d9e547c01e806301ee0f4c1e68ed11e1a099c1719a0b032e0aa40448f2d09ea1be478f437b9162119c768973d1dcd097605891fb00c2018c07b8edd1de23a7413381f3030603c4195834b1e4a0f4c120c8b702bd060e0ad806100ca005c2ac85750ae63ba479f816108f6036644288f1097502c60838109150a22d47808097016259e478240b1820e042478080170162170435d8f028163197400b848b0fa21ef405886470bcd02c632e8107150a22d40848f010162056c00b848b0f8a1f443a2825b04ae0364aa595c70aea15cc6208c271e123bfc31386650bfe369206cc4671df208e41218e891e1219445e440b1809e00f404b92f3002e122c3e887bd085239a409f8e032c463a2478481c903f202c48808873111659ec2f78f050ca231040da823f1a2a10c477c40b1809e00f404b92f3085204fc00b848b0b9267843578f0480cf3a9471d97891ec1005e00b8f0f00cd023e2388f1280cf005c0478b5101ba02c40338f57058e687c7774067816203740a5806681671b3c36a965d2a3e4eb2033c0b103060b1c06c80dd0166019cd0f80dc80cf09040338063057e1b3c36a8e472cba37ec9d68e6703ba581c14b83a1060a166cb1e889d1d0e09740fd81fd1c4206dc773424180ce018c15f86cf0daa687c7238dfb275a581c14b83a1060a59740ee859b113a0974d0f84671dce07c43ab87d30da21b544a6943108063a1c22d81f5069638820c1c0d90162) (q (ReplayFast.packedGroup 6 0x101474a83d31a062e0c0d48d1a824b019407b8145281a3a52058c08f020603e40828065002e122c3e287550fa21f4c3e587450da21b4c3de899b2e36136c9ff85511ce638bc7808f451e9e15ec7a685f70162051474a8d290bda394c2e3838081631d5436886d332665532047c067002e122c3e287550fa21d146fb8df3011e38140588e0d024a154470380ff021637bc6fe816723f608b46fd8e0107a61afc35c8e090c42382c2fb85251a15049635e812482cf37cc0478e050162019c6fb80650d7e005c24587550e8a02542a88e0d1be61f143e886d10da61ef470486210bee5c6c70781451bea34a493885ed070105162fb80170d9e04a410595c9188e123c61440b180ce37dc07b801709161d543e887450f7a181c35086ab1c12155470585e71c0e14942e080ff1bde08bcb5c8c27016237d2092c99b01b313d4b1640b181ee08241038e011bde02542bd8e0701e6042c1a58dfc811f37cc3e287d1095e023c05886790c4e17fc33c8df1024a005c23d84af00ce37dc245814503e203642ae886f1c0e37bc35e86b7044249c4705915d1be905160338df70d7e17fc00b847b00c2019407b848b0fa21ef49388e090bda30fc316820b042a24546fa8def11da34b4a0640b1811e005c23d8df300ce37dc030848b1c1a02c470386a10d4e382c9388e090a4a17e424840b19c1a019c3558df6811f37cc0338df7011e17fc2fc80b11c19023e00b847b1be6023c70380ff1bde34a46fa8129028a38342ae820b01b105160338df700c2005c3508e0b0c3602c63538e08811f019c6fb808f1bde03f46fe8f3504fa383c6f784af0f8a1d343aa87d10d9e1b4433c85630c4e162c6c28d870e2a3622047c0671bee12bc3e287d11a5237d43558e0d0c4e1adc00b848b0fa21ef470586bd0ca238242f385c11b39019e0328017020203ec05880672cde37bc13e91fb1c1e37ec04a8e0508f61be40478df3028a37d409481f302ce12fc2c4963282cf025470285ff0bf238343518e08828b005c04a8e0508f634a4bc48df11c1a07fc2ff972512ad023e0808067016259bc13e8e0f01f637bc8fd8dfb012a381437c8145009e5a8c0474145802e1b3c3688041028a2b9a047c067020202c407d8def23f637ecb37827d1c1e025470286f9009e005c3e287d10eae1f4c36786d11bea023c01f818d08062e741f58e01069608fcb7d97950c3a38349ac81f905ba315c0a2c6d91bf1023e0808067016203ec6f7966f01ee37d46f881c923f637ec13e8e0f0eae1f4c3de8403011e009c0a28e01069608fcbca942f1c1a0efc1de8ecf03f22c4a0a2c6d107d607dc5ce8b170df2039c12e8e04811f47ec6fd827d1c1e013c36884c11c020fac0fb89a3173a2c5c97986f902d6266c70240678162042407b8067067a013c04b91fb1dda05140b3808f0982119c79041678daa1b3ca8f8ed92bfe394cb4b83052ee9023e08480671ce602c400b86d50d9e547c76c808f0db23d3c19e91fb1dda013c01e809725e603dc3e887570fa63a54201813d039a051c6db8f20828f0b9404b803d0f8a1f4436886d3069603b40a382432e364a2c0cc8620828b042403380170daa02c4367951f1db2023c36c8f4f067a47ec7768267009e00f404b92f30246018403180f7114a22ac43c81451ce655dc1e688171e25051601e8166811f042436a80b10d9e547c0338ed9067a47ec7768267009e00f404b92f3024601840478f21028a2294455887902be39cc0b3ce031bbe59c42558e5282bf018403180f707a655da0a2c26700c609fc18295e0811f02c404782e302121b54367951f00ce3b6419e91fb1dda099c027803d012e4bcc091806100c603dc3e887d306961304a8c96d901da051c739813d060a07c412192a704fe3d3427b88a51e8a21fc2fb8160811f019c084808e80cf02c46e380fb00ce057c0a28e2d002e02c413e8e3b0daa1b3ca8f8e1f0db201940318e210df2037438f8943114e1bfc182979082bf03ec03381451c5a005c058827d1c761b54367951f1c3e1b6401e80f70da214040af8e131b8e388437c8ae90c5e38941e68d2482bf14040af801701f6019c0a28e2d08f602c413e8e3b0daa1b3ca8f8e1f0db200f407b80510326022416b8e210df2059c47484930a4216920b3c06500c622f438f415f80ce05143a687550b161a8c01e80670daa02c4367951f01f6387c0a2815f1c061564716801704fa38ec36c87570fa61b440b39a1f1c42100c25e86f911de2e7445396bd081e5e420b3c0b104fa03720afc55901f638b42ce80fb1c26005c058827d1c761b6436786d102be38c4b1685f91b821be46e38e2082bf03ec70980170db202c403180f70d9e1b446e38e21097a1be447a8ae9116218bcab08e2481b3018403280d8828b03dc07d80b100ce005c13e8e3b0daa1b3ca8f8e1f0db2266c27a825d0ade1ad471b8055002e122c3e886cf0f7a38cc0a28e030c16385c71885e70ca217046d441459c6e00f412887c50e9a1f443678e130c4207fc3178e251b8e38841e68c1b048e5a94321406780ce02562b9825c80cf02c404a87bd0a86005c245804f2bfe1f442f797891c06068c01e809725e6048c8fd827d0daa1b3ca8f80fb00c21f14368862702be15640338167028a38f472c8e451c8e394436c86f90bfe37020b3ce771eb607fc0c1414580c2019400b86cf0b92) (ReplayFast.packedGroup 6 0x20f4ae840a3828e1e7487640a19172012c87380a10e0a444c73e80471ffe011402d84d11cf60d3c1748573220a0b5c876879d14822b2453f87ff160a011c02584530f1e0cfc95d8836814322e402590e7008a39f40238fff00b639ecc89834e80b703c401580290142028c95282b709a901160238fff0096439c45c8e7d1cf60d441a4835506ae500c1a790ed21f21d7c07796c72226016c45c84830a1201144c48ab102be059c92582b314fe00cc5828449152a060e0dc839d2f99059e023804b009a132457a8b050f1215a20afc989090601149f884d30e120ac415980892a565fec53f8b05033a112412481b91529016e0238fff0096439c45c800f00b639f473d879d220a13d42b985a50a421ad435d910f2216057c1a883570ebe4a7c29a85f321fa1704248415f8ae6034407887070a3202843af41478096439c0238fff028b0d2416b93a2824b13d42b985a481a3044c27a85732d82135204ad5992aa65b22047c443086a32ba032c5d10bbe1f5a010c0211729018e3f58b6500c3107c5d04021b17e2e6200ec067003a3984047801709161d543a286c11ce603fc70980212dfd007603086c100390186047806100c6005c24587550fa21d143de854d0bde5bfc9e68f4901fe38ca031c6b900390186047801d00c6019407b80270e8a1d5400b848b00c101960ca87d30d9e1b543de80d902a20344a8f83bc80c7007404787570fa6018c68c8099025a0ff40e24063803a065404780f7002e122c3e2874d0eaa1f4436886d30f7a018c06c9583012a034417181450bce1a842c3862109b63ad4032812501fe3d120a2c01709161d543a2954f0c8a153400f80c2824b1afc71840d1ad0e388c07f8f0080cb16f403280f704c607c40cf40959c2e03fc74a4063803a1d143aa8017091603dc047802700c3030c010c6b90a990076047806701ee005c24587c50eaa1f443ab87d30d9e1d1436a802100c23a04094801d1d7603fc0858e1b1d56013c04b91fb01b25bfcb69951f1d5204f42a683051d4e100c0af95f71d7e018c171961b254e16f4ac08ecb028e13e47588eb70c460fac1e985f91a05018ecfd8b61199610645b1401d80ce023c0308e81025200743e887d3027a018c75580fd1c36025401396791d86076c3548eb70f8a1f4476386270bfe5d1a031c0272cf23b0c740801709161d5c3e986cf0daa547c13e9a1d0806076c4c1814d2db500760338e81011e00f407b801709161b3c36a80d91c36292407e80911d56547c13e8ea7343a371c00e80551336097427a856f0162091c3178b611835007600b80671d6e11ec765805900c600ec7548d6f04ce007441d88c7116612f406882a880c3023c033801709161b3c36886d5024a3aec0308f3901b2014c02a8e1b01fa3aaca8f827d343a35bc574406180ce049475d808f0d9e1b5409680611c3603f4755951f0289018600b8067011e049475d85431d8604b472185c909161ef43e885ef024603dc3218521004201843e280952f123adc76386272aca17fc3348d9c828b005c2a18ec31c86172424587bd0fa217bc367827d343a07b45e54125811e019c030806301ee1b3c36a81448043023c033806100c603dc36786d50042049475d814581fe042c70d8eab01b234a4a8f8f0b08290496047802100ce005c24587d10f7a150c7618125025a390c2f785c903da2f42092c0670da23ce406c807500a6015457c8e1b1ade03f46918eaa8043023c033801709161b3c36a81450042036470d80fd1d56547c13e9a1d04fa3a0452486cf18b60494123856f04b900860a280671d02023c00b848b0fa21f4c013813d2cf23b0c0b38021036a060c40a9a1c836b005c75f80b10b82266c6d285f91d6d008603380272cf23b0c07b80c1002e59fc01081db1d7e17045e841678fa2023c0a280270fa604f4b3c80671d860094740801709161b3c3de85e7029a059cb3183c516c2076c5c6416782ce023a0c1c6cf1ba219443518ec682cf140407b803d00ce1d5c71c827d0c5e076c76599fb2c2d05160338e810252023c07b80170fa21d5c3e986cf0daa3aec07f810b1c363aac04b91fb01b25b4ca8f8ea9027a0c14753840302be05142de95811d96051c75883d307d6341a0afc0671d4e47ec754826701ee1f4c3de83a1077a548417188a502be599c7584145ac362d84cfd8cce824b3a0452486cf0da21b5462d8ddd048a25346b740d9807a1b5436992b281631f143e880d90c45023e047810301f20414033801709161d543a286d10162051409286bd13361abc3518e611c363aac75b8ec31d8e09f48fd85ff0a5635bc2aa8d64824b04140338124828b04943e287d10d7a1a8c70d80950c4d049635f8eba8163023c08280670f8a1f4405886230c421a4412e86ad1d7502c6047810301f2019c00b848b0fa21ef40588125030606d40a28e610d561adc75a81671ced06d600b86d11d7e38c478186ab0d6e09f48fd8eb51ea254c42958d648307005c24587550e8a61420a2c10301f2019c0308065002e1b3c36886c11c363aac75b827d23f611ec2fc8d6f097e35946e088ed091e245431641258162023c08180f9020a019c00b848b0e9a1d543a285511d7639cc79d8e2f1e023d148fd85f9028a060c3508f4d0b0204920c1cf45002e122c3e887bd1e92059e2f3852b0b82356a0a2ceed0eae1f4c11682211e42))) (q (ReplayFast.packedGroup 6 0x4ee41ab803f050219ac1a8428186ae0a043ef833f31be10ac4cf4357807e0cfc54f8a710fba63844d5433d867e01e451c803f14765ba44b3924d2f9e28c2078c03f067e01e419e8a39147628d4b748967249a03c219ec03f067e0cf454693c514d61f74cb5433d889a10644d5803f136a0cfc3c087dd0cd651ac4cf4281807e0cfc5278a590fba63ba078d991146100fe9df803f0cea10944d5403f867e0cf401f87d931d6501c140403f867a0cfc3c0803f04fe03c4c7582818ce226fa078c7db15ae03c44df842d143900fe140803f00862b0ca0387df14b60d5cc66433d92ce49343f4828106f620c453a833f10620cf21bdc33f0f0201e451e827f147d0d5e3ea93a6867f0cfc03c807700f628941c3984c867f00fc020833f0fd6105c9308a92867f107c53042b7871a09c206fc78108aa51aa03cc2b701be010c02d807928fe4ee419f8a8316022bc454c87f92f9e1b1c3f0838f06f50cfe02d93b9067e1034549433f80f2016c06f93b927860bc415b85bd067e259c993924d11ae5f3c96e8a6b0f5e1ec49e4899f2c5229da19fc03d00825ba420695c5151501e603c833f00b60e54211840915310cfe02d87eb3199050602080430eea1bd203cc05b145a10349dc8a1080b70adc06f833f0d8e1f841ab805b141a283c3fc838d143a5f644bc97cf1449016e02d833f00f201ec1f38b01028225f44bc891d1506299406f87f9056e1b1c410804100860f74c9883810b7e0eb48d343818ec600fc02080432106424436c83c306ce61320a0c0df2f9e2a0a02dc05b0cba0adc19f87e101be51a44b3924d02825f3c20f8a4e82830adc06f8a6114fa1fe421e838d0e662b6202dc33f07020d5c02d8381067e0adc01f8043091e19ac84f83f114c205044e643f1856e0e04b748967249a00fc021833f091e19ac84f876d01be01e403d97cf07ce293c1d591fc80b7107c02d43c38f021e8202dc2b70fc2037c01e8043141a29543bc85550a2a297402d997114ad0e06532833f16022a0c15b87e10d8e037c3fc843d071a4b741bdc9792fb22b721abc41b0846299219fc33f14be03c4532842314190cfe20d833f083e2bc219fc2b70fca037c02080430fce1bcc37a87750e4603c419f8a13144228b433593c100b10c2e3c092fa81e3010402180f0856f0adc1858357008600fcb5b80df008229ec5418a7524b229c453e878104fe29da1abc30b056e0d5c5808aeb01be010c01f96b700825e6c92c8723158e2a84579878704fe2b621abc7e90082010c1bd835715e251f4516435786ae107c52f93b9081a2a421bdc0df08461da43c087f90082010c578979b087a56aa1abc0df0f021fa4021803f2d6e010492c86f50eee286c509827f14390cfe020804315d61bd43bb8a2486170adc06f8041008629cc55c87e715761bcc37a87130eee285c3c092fb25ce5f3a15bc03d00820adc185833f157e0d5c54f98e52b8a285c21689b486af51a41a8c67113690cfe15b830b0cba51a455f430b81be00fc02196b7277e197433a946915ba2b3c553850d28721e0458042b7856e010c01f96b712ce493406f830b14ea29f419ec781169229da185c0df0ff2010c01f96b712ce493421e883325ba2b1c33e8ad8856f259c92680df14e61fe455d843d25b90ab621e98de8553171c9114281807e010c2d886370bd909fe2868665287109c6363938481bf037c021803f0fd24e9c3ea89dd161210acc668a6884b710ecc524245841e081c86e41b5a046082c7f64167881a64120afd11d29f6434a0a3d07d312e449a092d18930ca41f2078c7e728f9037e1d88ac08147023407c801b324d016e52b868114b901663b2931880af015c342868d155d015e4f6868113ed003eba0855f3105002e02580471172439c7ff800b001e015c7c7805b00b21dd495180a121c2444c06f90ed0616289c50f80a30db2441429f90fc81bf0444c594059808e3ffc45c8059220a02b6089812480b3016488980a30159016602c805b00ae3e3c007800b008e3ffc02590e705b61b9437390fd21c2149c50a830b2a2e43b2056c05b00ae3e3c5138aa3015a273a02cc05b00ae3e3c02590e711724a8c05090e12226028c5768aa30db20164c7e90fc80b7015c7c7800b0096439c45c87790eee0284889805b09ea016488280a31545016e00587770ef2011c7ff88b931fa43f402d87252209016e45c804b21ce002c3bb80a122261de402b8f8f0146149c5514057801e002c0238fff0096439c45c965f0ae6441402d8779063a1ddc87080a12226028c02b8aec81430b6c27c87050e5d016e02396d31ffd016627a84f3220a149c87e400f808e3ffc02590e70692002c3a5800f24f2016418f810d012e38e202cc04b21ce003c93c90e1008e3ffc1a490ed00b20c2cb698f8e80b3003c5118a2f00960134ce040578db243f4022c4f331f9003e45c804b21ce1c1488980471ffe0d5487c834921da003c3ce91050d8211b486e400f94fe10f4582400b808e3ffc02590e7117239f473d800b02264414007835106aa0d5c06f80e321f21d7cb639113014650a4582845513f9003e0238fff0016044c882810d1f1e0444876807f0096439c45c82b505761ba4138870521c20c8c889830b0146289a005c0471ffe012c87388b91cfa39ec022805b069e09c405082b48013015c007800d0016002402c83ad03d2) (q (ReplayFast.packedGroup 6 0xc46583831115de0ebc57f87870fea00ec3c487150ec6010449988eb148a493448589530f2e0bc498b92f90f4210bc9a443af95de1f8401c803b14561dbc37188eb12a6575c57f4311908e2b3440185bd160e262c01d8017006a00e43f38a81087a12e44be897b12f222fc95e894111924c0c1d78aff14c624c451598870ed20ddc2048a4506222a5c39f83950e0a601c45385a71402068c56d86850cb524c63488803160e52b4a3f87130e5657349e39529148a12bc49b4847960e1e1c01d86e112fa25e449c8941123a2bfc3c48aef108e1c4c97d8a2b260616a458387f510421b2401d801700722a0421e9931278e298c522829315b619f44988aa52b265314c0a845f1da5211e2d48b070fea20843648a813262298ca568a2b0ff710844e947898fc256b2370ca81097366ac58343d191d22acc4a286e112762b3454083d115de1c5457f43d187a22af4a028aa5160e12e44be88fd0f122bfa1e8c3d1160e12e621e98d087a316a425c87fb12fa25ec4bc894112264c0c42389870c0a18041e889830b864e4456d49878d0e2c1a4c1c7fb0d925f6456d43af807200dc1ee838d0fca0eba49dcaff11d22acc38a8aef160e260c4be897911fa4c0c3c48aa528222af449d8ada8f1300d401d850b0ece163c29746e1956623a401c803b15fe1e245778763130e1b824c1d7cf150125164a28aef156623a44c189879266493454087fd160e2b6c21e98f693071c4c01c803b0dc21d8c57f495d84be098404449458e261e2657f87891501250e4b592f725e11e2658388e915661e2450097cf087a54a44bc84af09724c0c566869315b612f455e893b80ee274a3c4c7fd0fce1e24364803508762c1c41097cf2a5225f44bc84b911fa247456692fb14562b6c49d87770a1e2af4a088aa50ece163c985493ba60616acc0498713262068c54b91ef14c520f6229883c8a6700d401d850d0cca14ca49bc7972811241601c803b0e2a1b82474c8e915ed173e2d585ce91eb1ddc17a91ef05265314c0c48ef807200ec476c7db0dc523a621289c686d700d401c836a807b00f46ef48e7807a3632472c03d342d1fc601e87f0894300f42504499807a126246bc03d2a75231e01e97fa917b00f493948b9807a5da245bc03d2eb922d601e9600916700f4ad748b1807a518a456c03d28c122ae01e9542915300f493148a7807a52ea452c03d2a55228601e94e4913f00f49fd488d807a4ff2445c03d27f1121e01e8486910f00f49cd4881807a251243dc03d25c521ce01e931a8a2f00f428b4385807a0e12437c03d25e521b601e929490b300f49454033807a00ca044c03d0111214e41381c090871e3c3db403f908600fc8f4852723c900fe295803e90873efc7de85251f7520f6152883c90831f44c7d8016907b666c97b98d090771f443e387cd0f7e638a41cc17f0bf2157c6b148338332557a416c395298520ae3ea97e0903700e4cba47b78fee24ea3d8c7dd169d099e02582668d471d8c351464d8c9a005a255c6970955103e3e6840e87e3163c1f84791904e51da3a0c50312091cce21e8cd08e4b1e5ccaf471f8cfe524a38ec7dd28f112fe08984be8b5f072465340a98a3a02a2260c1110981002618780088a2316bc28847198b6e639a384c5b733491c1e3f594848e0b1faca39400b8092002a36dc1f731091a26344950c8d8b1facaa0426784ce2102353c7dd0e651a8e3bf933e8ce71facbdd464d827e5a72318c8230f2118bec3c98668c171facadf4609843e52ba303c3172ee9035e21280d68bfb200c5ab45ef807a128c2da83850a2e02f42aa45df83ea3ff22c4c5b10b1117662d8863b082916fe3a187490b09166e7d691930a4e46222c4c05500a218ec40186228aeb1664a0485832f2e559a0a0c03d00aa134c98d814087831fac1e0456f9022202c09b4569832205b40b98619026d14fe18681d71c9501960cc80652abd035e20f8423165d005643688f101ae005425d453d8db2171c672453585b224da280c197287513f616f83b5287e292a27bc03501f2210a26bd72f2cf217a225fc57301dd12f62d88803275112c6075879708b250d2255c03d0f2e20142688711321e665c159931b27f605ac313449596423104249c66f18a51246343868d188910a64058811027110563f485ea881f06642e8955e87e71e0c48e89030b1e51321f8c50b0f0615921dec09f2505047608e836287030ccc19891c6865f40cc815832f20790dee2da81be86af00ac01781c486a31fac1de433f832224dc3f5992485fb08d4a18416182fe0582054c2fd01d202a2140c2fb06b90506269974309ae1c0c2c3405b807a01449d0403d80b6050401e840d1535016e9dc805a828300f458440f18fbe63aa03dc2010426433a03cc1dd03923e4a03bc663318101063b184410f1e4cfc9739316807f14a48f1403d807e275401f807900ee01ec1c3803d00820c7c2108a2c80871974975403f850200fc0788141067e01e40218a3b146a28c422498e11329010e140804314d610644cf4043807e03c40a08043067d0a0601f80f102820cfc14083510846283c021c373008505063ec87dd0fb6050455c404381e20cfc3b28781007a010c418845312fa637c48e865d2fe61e8a1a8c0f1050201e42118a08867b1f74c70428180f201dc01e804100f61de417a8387064503c619e844101e2) (ReplayFast.packedGroup 6 0x218cb8f4989809e262253bc053011129d653a81f503e63f7a53ad055040e3f8a506ca09141a08040fe8fea945704a45154a73879a0f82538c2c7236d29be3f583e3103929ae535810102123ef2535cf9f020a459a534c87324d11e963d2901501f23e7a07dc0fb14d2041407f8f6494d33ea407c901c81f7040408480fb1ed129960fd81ff2069298e027810d011128c6a9c9535206128be5188a2f1fbd0b7616e82e307811e9e80a90cf042a45aa3d2c10101f63d9a398c7a70e621e92530c995106d297e1bb837318d5297627f847d008a1c8c26a4a5b8e8e1d642a94a39830228e252ccfe120c207ec8294a5781fa407252ac4e12461293e02a84f301112936094820b2c85292e0fd90c6947b014c51e4a4181fa040c7b2401b80365c2251fc20303f6444a51ec8b9006609ac9424a3b840607ec82f4a39830a05e486c4a3582f6062482d4a3183f6080482c4a0b86ee0dcc505416fae4e05ba517c1fd1fc9192e40e864b0c7605c23b7c5290edd28b63bb86ef8fce1bba282c7cd0f86141427c861c94570f2c46a4a279d023abc72187572542100c1d481d30cb3059c5b2447b88f61962512c235295d288e0258047202528865108a2305a20b0c8e24a23944246d416391d894430b1416982cf237d287e308883a846f08dc30e4a1d86920b5c15a4a1b83fa07ec7e381b71ed52866a4e8032942f475c902879d241920ae1ce882a942b078cb584a13900a188a508d51d16ca10245974a0f83a6075c7b94a0da18644740fd90069413282410681f704123fb2504c15f03ea07cc7fa40138662004a122c1b5048a07cc0fc8ffe836b282412281b49413400c85e82152251281e9cb85c70022006432c46a78fc25f6224dc39517420e545bd8ba30ff227f424d8967249a4b745cf449b872a2dec5d187f913fa0e2c24d8b950d4e2e6224dc49b072a19d45bd8ba30ff227f43ea87c90f82191c2f589b90766122c251881d17361c4c3b587db173e661436e449b872a2dec5d187f9134e27f45c887712dd22e54503842328d22ccc5cd947f093622e45cf82f725ba1e0497395ba940f0e545c886651731125e24b803293fb0e544eec9dd16f610f45d149dd886210dc5c749db8fee2e0a225c9db0896111c5a549db9622111458a49d587664a424e7c51725c927362d6867f0ca9272e36787770ebd272633486651759271ea548830937f04b4a80429589e20b4cb98426d84da0a524dec12909da176a4dcc7c10faa179a4dac7550e9a16124d9c13716a909160fa8244935f45fc84c81c9227d09ce13982b89357056c9e881f303f6403a4d4d1850a563ea24d1cc551849267e89e906d075644b24ccc1cf039242da4cac7f90fea1fdc68e498b89da18d24c4c1110111261e4c38f7d02123dca4c3c105020241e24c1c9831fb63e0c0ea8f9a9307260c8a781eb20d9260e0e881d9216d25ae28a87930b0925863d192e725b9251e0f481e320fd25162cf859d011124eeb6a86850d1a2eea49bc67d0d022ee245dc8bb1f4607a483948bb83be22ea36fc7e10dbd24c65cc844917090c3e18786d911f524ae4019328922317dc2ed43d58f0200121cfc7f907a900be0178031073d007e00f96f10389243e86581fb202124161a993f50ebd23ee6498425167d03ce07a80f3005201fc15a48f9886e4c5a477c2d129cd23b63eb85e70916005a474c031005a16ea1f3c07d07cd232e21d838d104616b40ae89591196538246fc39d03720ffa464c78b318522ee83981e31ef10e9617082e707810e8e1d183a5210d22463c387811981211e178990690670b8c16f831e8ff70d441cb82b48f131504252476f820a5c7a32cd7110a4e237a0d9c129040e06ca2f7c6850ca9173e36787e70fad09063bb856a80270b0cab6886b01aa004400982408a670924a9f824689771434333865287a30b741a8434186824a921b5c50d280e19945a94311904663d2177c0c70192009ca6c42a7937210b450c405f901220ca003c76906d50016286943880030c441e880010edd000e01c803b0ed623b2000c8e900021d940018005126623bc20f8425000e270a02ec2890bde179a003c423131e266492d89a8800b23a40038005084a276a002d24d2f9e001438a8a78800f49340018001000e501455497cf14dd001e485800300021c4c0038005a49a1dfcbe78004800f2aa4a08932b15a625ac55b400592164934003800500be01743fa9355169263244b08955097622ec1534003800610944d940038fba19842e7891131d5000640f87710a1a14cc47c876f2b861dc429988f9249a199447e896f081a108cc7587a9084a143499387ab0cb2194c4ed80050006000434298c903620bbc448476f884a272a370c3e3254d173627d81190b4912e616f83e687a30c4421289bc875f10f4c5e431186222bfc3238abd0c7e2b342d4862911d200ec01b87fb14560ebc4be897b1272243c3c485cd15de1f94531881529590ebe37088e8862323a41e88311157a0f4458388e915fe12e45668691097a12bc3b78aef0e2a0ebc49589548edf1a4425e84af160e2bfc56d87870fea2084364803500764cac552850d0ece274ca7788fb11f2231492689470e025f24c64931705d20a7c5008a45085e5e8225cc3d1160e23a457f8adb0f0e00d401d8b4912fa24e447e83af15de4cac552876729de274a1d7c7631209)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x252245bc827116d363687b913f041648526c3cd8703f208147474d879e5607dc7514d85973a1c546a7407ba1d201ec7f881fd202935ee0ff82031ff935e60e781cb1c1535d60fc8203201d023e21f808e9acb35948f04d6f886a64a26b2d84722c9042612697e7026600ca083c107021247a26adc2e104ed189ea2a97130c4d355e3aa874d0b0d353634b85829a633d940f58fe29a5b3ee4ba0902e836702440d943c987960f248724a79820a29e2692d35d161219bc3348d7a99df467c0f6907e95cf33bc91d8fdb0a4e488a4afcae712bd3476237917495672acc8eb91f908da45d249bcd1d126e2eec3438bd49a3b2f7c5f4867b1789346e245801706b20d4c6c94d0ba5ba4b9c1e149a98da61b443aa874d3291166e4d4859a994f33046528ca72b29340eb7f99a92da533be6778fcd0a4a3f52677c5290a56486a555d1a322d61e748ca49a9955626a2672d11922561e748914ca5994a33940e781e51f35339689481d91f5d33461bf837d01112d2e5a58cd120fa07348354cd183ce076c8304b4b83da077c5a54ccba11e42ec3ce90ac9333332c4cc912903aa41fa4ccc99903c241b2665d14f216e07248cf4cc1aca23b1a653cec91eba073c7514ca59fb6453c0e5919e992b26ac5a7879d159d324e0e681e71d3d2d4637482bd072e0d42574c1cd1d3926ae5a881e713550e9e84a83a7210922d645a8eca92bf3dec0f290a4828f051c4af8ae91f2207ac8304ae983b207547b94a9995322ba483c4a99953207740f08fd2851f0a3c1204c8dab461e8a5d6cbad11f5306e6468c1b03f207fc8644c8da24e436c105919e98f73e447c3820b1f5d31d6b1b95828ac7158c914430fa3ea0c3c7df40c5a9fa4a0c0624495892a198c3348c4298af0a2437a4b09a6ba35fc3318d90947f28fc8124aa98ce2199c6904a6595522c22520c7650ece2eca3d3ca650f4d1e9652087a494cb2994b5390ec8ac7158c8234a93952660c2187d1a5061e4792555c5290a4a3e9218ec8410fda04e418e82891555313e39f9470988f06ec1cd8032988301fcb7a4c3fb0922ccc2118ba080f301e49da4af38a2a5e02524ca4933fd257e4af8147039e07947b84a41820e290252bc779064928265048a56942328440b3951d084231d2525caf3187e07d45254c3fa01607cc7fc4c27976630962c78bc296b32d643388b590cce314a597c34b26c926ae0f78fa88bbf177c4d54aeb95da2baa2efc5df165e41e2596c3732ebd177e2ef89aa95ef2cc49e38b2c95e7435c80e82072245051e57981469357451c85581c92325177e0f081cf20d10e0657b89ab0bbe4f4219ac72901110cbe1c0832f066a477a60fd0ab1fa607448a34c1ba29e07cc8874c17839a403a55ec70515792a96bd593cf037e21cc5524c0da1b6084c8104b4f981a079c5a74c0d9f3e07bc8b44bbf977e077c0f18f74977f3e7c0f4906e975b1c545a04af983ae3f7251fca3f15f240025b0c79d152d004e0be801296bb369c5a945198aae00ac28c947a96b7076c0f78f9095db07340f38aec96b330b43348c2a96ab102c212842119012bc6cc081c5049101e6578807903963dd255ccab91fcd2d4e3a287550a99125e06b8b4508362dda196c517092e0cb250cd5dd11be28625a8d19303c63f4a5a7c1e31f7d0cd619a91ba9697074c8934b3f8fa659c45134b2f83aa448a588c8b925412c2686f91a3041644aa582d5490b0d2c067cf846f1f41004e1e6801295ff45a4237917295f711c47db419983320aaa57cc1ff20a12bde4d590c8952b2aa454a8a9295eb11b48fb4a93952607fc0f99138953f2a7c8c94af392be41ac0e58f80942b4a5cc2c4a0f942a283cc56906095e301e48314aef881610946114a8b88e62a2a576c1e31f312bae7d681d7224d2ba67d481eb23250e061c0832e95333df40f290aa952f2a6454b4ae783ba07847e74add817a02fcba54adb81320dea139c2d704e52b663a28757064d2b5e238847323b12b4e04c812d03892b3e56781e303ce3f72567cfb103de4682564d74b01852b1e56381df03ce42e2563d08103da46823a4c74929292b063a198d495570e145554abf95822afc7b981ef20f92b0e0b38b9c9583078c0ef81e71f012afe0f681e91f592af60cc941a95771de42a94ab983ba07847b54ab7ae020932559cab308d211d48c04ab3a3c211ac8b54ab18e66305c21b8c1e955f1e04cf24aad8fda6622555c7ed331200ca18ec7ed2af90c5618e8314865b00cc1c28488860f0c1c19680a2950b5c646048a8494d72aac0838a6a955729ac08581031f512aa655481f303f2444a554d0cd03fe4542553c20b21ad2a563ce8a94954b027c2c34aa3a0aa41cc1098fe290831ef44204a0d87960f4c8e0415f941a057a550c74b32d92a5654a81f303f2441254fd1690f3a468253fc04914fd2a6e1018fea953311c423991d2952f459c237916e952b45240ff90c6950301245404a318ac647fa504c1071461057e0af8a092006084c85e4a83950641e252bca5714612a4e85f81f921d92a460f981fd03fe4502546d0f503f24302545c4712115295e0858a5695135c64018826b2e852a1636a87d6950741bc3ce908089ef13dc9be95509503013402590e294ff012c0238fee94f7012453d4a7d80a60b5c0444a75808e3ff211bc2370c45296653a8a5894f7011c7f64a7990f2) (ReplayFast.packedGroup 6 0x4d4c6e888e51a4232f4418897d123a36f441e8dd3072a209c6b088011bae35a438283730ec60f0c3d187130b1a3b8ccbd870f8b761ba4242870e9dc7191c33a86c29c431de43f586c31ca61684bda8a7d28b9337e70984252fba4d4c20e8ced19be333c2d692f10a1e3b8c1d7405d8fd2191c33a925909460172709c4251b5310746784d618a164bc44be891d1206375c3b3858f07e25304c539641095e374c65e87131a9f1e543854d4587623582490c3b11b0124062d68ee531ad109e66f842719090d863ca8360906f16b4c6d8b490cfa2484057471b91ee1652364c7f70cfa384a2d4c6c91b511066212840b083235542d498151a6a35146a485ad0cfa12ec425897f1a0e5f3c6a945a9884a102c6aa8419195a353c6a9840b083210946a289010b522e7429084411a7e1e3c3fb855903e20dccc64897d257a24746a48663108650e439f87350676603cc53871b1d6116a62208d3f0b521e3c3fb86950f265a940658d490cc619f441b897d12f24af498186530e7e0cec1b98d529a9f32b46aa84411a8a240469f878f1a6a35243fb867d282d24066a287f71a9216b433e8e21173a24044bc9303097634d49958d4f0082354a710cd490cfa16b43fb86950f261104480897b12f2244c98184bb1a6a166433a96a5281212bc30086290d8608b4110921503b6450217cc2f91c41393e3cb880131161e5c72782b112b93bae7758cbc9de71e4c26387270e153bc64008729055e5b5a158c2b10e52602a775cddb1ba2375c0208dd2965b0bb42198b2c9d531634cae4d478322565a651c4411945350e38986ee9a73247499744199dd634e46a384191b9934e669c840b1a8934e669c84191a8535063918ea9288d34e63b284191a824c2469c4eebb2fe10949a9840b1a7a3524773c78d0b5a143c5a48ee5a8723b8e4bc930303b6196a770c437123a4af41768373314e640c2ad975e9dbf0a4ccdc4ed984f20d42544c2df15113b5e4628ed592a6603a769c5f70bea43fa768c14d02793b362778eb09d931e4cc054965854a259275bc5b3290d3ac607f97732a6d1dce220867d0cce1dca1f9c76707e523b63e288ec9d5f1c4c4aa4eabb3b61cbc42c85030b053aa6a228a2c9d2720043f395ca9c7f257c8c649218a1e248255ec827157925de4bb8ec295172a2c0e48e5a9a3b199c00248db91b634724a3c9471f5e077c7c14ab7956e092a27bc7d51d2503f602384f6802703f4009408d9c7e02348c04ea59cd2447410b90bc9d43060451c907a9d2b1ef43e899f3002d3a4e458840491db1ef43e987d111d93a4623e96e69d0f021c0418e868dff5f9437f82e510393a2ead899a29d133a2473f82091ffd023e0478e7e9d13083473f4e8790da5d0a136d5e304d93a160268047208938fe0468e3e9cff40fc8a0820721f139f68a7910f04123632739d213221608248a64e7182fe06140c590569cdf13c4276923c9cd712fc015973291b711cc23891d6840308040fb88da840345041009010811b023454890cb040a430a734c20b0422434a732c1272e9261da72ec80b10220644b824afb88e62bea72dc47308e244ca046c1f703e643e200dc08d0035395651d8fe89ca70e14a438032981b078c7c641fd83fa3034c574e4f8e4e2004263944a98af1ddc62b4e4b83ce3e1a722c17f1c893926240961e9c8b062c8684187830e05ec8784e439076105271fd1290412437250acac1142938ee81390e103f64562717c7bb0f862072700c7c70bcd33be67781df216d112e2258e01169938b63fb87f9170538ae3b2876916892a0e0f681e71505104e40688070fad10462088b7517f2104c5cf4e278232190a136c26d06bd3896389952889cb13949134d5b9ab652c2711c17d21b10c0e3af809b06053886159835e9c3f113c22a8d069c2f1d2c1af4e138f024c02708c50d0cce64e2707c78131b2196a703d44125ad3816bd78b6a9c03110421f8b2a9bff436c8c685f9233137f63c098da9b4f10dccac4c3f87ca369a5aacb55187d347668e916a8dc31b84a114df985e600ca6f9cdf308ca118c8b14df3a2da11bc8b24df18fd2521a6f7c28732f537b6a7994269bcf143c49098f69bc347bc11e94649bbf1b1c3b192ca8757426c8fc83ab23552ae655c902095eb426489f81d11f8d07760ee907f1f5e074489441dd83ba41b40e58f8283bb07740e48f9a8c5f18bc57a91728a57005c29585251c0d3776887988d229d2bd63178af523a9373e860900503f6446a0fecdcf03fa07ec81e4dcfa1ee08047fe4dc7802e00ec00e8e77009205f409494129b83537c2f8873b12f220d26dbc04f00aa160a6d9d04f03ea453a1d7c7f9075d32ee21e8831262e32ea6d4c8210fea50dc9a34da787c602226d1c76526650d0e1a1834d0ebd35eec148d7b221e07ec8274a9b841e4062487c87330b90916122901b21aa081c8904245848a40240fd90c4848b07d40f98ff6836b09140da890f03fe2a6a6d0c51527dd361e6c38ec91d0608447594d9f82665402553cce515561e74553400f89c2003a6cec19734252d46a488b50988f06e46234c7585ae4bf2122c1a304892ab60c4898a8a0304bc28044918d02124251ac1792b151e2608a8c748e3316cc5564181830228d227dc4fb0f11103e3e3840e851f1cb4147451b8a361c626cbc785303936560bf9918801f041400749498872)) (q (ReplayFast.packedGroup 6 0x1ad431f86b90496148432e85f31936209c0dd8e210a8e14ec2a5824f017e0bd426196f9046a0fdcbc186211986015426492a50fa2227c13b8a7f062a18ac1428703141202240bb8e11124e01ac59f919a924f00dc01d90a080d7249c0358633123623cc55585971b8a61f2555cccb03be2aaa493d8952e6213b491f44c385ea02fc0dd81b910065f9caee947511ca36b401988a5139e4674c4984cf0986249c6b04e218212362c401867519aa1ae44a38e11884a10749c599f4814b1de4ab8835710065f9c6f180a5014e6604ae295450aa205a425c87e722f1383e16898949bc755c4452816b0389330e40193e51ae2330a64ec45d070622ec5df8ca31939249e22c8169046633444934dad900620646d68169114937160ef90ac967f077c859424b9b16092c08488030d7218fc35a8675167d370e1ee838d15152cfe59f81091b6e326cac288a9017a093a59fc10919aa283a545c43d0ff24e24aec43358e4e0cd2282c7df31bd0d16b5d95ea849704244018d8b0d7218fc33a8cd5141e14ec2a5824b19365614bea96f9048e01440b58345167e093c17a9297017a100c3cc983900650d16084824702d25f546f684b92f66093e06b938684971ae40848d8b100619d466a8a0f0a9614ec31f8249049e092c0b581692da6043404b965f01b20bc46d68a8b068a33442828e2e9b5b509c25c8e389b171a4c0844c41ac360564a88960f30d9249e17d942106b6494c49383c51881328e21b8ca295172a2c6f94d8985e6227a6b0c7030f3108de31d85b1100608dc0dd88b69937107464d4cfbabde57dc3104cdf89da539a66cc637123d33560ac81572a225672667d6b7255e12f2661c61f27ca188427c95a487cf01fc1f34cbb831e565a64fcd930bd1326e205842519a93226220805899070744858473186ce1cc224fc7e70e56127a394c729103919ee3a186f0839307247f3422b845619ea63cc2f3051252f25a8c5ad1c1d2c2658486810cfa3622584cd8f0d0e36ea55bd08f23e607848b5496592ca2adc0f281cf1f252ade89b81cb1f7d259688c916903b23e7a49fc93f12ca07840e7906492cb615484a493fa23645cc0ea90708efb60140e681e31f2519ee11385868a9b0ec46d64339888262ec95d893e80f310642a68109084a1a543be8ab70706500433d807912ca2c24220833892cb10642a68695021210943be8ab70cf601e421783390c53108463843399122265431483391a5e372464d8de50cfa259219cd2db12fa4af44a0891d084231f419c8c968ee7108464d46299a42374c6478cbb257618a203cc77d0d2a2adca0083830f26200403c8773161332e46548cbd0cfa10f48f04773888247845a8867d1a3e37246448b092f9d01e636888010e0a1df434a8ab728020e0c3f5882700f21dcc65c8cbd198a38446584773885e1e4c3b98b5080f320043c986d10d2a01e23b9cc791a5e372464d8d730ffe1dca63cc78f18f2526c4be88311692347a63ccc891a3a320a5a8c78f1b7a375c64787f725b62c26a4d897c8cf710642a68109084a1df433d40798b325a94a0496d3045a08e42668ee300f24ab42dd477d8d2a519447a91ef0efa116411182391dd62c24448899523de068ca32842f11ea4b6c4be8979123a4c0c5a88cb9198a330c65f867d0b5a636c3b187150976198cb208cb1196e16347714b5191222654a32842f25b62604426897d12822d448f781a311ea31e433e98dd03ce07bc81191611f5e0cc48b58477062e0f6caed4c799a3e37246e297a71b852c266998deb1bc637a466497f50ec63b5cbd34ab788b203ac96a8ab709611df6a3284590da21df255bd24905ae64fc55b477d8f262004c45869528ca47bc98981b9037608e43be87112f6a2c223bec2f50f262004c4583950dd2663caed96ad1de20f944a2978486730dcc152833706721c040658737095e3aa43d14109884a042420e8cfa82131094084841d19d9042620c854d084a5f743c086950212107467b8ccf2f9e25f44a0877d05f61164c0a999319b2142464f477d999e5f3c4be92bd087a33dc3c08695194218a41b982a5008231e43be833919e64b4439f8cf10a2a64ec66c41098f021b443c98801021210746678ca12f9e10f41b9897d293631e4c0693131ada33646cb873f193f64ec6784c85819612bccda41098f262004c45869502112c2626680328213060c22c80eb0962393c159810904952ad63ff82b6821306ec08484cd14d1221e04284d8906f0b7c02d462988721e2ca55454d8832337c6b084250a9a3734314867b8842327a314cd9b0a1e19ec2d68b0d33ea51946f091ef08b2088c11c81a3037206ec699865b0ffe2494491891d122620dc33a888703de079c0f6907f1f5e408c0a780bf1c4218a4c589966910f19d48cf8cef03c611cc238814f1fb647cc90580bf05c6221c71048379992366c6bb99451bd515369a9854d0d1e3b9c2108c888d1f1084642454da6a651946f091ef085e116411181a3037206ecc39883512f24c0c2a6850f30a65e7432d865d0cce16b46b38ad11b4a07bc0f381ed20fe3ebc0a780bf0c8e38822a6d35328ca10bcc39883512f24c0c8f781a31b162ad42d6883731b6196c3bc865d161214240f781e703da41fc7d7814f017e388435d868f0a99358666f8419084a376cad494651bc223d48f78459044606e4c398d9115be) (q (ReplayFast.packedGroup 6 0x205cb3182590b7a19d4b7f8d570a76136c26a85f3125615140409a1f007a0e8406493ad01160c146148c451d7e3b2cb1a8ea700d222bc1414c458312073474c4c29acc2005c2459677007630a475f8ecb1d76386c07f98949853598400b803b00ce3274a73886b1eaa3d14b728e308a7702ec3e887c50c3a01e4bde81b51d6a312c6198c45260e30a212cc6b5102e2ba4b3187d1116a1f1436886d50da65a0c33b86210a4201e4af393ad0a76136c2ac8a49050a0964708cebf02fe3982142c01d002e122cb3b803b30063d14a9682849493012c0248e668a771d5c3e984030e9a1d542c08aef2a96292214dc01709161f143a687550fa2589430e829b0b02019cb4a80792a9601b600b803b00da14ec7a2406d802e00ec036890d10ae171c72c97791ca12346cee8386916b234435687cb0d3e1a9435488ed116a311c707c1d93042383c15548b5802e122c5a987cb11da1f143de9665279a3d247a884ed116a57fc62091ef05dd22d6b7f8e33008e3b0c0c480672cca005c01d89771cae190c2e3811733ba215c78282d11169234634f88d095d359c478d8e8091a33844356801709161f2c35286a911da2d4c9e68ae91d850796b5788d083b307946fb8ec303b23a02708cdf50381383eafd80dc9beb1a4c20c4de395b22d526e7c06b04c50c0e18a83029b8b009403881529603324c76281db1d052bee57d8b009b5b0704aac92aa9af323b415541e59af23a740f28df49b5352bc1e04d37abca0f0230cc88502c1184630c86110e0934c6286946c946b541451a4c9f870a17aa641cfd71906452a63bcac1063e1d24968829898af373c62b9017040e434262bc1f503e63fca623d6111a6d109e213842b085a31da55ccab9188e34c24afce3f12be41dc0f58fa694ab13bc2768a54830f315c0c38e2322e117b61c285ec9083210464f4d9589a2284a0c0c02728460602511c88d0809286650c81bb00652826b5b8a5d097903465048a2320e645ec8be80d1030a337a11bc1b9046e5ada6c5c63d0c3d3586d0783fc9aa30bd4a2f4a0d941a088c0dd95dd07fa1f244524a0d8c3e0154506419f89da067a2f6c4a30fda17b268ac5b10a364c32681c1d5200533ee3c7833a941b56f45ad4539808a179a01cc03b007246b223fc53908fd0f2650683c921e533be85b81e91fb531d628d948a988f07940f08f6296b7188428d87d5114d2bb6af78c748a8f44ec0eb8fc28593200c160c5b10c45060674a85ed0f76026a084c1810a8d0346164915b05824552035c10901a201acb2295ef0d2624aa452c61f00aa2292463c557211a340cb52451b8f721efc310406b81a201ac084824f0bb2098412f86bf0d821a4c28d88c715da3544bc1451b8212200c35f86c10d26326c12788c705ea36dc28d8b5b0446311ca3a4cc381fe1584a9b48c78212200c64d824f05ea231c5add50f080608a4a9248c78446087c0dc81bb2bba187c4638cc2855342dc154924095db57ac1478a4e95bb155c28b8adc956f48d485585c7243129c685c92430b8e48923ccce6f09de490a2b1d7fd0ac607640ea8f768ac73e540f5906486af01246ca40d186ae158c03581090d261aec5758b4b2bde31d40588249048e187c3e188052da65bfc9f980d106b2532a2a2d5ef100631d226bc0171cae3b0c74e96571ea1130e2618d150cd2345a261c66f0cc634821abc1090d2629c42b186bb00d6042455f84c330c600941ab44c382121a4c2b186bb00d62afc71385992ec2026426b853702325fe40dc82f525ca130c11a845907ee187c3cc88c704ee15145ad8aed1c222ada5add9bf0cc636a2576caed06e6109465b4aed884a36d22a2c1090d2601ac7088cee8987158c0358abf2ff2389c2cc85450d76042434984c294e357bc495963e86af0d5c3498e2730c629c42cc85a1100a05acc554aeb95d62bb45ad4cd5a23a07548394a3989da1384916456380d60424349863f0d85152e2a58562802740848af90db22e6004c8b4454b8aba1584821454794723a840bf905489d7151c2a5923909d6485a665c79d0b2d327648c88550c5a012c02390288a8f13b42a34c79a99a4adc1ad4b05aede2c1263ad32919a9315e0c48e448c67045c1a691d080d701ac3198d8b021219dc25e88030b6233ecb5b892b02d205ac555824e967f13b442b4aab88fa0114b32828f2f52293c05c803294e302646f146338d7201ac6c581090cee24ac08495ef2d6e05ac50782371935151e27384ef244114ee29d804d008e410229dc85530062424ba696ef0ac24102142d731312a13a490e424b866a602a052c6e9256e4b4a035c1091b16200c33a8cd50d6a18fc35c824b0a4217cc0f8806b0ab252e4c0a8db70002029404c85471152378c36a82ff0736209caee9587046a08e4bc18621098a1efc12780bf18ae09dcbb78a09050a1ba4044872f14fe05dc29d863314e242a40ef919094e3600c8cb84e703be4272319c63323e20b0c8e64633858e0b448dc453b899214ec2a5c4e909e2487229dd7310c66245443f853b220e255c857453b9c1e29c2264c4ed0b264d8c9ad42778c5631d413b40a5821201ac35a8d8b1b6e605440186750c7e1ae412580a5046a08e4bc186212d4a1efcac495eb08ba06ec4548c79049d02966db8109100602940dd95dd11510296084880319aa029464e406b8212362c401867519aa) (ReplayFast.packedGroup 6 0x19c09682ab0cea57f2036c01709161d5c3e5874511da2d4c27482ef01725ab2033c7570fa6100c00e96630e8a019c1908b5480cf205c36886d5003a019caf380b30d3e598c01e801709161b3c369811700da16f433a814d2cca5bfc06186e11aae022c28384db0be630a406481891d763b1cd0e80c71c3503266ab80170d9e3d1476d8f551eae38c436c80c78ac22ef2036c8172cc6005c24587c50fa21b443698dc52d0619dcc7485430c42148428380db0461019eb318197002e122c3a687d10eae1d146ce8159022e060433a8321018d007626a801d0da21b5440b806d2bce0b2c0258745002e122c16f94b5060a019c3aa8551064e00f4064829b0a562ebc5be82a3077d03663e8801709164e9c33b828280db005c24587550e8a15443e893a7007a1f4c9428ad9003f005c36780d71c0a2fbc2478bb2803b005c24587c50fa21f2c36787450da21b543de881701b2052c16f8a85296a547c1f295e709aa380c52480170076007419380b310a221d41d0803d09161d343e9801f16a614ecb7f814303e263c4aea401f89aa380c524801700760074059885110ea0e843e8848b274e00f43e286d10da61a7c310806d0286148405f8285003e1564943414381761d34b7f95fd31e2048c651845d02863932036c7d10f8a188400e84d50fa61b4436994750cee148414285592df2136c036414b81b2205c19387d3250a026470180bb0fa2005c24593a7007a1f143aa86cf0da2052c17181172eea4b343218ac90a421a7c310825903824cb449b84111586674cb6d42599c061f443e28621003a13543e987cb0da21b543de947511ce25340db8d7104b202cc9ff806c82971f4c942875707ce5bd206cc8170eae1f4c20186bd0e9a1f443ab87d30d9e1b4436a951f2bce052c1af835d18c2036235ec7570fa6100c01e801709161b3c368928508222b0cb6d8715343a1c5c7ab447b926e3d347a0847b1c190efe01e801700764ac4970891b077e38222d0c7cb11da5a0c9e680b48a87228c708453b807a005c01d972925623afc761891b077d13a600b848b0eaa1f2c47698611591135600b84e709d23d120a5c14b01750efe2e0939282971174651814a864f5a54b4d4067807a005c03389871d7e3aec5038df6859700f400b8dfb1dde3bb45038e46853700f400b8f511e92395c5038e0a85074f3426b41e589ce281a0ecc43d1701052e01e80171e463934b2a8e8c819b0b841a840b5803a005c36886d31ea23b0c74e8edd1e2e39dc27482cb253a04a40f988851b8e5b2c2f9971b1e7d01a6a8f8ef6807b01a435f80cd00d2191c0cc803d0d620762034c0690d821f2c05a88ed019a00f470740b58d6a01a6066803d116a005c24587c50eaa1f443e587450aa201a447686c32d065e8c0ca8621279a01e405d82631ea2382c7ad8f491cee3a7408784e90922149c1058eb11c6501a635c80cd007a22d43e287d10eae1f4c3a287bd00d24bb430e8621029634a46ab9973103a598c17e832711422d52034c8b50176033436886d300f25ef40a58d291aae136c75a86d30da2355c26d8069016a30cc6c186851d8d052e01e81e4819b00f40668c470d7e00f40668c47116a1b0400b848b0eaa1d142aa87d1274e4f3405d8f511c16395c7ad8f49020a171c0c285271aba1a0433e84c8819b00f400b848b0eaa1d1435a8551019102d61298c32807b005c2458755007a191c32780b502a6009c066814b022a1af4564414b819a00f4323864f016a054c01388b503321b44369863f328e052c35d8b5c82973304b41874d0eaa5bfc061858b048e06d408c84950a963ba461940b58da21b4c01e863f328e191c45a801709161d5406682830296380c04c88150d7602ec03c8b5313522b24b7f93cd022e01a4b2980b485071afc01e414b8c8e005c24589770d762d4c9e640cd8d6200f205acb0918723b1c71b81fb1cf501a606684911c6d00f63e5803d00d257fcb328dc50cea23b2034c03d0132005c245875500d202d408a86c1159102d601e80690fa222d4701801d0f8a188400b803b0d9e1b4408486c31c4e266c03c85a12c623ad49e780b531320afc45e872f0296068205ac85d1d7d01a635c803d0a861f4400b848b274e22d43e28e030c421b4436987bd021202ec03c8069103a59dc064852104b202d493c80b305360a1406dc55909b502d63e287bd103a00f47018109116a1f4431086d10da602d426d85591aae08c48fd80db050909663e887c50c42005c024800b1c7a39d42e3996884634eb45248284816b005c24596770f8a1ef440e88b50fa24e9c05a829a8193005c24587d1274e19da034c8b5007a1f4400b848b274e205cb0a99dd2ea201a41df82e12d0901a670199dd0fa21f1431080790da21b4cb8d81c11d6a5d4405d87d3078251d4767842f19d6338c676833d199900f645a801709161f2c01e86b90d8223b45a987892dfe4f347198f491ea23a7472b8f5b041e158407f953709ce171c0c29382807b02ec3e888b50f8a005c3e58ae9007a330447686c32d0618844cd807932d23ad41188c1b1ea23a7473b84e90252176a01ecae9116a1ad401e80dd00d219d4b7f8d5732e614ea034c03d01ba6774afd86b515d222d43e2874d0eaa1f443e586d10da61ef4b418c411baa18848f7971b00f21604aa581b515dd00f635a8ae9116a005c24586d10da6)))) (q (q (ReplayFast.packedGroup 6 0xdaa0a4c1bb14821f543c08673064610f4c6f87df0fb6108c1fe823902925e1438986ef16e2141c47d4323970a19f45c14149885e1164145814906451b4e03c88ad32fe1b463c08673081a0012293ca410b6a16cc32587810ce613ac00288ad0376068c1c2884f17aa64dc4bc884501e2108c5b78b3d0a0f28f4bda44eb8c961e042068672800b2e645c88005172d0526cbc897c81bb19dc9d387cd0fd24f8c2de85270d3e193435e80dd2f560dec56d809f01f60524ad2883b0e26193435e864b0f022904bcf9965106a25f448e846f0785052600b8927102e39742758a3f0212002c28388570c6a0afc166891710ea38ecb8c83a102921b3e72a982481bb1fa49f1883b01b91af63558bdf0cfe2fa2355c6850d162f5206ec7e927c61934456845f01b919ce5f38bb3000a2f7206ec08d01ba3a946b781ff218519365908b1916522c7c595867d018d192e5fe8bb517be2fa49ee86338fbe1f6c5bc8bf128fe16862118b468a8710ec92e45278cee4e9c2a1869f0fd24f8c2a884251aee376c6e68253034e19fc8c591952252149c56d8fae8aa3109463345438cee4e9c34f87810fd24f8c212852b0a76077456d89468a771a1446e452b98a6312c68e8c2c8a0f141cc15820303fe3fea283d48323350fb6129868b07d913e621b8b7a89d32ddc6e18b8c89b70f7454544d7a5ba513c4ed44d597ea66ec5f7428394ca06d4b348a93152a2a9a0eec28303b9123e00b83952b6a1c1a1aec01706b911fe58e8b2916562c543ee996531bd11ee95f80f088c7023406e8ea51522430a208c3a510b10efe9749856841b283cb7f8200840b08147524201877e080410882050432400a100c3bf040244a41069022877f0efc2088a9b223910460fc8203200d0efe100918086bb4f8418d863286732c4c20f8b28864f51fc5aa43238f1e4b6c41889da861f35bc21b8b1685f34b6c98b87f917110bbec7580f10fba2daa165c7810f1a2f02158c42530210aae1d88bd285371e9c237979e85075bfc14181b4850b265496d428382e661bc0ba406d89ce01b213ec4ef199509762cc88c684b319f45a8405d8ef20172118c78f067106061738e8682b3068c744414b887252aa0a1cdb7121d03e639c867281cb16343cc40dd83f239a200dc0f90035036e2d98df0816305f4058408b8f0a022a04ec09d08fd03663ca82f881931e5415840c78cca4b7c4a587a90a1a1ebcc63865281770c7c18740b98fd2192a05ac7ff119502ce07f883881630b14539408b88664b0a036c527020a5c44483859680d3089ca57404395de00f6594801d881a2c5a00bc0b100864bb402a8051003a00f400b848b0f9626ec75a86a10d562d4c47680688087010c360801c808702c402180b3002e122c5a987cb11da037400e803d279a3c5c03684631a460b9479284f92cd2675c4da86ad011501b678b846f1e09010e3e580b311da205c00e801709162d4c0cd803d0d9e1b4403688812fde010caa693cd11ce3d7c00f96190e2a123c5d7406d802e122c5a9803d00d902ce35c801d803a02c601e8017091618fc32386b10d761a945a989a901174f3449b8f5a80d3005c367806880db010c9e696528087005c3678bcf17da123c5d8401f97de10345cd401d8f960074021808b01ba1d0435a808311da0aac04580dd003a1ad43548043007a1f4c3a083a50f9623b43aa82e104fa005c24587570e8a01b41918555003d022e00e808b032e010c3e586b51af1022e3e8801709164e9c021801d007a1d543a286b50d52205c0368555279a3d447af864d1cad01b67018e27016216644cd89371d6a226c7ad4043803a00f4021806d01ba1aa435a87cb11da1d0417085a12d06166405880b504ba3ad444d406d80860074b3187570fa601b42018de280db598c0cb87570f961d1408c86b511da05640a98dc51baa0f8c01388bd2d5901a64e289b7091e26b2021c01d0d6a135c3e886a9002e122c9d3803d0e8a1b4406c89852b8e5d8412e8d25126e4eec44d401d8fa61b3c368801d01ba57eccee961500d2010c09695ff10de022c949835105c25bdc3978d29136a135401e80170fa21f2c15585bd11da1a7c933847a808701a400e80dd002e122c3e887d3274e4a84b13804315b22bf477b404381ba1f4c95096271d9e02eccee8713007a026400b848b0eaa1d5c36786d116e22dcc5bb8b752dea2dac56487e10f0e0d9c0214069803a03743e980b306a20b8436a86cf331a1d5c3a2803d2bf66774b0a806d00d20c9446886d10e5e5bdc3a687550fa21f2c05c88ed029a1a7c437888b24ce1604b3480e52bca24dc0468eb5163d02e600b848b0eaa1d142a88677279a3b0c2388f1680d31f4c1a886cf0daa01a2059c06d003a0374afd96270166007406e806d33ba57ec3e287cb0f7a31042749a1102a101b63ab87d30806007405d80dd33ba00f400b848b0fa24e9c950962714223b3c56c806d0fa64a843ab8403002e122c3aa86cf0da2289c56496db158610445b58b7708ce19743f0805880db02f406c406799c2579200ec01d2cc6065c3ab87d30f96019c56c80b911da0aac03640b9803a598c0338ad909aa00f400b803b0da21b5440b869f2bce4eb405c8d29304203ec06496610b7a215c2a18051295e23945aa40b995b21d5c3e9806c81672b643ab87d3252601b62018b5480cf0074b31819700da) (q (ReplayFast.packedGroup 6 0x2e62125d101272a2ab211bcbfd081a2e8a068c01701a2209c00f85e10ba6178c06e865d046e1a7c1a784bd100624ac27980450e0a04dc0ad81690daa092cad3897307e22244274424b999e282474983e710da12e433d824a87e3005c40188b706021c149ef8aab01ad0d3e1a783fb069e209c1f8841f091e2db433e8b6e87e3209c20f848f16ce2dd40638b6e869f4fac5ef8bfd176a2fa45c787710a1a0d3c1f88936869f209c22593dc846f005c00f85e10ba6034441385e301ba197434f8237097a200c49580450c261c1409b942f1d260e6cc4988b7199e21cc37283010f220d3c2308201067108de11b83fb0d5611ec5f28bb10a0e2f6a11bc6ab046d11ee20f95130a562dba11bcbdf17fa2ed45f48b2b171e4eac49188cd29d22de48f785a081a3007c2e985e301ba197411b80d0864710f45c64237834608dc23d832307f72fe43c086728647209c1fd8323087a13ac5f298df0fbe123c5b744eb887a19f45d48bdb0a1a5f3cc6f89790f565fda1fdc82709d62f543fb848f07f513ae6d1897509d511ee4138bdf17fa2ed45f485ad06d6112e3ef848f16f10fee1fd8be516de11ec4a543fb9b46495c5ba40d18d3e007c06e80d085bb2c943428be281a3005c97f97ab104e17842e985e30b7a1b442f984bd100624ac02287ef0fae04e4c92942f1d260fec1fb81bf010620746678001014e027c15c86eb05ba1b94924879108960ce406884731ac91b462f185bd0d564c7408486d10e726594908909b242643e43c4c4ed0c6a4e548bb473997be2cac9918b8e8da3005c35585d30346209c2f1865d085e0fdc9ed95b5091e1fcc40095230daa236c0db85830da2527ccde46d58caa2ff2355c6bd0d562caa368cbfd17ce0eee5ee8bc3171a16b41d742ddaefe258c3bb9818841b0b74beb40dd8cee005c34f801f0bc6174c06e806b00f212f440180450e0a2d54a568293102e0eea06ec0dd15de007c2e985e301ba209c24782b083bb1a4c03c40dd803e037434f87890419037633b8017003e109434f882704a607c432e85bd0bc6174c2f080dd0be612f4401892b008a184c09b9925073622dca1780830602650c74982b914123a44372800110e60d3c3c897db08c253cc06840dd83e214ec0ee931d01ba1b4486e86d531fe348229dc53b0e7108360f881c103e2117c10647999bb219fc6e540dda8524c7406e47898bc619da3c2c1a7309635223abcbbb170a1e34aec46ab8d562c7c33e8b208eab6324aec8ca88e9b577450c4745abb230723a0c4252b711ce66e6867f1bb51c96625867d18a51c5e6c1868b18691bbe2058c228da7053c0d04633881a2e72293d1ef19e113560ae931d21b90fb64099994864f069c4d1401f802e19dc00f832707da2f945d88bf909aa2fec2838bdb0b625adc40185450e0a10345cf45078cfa4b7c275c935171513565fc869517824c1c5fd43ed802e0c9c03580790b62200c38284250816354a193c7e9064e4f8c1f68be517622fe45938bdb0cfe4eac425897f26622fea1f6c7e9064e4f8c32e83ed084a375c6318dc91ae614ec0d387f70a1a110ca3643ed884a37aa193c5d5064e2f945d88bf9164e2fec342869f260e4b7c5e0934726622fccad38bda864f0c9c34f864c864f1974bde869f2852037606e87f9064e10946318d730a7611540d38d30864f31441f68dba81bb37646328dcb0cfe18ca00fc0170cee1fa432e80dd0baa149c1938a4109d61a4c25e8545100624ac257870502b6141c3c0801f171a4de45d097cf071e10244be8a8b168a24741ed947f3286135438995a7184e590200fc01f12ce493432597cf260a2e12325c40d0da5007ea348b5528fe007a2a8c40d1721141e00b85d50a8a200c382997e89d7175432e869f0a0e1e0433984eb170a10f4c6f841f08461f6c2a844eb8f0219cc27583230cfa10f4c6f841f08461f6c5b68b3b28fe2f5a275c7810ce62904275884f018e00140d1841f08462d9c8f78b348a0f29049f58bdf17fa2ed45f4864b0b5a143449b8507034657945c7853307e325cc14583f10cab107c5bc43f1802e1c148f78801168e25245fb43278cee03742ea85270cba01ac03c86931256056c1f88655084a102c3f485d51006053c0a484bd095e341c6a497cf0d0225f469e89412b4e2e744aa83271b091b4e3c084af0d2625bc4b38941249a5f3c68095a7173a1fd498b8701085e328c14f8725265919562ea80790fd2200c369806a87e312f425787e9100601ac0a781490dde0fc421284bb881635221f8c781084a4de441a897d12f625e44818941119a4c0c46c83f10352195c32a873f32a50fc669a8d0707e212ec3fc8d3d0f6a0f5cad383db173a3abcca146ef8fd2200c369c14f029265fa293c67701ba1a7c293864da95e24aa293c65d0a4e193435e864b09d61e0433980050886656420f842312f22114a34852b0aa32dbc59e947f17c114ae0638da316ce068ca8945278d3e1974bde85270aa21e04212852a8a4f149c36984250a751b4e36986d9884a376a369c67f084a3732293c6d30daa109469098ff0a4d1b563c081a731b6368c6b38d1f08861434c9546d3884a1b466e68d330c670574293c25321b9052600b88270e0a506a06ec6770fd24f8c06e8079274e16d42d985a70cba1a7c29389370da6068c28386d1116206ec0a483848a0f2ff45da8be90c66) (ReplayFast.packedGroup 6 0x5cb6e4139802e04e21dbc017076d135600b86128977005c5ab4137802e04da225c0172b290eee00b959a875f005ca814337802e532a187c0172a8d0bbe00b92b485db005c95642cb802e4a02156c01725c90a2e00b928e8507005c3af41d9802e1f5a068c45909624b54a3299d881931d94b204059a95e2822002c00501a201645f3865d17d20d3c0648967249a07645908283051660543ab428390622e120ecc44328ae4c5c9988bbb17c652e45ea40c9884651a459e8be1083e23d45b7405981a2001433a865d00b22ff45e880c9174210dc0ec8bc30d024e7c932995a83b32ff42d598c5165260545af878f05da15641dd84370a422fe41b981d90cfa2f74a5b8bf50fea4c5c156897c83b30dcc3c785ab106a25f44bc92bd123a4c0cbaf94c90ca61cd4c078ecd314d032633a8bd117fa197434f85ab01922f0c1d78b8c81932fe43c080c90d0a19f45948bdd302a52dc293828b171a2fd44be837308821fe419b40c98ab22fe42d58521019252dc5fa87f5268e51444be8979129e4af498194c90ca61cfc39a81d905160dccc538441301e0b2c14141d9802e145441381d88597110c9a3897d0fea1e041b982ad866e2e32064c55917f21e042908bdd0fee50e4c6b98db28a21cfc39a897d129e4af40648b29302a0a2c1b998a70882603c141cecd19f5032600b8bf917ba635c4bd89130fee51444a7878131b6068c4be8443055a20043c9931328122d14257830b29361814389828b02b60324141808c855b005c5ee87f728a2253c28a882717ea0ab45fa844317ba635c4bc930312fa4af43fb9451129e1e04a1c87350e7e636c1b98041301e4b2436d8bef0e261be48c787e72a350ab614581d9ab261e445a287752bae2fba02cc0d1000a197422581d9055a1a7c02c82cb05de1a0412542efa8b664bc3fc84f880b362fc3ee82ef0d0a11fca5b8059302a18cc2068b9f19122d3202cc30f05ba0164593447f881a2e5a177d8bf0be2516c4bc87f505de52dc5ce8da717e50bbe5ed8da7172d0ab600280d10896076433a865d0d3e1f74177847f0d022f041568b7e88ff516c3fc8b7f33862e2a177d8bf0fba0bbc40194b709761a1423f98150516224422082f912f2211438e98eb28d2068c20f8bed11ae2dd223fc47f164d12eea2d87f90fea2e22177cbdb0f0263ac4b3924d2bb22e0a0ecc67503b210345ca41d98cea197434f84bb178e2f3c3b28781260a2edc40194b7179a1fd41778685163a60540ec8b8105164b741b9833712f90bbe25d8bc71b464d1c0d18979108a51a417788d7179512eea2987df0fb62dac5e5842311ea2ce2225c0d1000a19d415543f187b611da1ddc6950d260eea06ec1a91841034621284d50976109400284d501a2200c33a80dd18a601ac22595a881bb001426a84250cea03441f884e91b22200c22182530d1a1a7c8c0801703e2209c230841d084233c464787eb0e0a47bc3bc85b92f6264740df8517069a0372274c8032972374c6eb84e918a6149c035981512fa112c6908a5f0ba513a600b88270886108498b8c8f12fa564c48e8cbd0d4610746e888f519e1135621283f101a2001433a865d09d6135427489792606102c69f98c11a7913a69bc995b1b325f3c68944d589aa52e434884e912fa2bbcc0a93790a0e102c683450791221fe42058b9d1aa632b41b9833689d352e42749815112257649bc93171a5513a661188f918bd13560d3868509d2387c26a884b12fe24a4c9e8d3c89d7005c0688803084a0fc400286750cba13ac283897d12f24c0c29585a100d61c142d3844b0bc2344c03b8d168bc30ebc347444b802e1c141ca88270895168662198c1187514ae401852b00d660542d094010ba6108463e45d3a972224434887f9087a18a419b8421192d0cde4a092bd054a1c0464283368b43005c1ca882723de37bc0dd88a88a571074609803d0e81141e27580d1100610941f880050cba149c00b852b00d61c142d385a10a0e174c6898d2f0f1a1a0499288e3085e1104492946507f632a448e8c7d03761da464c889e8ba75f3c1d78d988b431fd43c393552bb2344a295cc630f021d12293d4b90a0e1fd43c38745302a1d52283cde52f9e34aa275c42507e2034400286750cba069c34284e909aa212c4bf94d528ae344a274c685034e200ca5c869109d225e44bf9303112e17bc2d386210886094c9ab44e98d0a4d1cca68de489ab6654a648d7e88f723d43a0444ba3de37bc0dd889e87f71fac1ca8a2287e3001433a842533e9037604c8a1481a301e400286750cba1a7c21299f501a236f462982530d16108464780dd03821e1489440dd9a42314c1298dbd083a135429340d180f203446e48c6304a6069cbaa8d2e81a301e40688c4b0dde37f40d1841d182647bc3a040d18f0214ec0d38dfd1b4a532493297c8807b005c41394652b261182002c0050ced007e220959e800b034400f85d30bc616f406e80050d3e12f449584af008a056ccbf803d17422fe43c0843708122d142748edf01e352b47128bf4807b197401e85510ee20d3c98280f12b4e092e2068b9281e31dc41a79305081a12bc5cf8b7b173a192c211843d2a5203c45998713295a2d9201ec1c1061e092c01e8685069d001606880dd0cba65fc1fd80dd01a265fc32e840d173e1e04002424b88be4504908909b2302092c909434f881a))) (q (ReplayFast.packedGroup 6 0x16260298425160509164a48907009e014412288c912690916464894d120e1a444a4824500a6013c02886a9149616246e28d2514b2157c1298d02929b241c33c805315962b1456a8ad1034e19a46d1494b9f1e081c7b64907920e2526038806f2e59241e0f8804f00a2241a4a3c213219524ee03292a0926b1a7c1c0492780a619a44fb49238f02323248bc763321520ee35d86a910750da688582072099080e5058a2906d2290a0ded30328e1054640c88da80f71a446db405393b201c403780250046013c028807313a2014c4c68263083e26740a8815f037a51944c9838906ee01ea0a8c05308be014c9e7892280a7277c02a80511382014c33c867d2f0626ea029c9d113be014c3d3844106e6245c0d189c10f021d9402a804f325e65644db897d12f2162448e930313761e8ca38858d0a1e65744d84053922e068c20689a7138227443b289df00e201bc02a8053004a013c03984b108b226c41ad86810a1e4c141c487b104b21974a3289b7137605441014917883e26742068917134d248e20f899d122f47bc2118992921f01540289782920f4f3c0da48c983e24f3a122c055009e014412247edaad2522c2f4861d0fda01123fec7fd1191152e2a599b6920b1a343418dda91f3609c54681ff03e644f2476c3691685239e1b987a6918b10843d3448d8a2a2312152c373054a529424648e58fd622e40ec48e38ef20bcc14142afb1964c542688ef3055e29dc0b493d891bb1344a2348c58ef20a0a39bc77905060bdc6c443af8ef20eba152c7fd06e64f1c15288c50e6e3b5246cd7a72fe21a8a46bc49b097523465c2866516f9230e3f288c2918f059c46348cb9812104a463c8c719362e82463cc9b083e10345b247858c3e146c2d898f928851d3607f81052006552c7c840a98886342204dc09b0151132e075869708b2060caee874d099629a2306c1b5295e1e1209bc1370c1a334a45bc50d04b11ee63dc8e00916b4e740b248af92765b545f48683178922a6095942e914701ac3d3489b8bee26f226fc04d0076137cb9443b38766179210fc133043e5202241c02b09062b22448c13930c5222e096822129fd220612482472cbe0d4c1ac830e838b04b404c975328ca0712439c2e710b121be437903b240a157c901486f90de40dc2ae903890df1584518475f8ebe480242fd209075242ca14ac18b0529217629692c727551f5e3eb867f185d086e342821a909f108420d80d716ed20f65c68bfd17ba2f0c41e8bf48f1718fcca147558bfe17d4886426ba4f209ac95c870a8dfb1e5c3ca92ae854b1e2c15286fc826f04dc42f42d785ae1d52350ca3512ad1a6e350869a907701449f448399f5e3e6c0fb8fc880b318ec40187e910721f2c09b8059285e624a41cc63b00a220e435c8004907352bc3dd4627ae26362c31348298ec61fd438a8d0b2b421b7a409c1ab0b561a14a6947fb88e240b23f7c46108011f7e6b387d7884a2ea23e9c0050d851f4611191ee8f97200c3f485b103b11f1614387448f4f1e9c5a645d5876617543394431946e10c23aac6e90ff5173e3aa85cf18c91ef63fb8b490cfa16b49b947998a1e0962384c1ef03ce608a115c7bd045610845a6422ba65608ac47d87c518de52e4636871518d61a443de8675169a097424587090f961e62384d32b045623ec3e28c6f297231b438a86750c6e172c3488599022a5b4c3e88c7332ba12bc634843d2a5108ae3e285990d2236dc33a86370b961c243de8515157602fc05e8b4d0fa201ac45c892b0bca1d3c11547d18f66098c0c78d148f8b1f4c3de87d1197a331465c8cc918161e045a682530f891f4e3de842516991f463de807916991f2e33488288f771eec3e685ea8f8b32a40d3926e8f7b102c3d3c40d16bd1e662cc8515157631c23c8c6370b9510c665184308a3f0bdc6fc42038b621a4c31b95690c3907d60fa82030a3e07e481085c5203d147e82785c52099080e80785c5201907d628f81f5040645342e2914e8a3f147c10791270b8a44923c2c78520fe3f8c10790608f0b1e147f481f520d91e1610181f91fc11dc695785992e25005607f855f00291d7e2fc85f724050c9e62a8ba3064e352a34dc69b0009173e2e787988eab173c3aa8c488eaf2fec5ed8bcf317e2f923aac68b0cfa31422e7c6850d1636ea231c6b100090816a2a85ce811b023410284628e2f04e40df4491989a1c5c62684910cfa1a14619462590e6658c01941438b720acc0a14431995610c465743df85d21d4c3ae86252ebd0e7e1ef82c7073d1d16401889f0a551cfe3c0992e8e7319fca0f821a8e6b17bc230471789221c5a382d3b306b218a2380d9b317c51bbe089940c800b1ad400246eb8d0a18463408c3a802f005c30846e5802e32ea36dc0171a8d1b4600b8abc8d1f005c72e4413802e104a33dc0171bdd19ce00b95b48607005c1814343802e0d0a329c01723a1192e00b9596862b005c18a4633802e273a0b7c01702dd18a600b89048c27005c4d9405f802e017a19fc017067d15a600b85688853005c214456f802e15ba2fec0171b2517c600b97228bdf005c3c84313802e0c4a207c017081d019600b80648bcb005c2fe45e3802e64922f0c0172625174e00b976c8b43005cac9456d802e17921dcc017077114ae00b87048137005c04d4527802e15b2283c0172e0513ae00b96ec89d3) (q (ReplayFast.packedGroup 6 0x68c2a1847107b22a2c14f87b50c0a1a241758ec917850bae1ec84230df22fd20a5c377116a1c4c175814b0672110c19d8715262e2604426878112fa247496c858d08462f0c5f787e70f160f6c23b82510d221ac219dc8b50e260bac19d414b916a1c4c175833b0d26132c4be891d1282102445a87150f024b642c692bd05d6149420d814b0f4e17945c9980716d11796075932d3146160cbc28759095e5fa414f84b117362d94324849b0bc91c3e21e852489970bacbe7870f0f4e213c21b8b7f09962dea427c2eb116a1c4c98b833b88460cea387c781116a1c4c17584412f9e0be4a6b8b7e86772f0ca6b8bf485d7213c3d389450672110418283830f02208434982eb12fa1c3a175c2eb0ed20ddc95e891d06764b642ad85611e0e4d024a2d45725765262427c9450672515c4bc8949104e4c0c18288030846213c3f583950bca01d45e8962117cd25164a28949860a2d524a2c4592f8224d6182884e92232e0cc6b8b84916b1da41bb83c3129e4934387d7cf0a4b108c5c644d7929e49343d398c90fee24d20f5c4ed0bee22d20dcc5c503d645da032c1291221010623f9465085e01044be84d68083247449c847f11ea2f5c3b19465085e1e045c1804117ba1f6cc6f806501921e84bdc86dd06ce09e4292927f0fbd019647a8bd70fb647bc0d188270fd61c545ec879510025edc29581390b4e22ac3ef836b17a9010623f88f517ae1d8c8f782f528ca0e5441387a708c2603c02098a71ac2088c0dc81bb0e262f642c688010a561c3c0288287276e01943e9470f8a561c3c305447f88fe2f7249ad7cf1705249e1a3980a8cab16c44018bfd081a2e8c295865484bb1a5412e490f8b621e14af787ec8d6f1adc0024907884a5f72472d7b1053121466dc8ce908562f4a0b1c16310a1235e348863f2b4d22f62da839d03b122e6400852a91670d34230428385f6060c22c87951932014c14145ef8a2a17ba458c3f500dd22b65b28b9711ae2e523fdc6472a21089605e82248d6b329c4cc813f0c191ace4d7933d19a90bce179982c8a631fec80a431194e22adc3ce97d0860f1d9c298932f060e0c4234fc69f1abd1ac631f87d28d3f10945d34649895e5c4c6a189548c8b2f242128daa8aab13b4278922a85df1d4c3a5811305dd0ce65938b29003a259c92683391655064e359846282df064c0b745098d3e1ad435c86b10fa50ce6be78b14803b22e445e801d06722c6447a8b230fb6501c5904339965622b44598b2308460ce40218b0f104e1de417a8509163614542f79153164e1e9c0208b248a132c8c3b587db0cba22c4413839523de1fac59188c904f20a3428487cb163d14260d1877916564bc4343897d12f224e498186e3091619142aa850928e22c82322c0bf15b6179c3228649009d232617a91ef276e26fcae248b3916622f62118b0e916722cc45cc41f162522ce456925b11632c743308b20915b108ca348339161e2c8c47a80429157014c19b415585da0552011c02311c91cde01187368997008c26547d380461f4a34dc0230d35147e011851e8c4b008c312474580461d123e2c0230f890016011800488c7008c23143fb80460fea2f6c0230bd9229e0118c9e866b008c19a48a180462b7244fc02316b50176011805c911b008c4ae44f7804613da43dc0231ca51b8601186e09077008c61f482d8046334218ec02306391fc60118b10865b008c1964739804629a2319c0230c651a8e01189448957008c255469d804630da2c4c0230fe1128601184a08933008c24c4517804622f2243c02311710e1601196d0848b008c4164225804622ca101c0231161030601188ac8113008c99b407b804622aa03ac023114d01ce01188a080e3008c44f406f8046223202bc023090d0156011887a80a7008c28b405180460e12019c0230065013e0118088804b04e46d64023809e015401180570b060144012805300e201bc03980750b1201e44f68a03140a080cce189f680af0094038806f00e601d402b8a0503ba014a02bc05303ba19e40288023004a014c02a804f13fe27c43c087f700ae27b44fb807b13de20bc68e897d13d624744b58af3265627ec4f186a313f101ee012805113e227dcc5f8a0280af0894028c02500aa014412289ff00ae030430f4057848a4f3c012807100e601bc03a8245140a014c31b8dc500f61a9435886bf00ae266203dc02300f50916349890e81830094501876500e201bc03980750d2228144fb89ed124e4c12011c0c1004a280c101802300e201cc0378075140a1e0402989f7338627b42cc89eb1a3a20ec4f84203804a249a011c02500a627fc0ee802513fe008c36097e68047008c9e780c180a620ec03c40238d82008c01280c113d2103450140c180a6013c02881dd048d008e101804f00a2091c012802313ca10740294023809e0144123802513fe014c037802300e647bc06089e107120ddc35a89648407014c037802300e6091403584591bc20e1c06082030d3a2592122c42f004a01c4037807300ea281401289ff0f0219e42c6805332b225f448e92d913c247bc4f2842b1405009648386a5120e1a7c122894900a601540288025161a094c6ff866915c900962c48907048a252433c81f100a601540128023009e01443c087f7105e25fc44b81bf02be10bc464893515be069c39c4935884a014a464c25300a5) (ReplayFast.packedGroup 6 0xf4c2b1819b00f217cc2a7886d09ba18f42ed8c828a9f3ecc0e890888523051c14886ad13050a460a3810f0bca177423c82910d82307a23cd05d03a23e32148c14704c606742968c8283d717940f581d71f0107ae0a385dd0bca074435f8c831f1a11e40f581f1045e01ac4c183a10bee1a842de85c71f9613ccb89847d2bd61dd43f586c1111a1464b5d8291090e0f020f5c5e503a2051c2ee8f8d08f2043c35f8c83030a5f8c35686c11306307c10581eb0b7a171c7e5854f2e2511e62f281d11f9e051c35f8c8302b65e64442888911e2243423c822f0c3e01e223ccc8303a23f3c2fc815b09c606140a397e30d5a1b0431689830c3e307c2de85c704161574b868fcb186611e42ba84a48bcb41ac0f48f988bbb043c11399ec8acf2064361456587ce098a234cfbf1f8e11a47e1454f9b42153a29cc0ff2d650056270801480cb082c0324495892a0ce2296c20b1135058e1bc837702c5149631f8cd28a470ed4a1e450b87320d4218cc3190dce663227dc185006e13b4afa44f994f224b213ac27509f5135e2d887ec89971b34365941483ef07dc19c408985ca022220dd09b20da082482f4409945e41ca1f0c1ed2ec90efe73f8307860e083c1058ff4860f401c10a90c28583200c2d885d90a5657ba141c7e9104e200c2d887cb0c761764a2188bd0a560524af79423094612740418d950e5e624a125c82d05e21de452b8321017e0a34027405980b2092c06582c100b20a0c290897926062114b7493cd31822f9a160c05905062f449838bc88497092c141876717fa2f4c97796e9077e19ac2118bf112de1c4c5a388fd2b6628b202cc50905822ff432387e90506142c3c1824b07c201640f884092886179c5ef8be9126e169c33293ab1eb20c1a204cbfd091610245ef8be9126e2172204c6470a42200c2d8890f07e714accbf405987c20b045fe824b0a420fcc204880300b24ca2204c48b06722f7c5f4852d258e61aa1f9c3e10c8e0ce41608bfd0fd20a0c125944317be24dc5f4986b0cca2494c3e84731a710f8633c82c117fa0a0c285878304961aa432a8bdf07c207c45f48665275616b47a38307924a240c48e83070acd0f8616086550d310f1e295845e8583191c3f4828304960f1c40183f30a1217641608693019625f41f094af06750fce33c850905830f1c25e852104960a0c285876705824c1c32387e92886243c52e8045295a0be2160c2c10d022f9a160c8030c8e1fa43c183f312fa240c48e85652c8212bc38984bd0582650c34d8693115217621f9d757105d0f8640186470fd2142c3c18767120624741f985652c821d3c2578713097a0b04ca186930ad10f1e141824b126e0f845ee92f1336625f45fa891d10020fcc3ca83c687c30a0c983824b07c220043808bd487c34c1c5ea930725e266cc4be8be3123a032438987830a16240c2b284af28960f1eca287a6877f1d9c1df96e886c32f4c1188b388677510c95782c086471abc35b42f9967a08c45f4428397860a0c31f8bc505f2092c29082310196107c59b897d12f22da448e88450fd60324b748713176e52b42d884bd0a1214e2141cbc50f020a0c5dc42eb85d6253a17cc6791776031c5e2424b8b1e092c5e242eba49a032a125c58f184a092c20f8b688497163c61282eb1772200c0658979108a5ba45db85b10a56092a175c58f0f020a0e13f8bba8117259c422924d0115032ebe780cb16f610345c640cb84625f3c59880cb0f4e0a0c5bf945706721164a328b63083e2e32141d7cf04622cc43c0828305f210bca328b63055f107c191428381961e9cbe789110f0212ac17540cbaf9e24441188b310f0211041b9996105f219e40658b7f11ba1e4ca6b84d10bc22e1c38984bd16fa61a45c040cbb2c25f3c3408b8481175f3c4a8828301161e9cc5387651719022ebe7808b122208c459882f50506254447f8781055e1fd45c480cb05d70ce4be48b8481971e0422c84ab170a2dfc28786810aca159c25780cb2b9e0d843898730855f209c3c092db105e65945c2868116fe168496a836714821e8a045c2af06762304be7878109f20bacbe48339078e2dec98a84ab053e022c3d342838f020a0c1f0847f0fee635c49892da87c31634be78781055e13e441a83c70cf2516431f84d10a3a569c30f858300e2563c35843c78f020be2157d7cf05d60abcbe7868116fd0abe27c995885070a0c3c083392f920baa141d7cf0f020bac5a48b830b1a5f3c1758951127a0a0cc6493550f4e2dfc25580eb09622e24ca78d4c850708c4be78b310b1a0bac41387810fe61fd45c482af16fe656c2c7844116fa1e9c3bc8b8d0eca0a0a157c69709a212acbdf82ae85d75f3c5c242318846052c003c00717b902c640583b8800f1024175814b116a1e0426587a709ae4b645f3878108821fdcc64897d257a4d2c07f88bf000e25ec48984ef12f208c4163804b06ee19f42d6841b0a4611dc9a892b111a6246c1f080b110920f1c30197452eee1b1c3534523ae5206240bd933489971fdc3b4837717ce132c33e89228997177417d82eb067211643c08b8d17ce100421e81a30f6e0964291850f176660545e1440982962384926833baf9e2442175c14b05d6108c5ee42eb8846110c3c0999d0a4a10240ae841b12fe225c4bd8913119a1da41bb87f70d16248c0f888b50e262ddc5d0849b28de))))) (q (q (q (ReplayFast.packedGroup 6 0x1094355428385060bdc342868b190d0bde648867f19150a0e6038c010cfa2ffa10ed8ed013e5eac09688a681832d1c17b8b4301821a14340867d06722cdc59d9815265652e41c887a681830304a02871326564fdc59b8b411286504459d40c1968a23ec3638b431c560bdc060850f16aa0a0c3d380cb043a25f4174863087232cc45a08bad138d0a0e17b850f16860bec10ec827083e05241ca87cb0a022cea060c8fb168a1f6c3638b43131e264417b88230cea2cdc251897912fe4c0c44b8b5505062cec2d687f712b20e2c060832b05f65084c0a8403085e2cc419c81a307260e442a1815d28e2144412b821d0a26536a060c67511f62d143ed8b4305ee128c4bc8b5505062cec3fb86c7104616b44ac838b12fa25040608b41175a2bda060c7a70cea0a0c59d882705ee2d0c2518979260625f43f48e2b10021e4c0ec8455018211040d18c4f1b2d128ec6b9347167652e45a0400788462ff40038bf886771c5468542f785f22f92160c7e910060b0419d414d84622cf2028c7eb1d6e1de43f5945d00a20bdc28f814d114d01463bc945d06420c9414680bd017e01442c441498cb2022e5bb84f316f22dbc0458b690d022dd43b299c30f6219745b586470fd213a43e487d5123e26e45b18149032e122c25187f931262dc49aa87130fb64f2a274cb6f16ea2de40458b690d021d943d88b6b09d21e9c17d88270a1e1f2c5b68501a9da0962279c08b16ce01645ba44e996de022c5b48b7916ee13a4ce18b7489d32ddc5b7866116d619945b3865d16f2022c5b486810a1e1104cad897d12f224749818b752ec61c4ca028b710e2a191c3f48b7310020bb440e9423082a169ccaa80c086eb551405e805481af134431f978c811714245bb837516ca2dd45bc8b6f104213a404586650cc22d9c5b5859926562dc436384f316da1fdc2d698d712f6256c1c580d709160974550855708062b6c4df93a681af2de45ba8b6f09e62db4c6b897d127213a4045866116d619945b3932b16e20dd45b295ad16e61e4c2f080d689e72dbc274808b0cc22dac3328b6706ea0a0c5b244e986ea2d945ba8b790f022dbc3ee87db16d62dc49958b67018e09fc33c8b6d09770b04495408b96ea2de404598ea86eb10345bb436f86de0dd4958448f976601645fc44838e225eb438644558f4e239c476444f9bae62243224447889e204a218c8030c4d0f860ad875e873f10f41cf43b7904e123a1dac3e126750d4e0348c16868b1efc1db409b8ba6026a16ac7cd0e6d09ae16a826a856301ac158427d821609f2194c40f0da1060603f81808607138c2aa42ef8eb60bba176c82711790b6e119940a85a7535c98a82db09a218fc3c9858b06aa0ad4402938d00fa5afa161c18503a661da13bc7811201090e3dd884083d7045c13b413dabf23aaa091c12308aa111c66b4123981e112460a410db1e2517c1af40dd80d23a7c58086ad0d8238d47ae820f0eb21d3c41385871e96158406e8c34820f4de4cfa4023890e008c25d867b00e1025e23e848280d301a4b6981072a1e025c2258e9f1e4e0c9c2218aee812f01a4b6981072a1e090c09181eb021a025c2188f26821b01a409181eb2cbe1774121857d00f21afc30f4097adfe597c28a85dd2da601ac3f5950f0ef2025c08688e30606166412f95c7281201e45278625027a142c0a6834482472c0409141eb858601a4b7f82432da61774169875903d50b4e2ee96d32dfe1de4035822f0fd622ac09e82ed100601e209ec06b073204f42dc80788587090c03496d32dfe1d3c3a8812309d207ae12f806b0ef2092c94c8d8b00f1048e121812300d601a4b6981072a1e45fc5a581eb0491090e03481072da6543c6fa412380d601a4b6981072a1e09446498b4b024607ac6fa8248845f51741a497b483d71facb69810d2dfe57940c69683076e07ac125843083d7021c31c85888247073489f410780d25b4c091806b23de117403496ff020e048c11696d300d61de41a5835306422d2c1da81cd15fd048e944844a820f01a474f844b045a449c11f90c902f6012412196d300d647bc0f896ff08ba14cc92f83551a36220489b8107225e5ed48a188a1228e0b0c091973b00f22214194406995d613cc0f582d300d601e4280913700d208b489f843123de0e0a034ce9f00d208bc3f580eb0a8e200c1dd45478c6e1e12280c2d309e608b4232913e89e707ac67c8aea88f30d249b242d385a62baa234c4910d3232921e9c5770c520bbc29342d385a607ac0878195119d0b5e3e187cd0c410b4e0f58aeb021e06546e783d305a611a41a482d687a707ac5758195021e0b4c280886d0bba4a3435f83ff09ba0a440f8841907960f2609485f30bb50b4e0f583d315d6043ca518069052204a4169928d0d821afc0f88419079617cc40b8e6f0bb50b4e0f583d315d601a4a51810f07921afc169847888d3075c2344479832a1ab430f841904c50f260f881a7034a1ab4a578d0507923632169c54707a607ac5758195021e0e8427996f715f20b4c2ee8291025228ac46a8479238d13ce0f58aeb032a043c1e987eb06a2142cae087d52b0601a49a785e7090e13cc131822f01ce18842694479879243dc1e691f687a72bac0f58195021e373a1dbc7c70b620eda1e5c1d71fad0a460eb8f8c83d717940a3810f0bba07ac23c8129052207c41168af50796) (q (ReplayFast.packedGroup 6 0x20c3568f831fb6260c7ec8fc51eda3f242e296691f820b3c08596de842b1ae40c78195033a05dc7b78f8b1f1a54bc2e2887d121a1b044c58f88840b3e340ea8f6e838b0c1c10b821904223faa0c9c7850921054680782152191050603597e32e7e0e14bf786ad0187093c0098c9a817b081425640a58e86385a03dd5dd18ed017e1d483ad235100fe35f82f5014a00fc1148a0d045a017c8f7806b08061f0400988270f920b2c08a807b0ef2022c19080bd018624dccda825f2dee624a061c7c10faa4c3442f80c30d72151a061c41f17a22e342e283dd212d01ee17a805f23de100c3e08013104e1f24165807b0d72247a03dc2f5014a00fc1148a0d045a017c8f7806b08060e743e487c12b0a004c08a882702821b0449b80c3160a5e14cae802b017a01ecb8d881c8283029402f91ef05ea100c3e08013104e1f24165806b0a12097c04593cd216e151c1d684b9236504361d88850817b066c25c40a58d720bd402f84030faa1f241ce948100260454131819d0c425f8cb9f8827089600fc3e091ef05965614217891f014a0a64bd98e390ef200ac25693cd0d822c1426980bc814b0bd402f84030f82004c41391ef0f920b2c08a8263033a247c3ea839d29021884bf1803f2b0a1ddc19086c10eee112c21780a501864f34329802b256e12940a084610e7202f62a5849105520362052c0bd0931017e01f8013022a59341118263033a1184b8a88270be20bd4b7a8d19137e1c1c35c805f0d82423437e861f0ef217bc04c97ab046a12442f680a5241621bc69240a588de423c8f981ed09bd017e08a8263033a043411a8e9324f100fea3a87d50f82004ca879715038a00fc35f930c807f004ca8788270be2045417a96f518f2519404c9475073a06fc03587a72bba00cc052821f00d61f2408a82ab0d7e1ae436088a5065e025ccae8d25126e11049ea401380260bd452b87491582209c182803f02a218fc323864f00f219dc40788090d7e1aec3258819104e4f3449b805f09d2161c3178aff15f658f411c8e5a82a3004c40c82b6807f004c35f801302a20bd4aef8a57002618fc32384f30946173cc5486bf0326206440a86bb007e2a5c2cd879d15ad0ade35f88da80270adc17a95df063e09bc1fe83790806088c0d1842f0026295c3a48ac1104e24bc67a97e3021e161c40b86730a12169c97f84a70bd24f341de833d15ce42dc92092230b8e1a7a19ec5e9115e0cf427e8a71156e5f44212879d1b3113f6322868518610cf6346868118323144629833d0c890ef66d8854d076236e46a287db06d50de600987d2856f004c1bc82b70fa50de618f95dd28ca0de4a3a42b7877a088c15b43bd863e0bd4ac291ef08060de663b82e131250ade17a85090026295c3a48ac12bbe0adc8f7870703461824bd1888b2fc64bfc4958587094e124457387df05fa10946b48d591ae61e646bb42fd97562ed45d2879917610ade18f95df046b5cfc4724101b242100a06cccdb1a2235f46bf85051b01004e36080d905ea0c943b08a571582577c18f882702025694c4983fd080610bc15b980b0026200c3e599430a5618843ec823524d6001455f8149279a0aac19c854705ba1a1498c8be68027036418f95df0202569415b8ac101b2602c17e82f50202624c201859d077a1d24ad28005060a0c7caef8a5707fa004c97f81bf025a1c1ca468abf02924f343558546802715640f88235047211642c586e9000a01e40228013279a1fa42f342fd85ea0364080989307fa100c56095df063e0bf403c893711b50bf6ad286ef08c263c415bc3c5117249e2080c31f2bbe2b0417a8a5701b20014137840307fa0bf415b88270ce610a44198523157e042427e83e50d4604042f485b32c3d040624789372d9e53ac2dd93cd0eae08e4242810106f247ca27ec005063e577c17a8a5704de20cc2918ac101b2100c1fe82b71022209c339880b0e920f1463b83e71ae2602c01885a527fe129c2c585e9047253aa15bc82704de19cc2d382f508060ff417e82792f0624ac25780ad27d613f455f93cd055635ec19c81bb08b214043e286e90f4e1fe44188149301625f44bd8941056e1ff45f540d9863e0bd452b95df05c2140c39788010d822b044138305000a203440b853b0faa0ff4201813901b207c411a81bb0472116437494b1090a00cc143806b0292153cc86855900262bec29883dd11a22e32009c01315f611c4298454f82921a8c20f848e81b3209caef831f05c2140c17a872f10021d2452b86c1101a14ec3ea840302720ff440b80d90e0e1f542a782d3321a4d0a2a7d4eb029e1a8c24888da81b3577c18f82e10a060bd4397880114ae14ec3ea83fd15820f1463b8d5b015a03642304547a16e0ea4905453b85c2209c29588ca858b0b3c16291bc8947128c3eb8d6a8a635e7c00d853108e6405a289c7091af51446c128a3b1fbe07fc367450b8fd207642e8881c8a032e1c5c68b810eda2df2279c53b0e4a319a0f4c1e903c6417414190da89d343cc82e87070752052226fc13f07b60ea40a48707038107160e2992085071ab411189bf032a5fbc26f828321e624bc18f428384465e8c88781952fde43ac4df8f8d061a24ac14144df832a088cbf7846f21d50f2e1e5914a89471f7c345867d185511560248a74872306249b34101a33e488c7ed8d7b2466040426f42f79b7a) (ReplayFast.packedGroup 6 0x1a4c0e086a50d220b0210dc21b1bb6110c34997ab03821aa4356869b01a64f34210841d191e33c43bc97eb0e89099630b8d9f026652bc4af8a9931da157c174421b8d261ab434d821b33ea5f4c069421b8a1e198c0e081a30cf21e3410d97c912f24c0c32d85a7100614ac20e8ce68437110c069c1c110a617643e589bf07ee6402067c6a90d5a1a94348869301a60ccc1da836d03460704bd5941d084a32f466486630cce32dc658941108c232fc65b85b1148e291433c85f304a6110c10d917d203209949e9817f019e539c30a82bf0a560a64650827b22ad0ed6659866919690db635686910d361a4c5758b4b2a9652bc1b6815e86671ab4348869b0d26135c1998381870252bc5a543338d261a6c356834f0d261ab434d869109ae0ed20fdc1fb1819034e35686910d361a4c19984d701a6102681081c903be078c7f389bf1ed50ba6a5785a4839340841c0900f295e0722069c6910d361a4c19984d70d5a034c17481a3034a069c1c08d911a76005c2158cdc85d31a4c34d83330d22135c35682e9295e1022174c69b06661ab4c67869b0d261ab4199869109ae0ba4204c46103f90ed61b681fc83d307a47c6433386660db6349846086670ccc356869b076a114422b8c7e86671a44349833326ca1ab4a57815f10a607041c194f328ca200c27543338d5a1a4434d869306da10fca578abf1b3e1acc663833306e316cc0f08d0286db1a44356837108ae1aa4352869b0d2617cc21f815f320226fc204803703c229ec8be85c506d910feaa5941d15d50dc635486ad0d4a17ccc488371160e2c2c1b64371b1221aa435686a50be619a45718ae106db094c21f916521a645ec8be836d06e205fc66f45bb80d20e022d9cfe3039e3f822d2cd9f157110b607f855f2e6e3ac461e8871018e1c6a10dc50f0436225444c93031302196c3d798f680ef01dc34886930cf219a42d292f51b46212c4b8842b085a51a42dd85b3182116ee3498c588b6723d460145a58cd230f42878657109625c4215842d28d2305460388f518b9162e2128c528b0f280433489f280ef01dc34985b1100608d203bc69318a61a4461d8c67188601dc425897f26aa1fe460e414391ae4c542688691028515f6c3f8c7c8acb16dc3df861f2f16650a2b1c0990025131631e84c5325a089c30f455d98ce05746994555a29a42cc0e88fd88aa306442f140c181822cd21e9c3d30e09153e21481be889355344c4443b889210ea2a6d1ef03761d12018c0310052008a2a0c73508bd14162828bde81531ccc55884350151147e28f945e86771fd419d453b884208c2298c71526ee56dc48b451580b21a7a282c2311675140e5da823116690bde0f8868b0d0a0bda280c6790b9e1a3434282d31b1d08aec0a822a8933126409291870b8a41d227ec6830d0a2482274c4e9120a36443758d9a89d3314c3088c6689bf11842008e8b0ea61d742c344d7a83a01a2265d1ef0a2a23242cc80510c0e2aea253c5410b99126609285c10b9241ea249ca71092648842e490b4892717142e090a288f718fc349981e88930f6c2388df2877f145c713415982b20efc4a3901087c30f8490090f50bea43ba21dcdf308ce45b21f7c3951b510fae105820f1ff90f9e81d820721e90d7ebd58632869f52bc174c133053f540455f4169971a200c31f8bb300b21a44065897d123a25041188b4512f2290421b87f9071e05a430e84bd0b4e16e42db8bd10a3e101c23d814912b261043f08bee82d3200c31f8bb300b21a4452084af098a13445fa87fd24aa5fa4a9487a705d20a7c389871501d61e5c1af8bef105a52b451687e702d22bb4a45843081e319749e6834f17422ff41f583e70c6e135c5c687e90a8a12f42248bf9091e510c257814b09a201140788b4487cf0d3c5fe8be708fe2fe4c6b897d123a2e845d9850d04b206bc0d6848f0ab229041f381f113a6275c1188b4508761e9c178847b07de50aa23dc7810d8e2fbcadd81668877247495e8b2d314e640c07f84ca87d70f9c1a78695091d0f9e1a78bfd17ce2ecc2868ba1279a197419c8685035624a4a388bdd0c6e0f9c348848e87cf193426b434f869e19942a843b1836a0ec21e8c4ed2f250ec61238338875b613cb8943a99012206449d40c181822ce20ffc1ff1f090de65d5805917c90cf61f5899e81371e5c04d432f865e44fc0eb8fc6865f07bc0ed8f96860f2e1c2128d2685971a44268863f3196160c30f958f0fa5021e043807f074a0336027869d01990ade82e81fb1fcd0ac6bc4809f097e187a110c2e70199066617183d0830718dc0cc40d193ba03440c1842f28ca088421e8b3084431c3c068cb8f08760ce41308183085e2774a3289fd003e0bec20297530442066c1f182af01a22fecc9f805925a62ed42849566855f1a8c28b8bfb00b22ed20c1c01f0306277200fc7a7003e10e45c7418383361594217970b1ae2509c1f3814906b6060c17d82210dc210143ea85091032105415782aa85531d0419c4239a95e522a11ac339056214ac021421588f60ac2102cfd70bee3f6a0cec6b904be08540ca819d046a1b041028fd3031e3e3429686ad1fb5081636082150346063c0ca8339040a07547be84ed0d5a260c3288493149908d67eb8f7f03aa0ce210ac215041608d436086ad1fa908d635c819d032a0854104820b0252081c02481a30336))) (q (ReplayFast.packedGroup 6 0x107c0a4401d824a0fcc1558647171e14243f485e7091610545fe8bfb0eca1fcc401880117be57945fb877f02522fc43ed871511b256b421187a7126623ac5a3997f1216224c4a9896d23de601c37d87a1034600743aa84730a8504a6a568007168d049640383f2823b050c16541139722109469a40f98db22fa2072c63f00f103762d0846081b31d1c3ac87bb0f6604742a940d581aa4424769910e81ab035492085ff24590356769948881a71f44a3240cf8aba3732059c4a309e502c632387e90d26510c25e8a4f051e0112057c58505921a6204ec64715b61052048c2fb28cd0216035849680ef08fc0b6407183e252bc0fe406d84622d12032cc7b00ca07e40ff40659f1e07cc7cd4061873a00ca02fc4ef09e2139201dca0f067100e66c3820103e2112c01d88390072528c1d0808d295e283c6b791812282426c2d7887910c62524b46403b80721fac6c3820103e20234a57803b01f204dc3e981130ae616748ce9285106e4a8201dcd87040207c4225808d295e283c45740399b0e08040f8844b011a52bc507801f8292059c24b950f00c1006e11382612c9a097c35686bf003e03444ee998b07fe1f048ce878b2e422164172835a802308b4114822303e21ab435c86bf0d8200e400d8011219100e6130819b0d721afc36092350072137473782e7009d00e635f86c10d7248d411491030446451c35680652475006e116822904c2088c0cd86ad0d721afc038805f0072006c0578ffc80731afc35c86ad0336088c130822d00be01c411486c10a9621cc04280b10ac2491c01c879d013a01dc48440398d72066c13086ad0d8208b42a588730162158492380ff01221afc111805f045202140bf81290ab201c422a81f10072220c0b085f300f25114911803b00da0f4410282cd05a246cc31591f281631ae43568229045a02140cd82610d7e088c02f80af8a5a413a01cc86b10e603fc2b08539248e0cacab591f306620b448e782d905761ba452786f700721c8204ec1f10b1e0194827924704fa01dc8f9886b2ad60cac29c40859ffa15848874077923207c4094817f00ca176c31a904f1eba47cc2f985bd0122156c03c942701620aacc9c83a11cca42da00dc0ff03e254dc758886b10d221c4290891910b623dc2ca881700ee39e4888879d21d655ac171835d07123e34148801a80ef07c4094817f00ca176c31a92470be617ec2de879b00f20aac98081b280bf01c40f892412096330c2b0887111ee017a038ca3910e6039202fcf5301fe3ac42ca8521102e490c3ce91ed2ad60b8c1ae838907963f5c00dc30500350046807914b228e453c07f856109da05fc2fb85db26b6004443389148033017c1d340178a12453a00ac693002e162c34980150382068c00b8076802b1aa43568015010a01c400c81db224501c635286ad002a02140ed9124803317cc35286ad0d52005c00a80850d2612542de869b0d222d6403894af015e14842c384ed019e1d3485e804902fe57241ab862d0022006448a891b0c364df443f88f3223e05942cb8aeb2a9602742a490030166035489082a106de4abc88b83412231033e0ed8084815f03640928e83033e398a038c071010b005400b86a90d5a1a94348869b0d2619e403490212326466489384ed010a436c30b918d0abe30d42168c3a810b0054356869b0d52464c352919909da449c00b83c8802b005c35486ad0d4a1a6c34985f303ce07341a98b4b228e452ca5790c9002a451430a860f0469005600a95910c3101c6349801700e2125200bc2530d261a6c34886ad002e034caa5838103b6005c356869b16961a9435680170d52448c349869101a6552c80186790d36033c04280af025e03741278c9b05e2100a06ec12f025616e43f58ed1051666c469240af8d261a6c34880af002e552c3568aea815f005c06786a90d5a1a94348869b0d260e0412980af0c2a185c3078a4b03b6057c2f991250e9a42f4276817f1696037431685bd078e055a06ec91b217a057c1e38c9b02ae508c17d97b118ae100c94e89b931265dfc88a40af8be6076c8019121224644943a6855f015e349429085bd0166358c85e8185295e4182042c8270f861f3406e8e150c4603640e78e83010a06940d38d3a839f073c0f094af1c81049674d81cf1d81036674b81cf1d79034e00b86ad0d362baa042ceb90abe387200bc0cf0d521a4434d869310a65eac10d8017015e349410e8085137e04b4ab388ab084d02163488d2500e31a6c2ec40178d261ab434d834f002e1a4c35686910d360afc0fe842f00e2009c14f80d32c7d01c634981c10d5a1a6c34886a5002e0afc0fe83f7085e086cbd58853037e01c409688030272188c92787cb01b2094c092401784361a4cbd581c10d521ab4352869b002e0a7c0138744802f08740e0801725fe17cc4df812d02a606fcc76808502ee146420480fb094a07ec2cd89ab0992466210ec1c1072a214c3e5421b8d261aa435686910d36086c13d821d0346143c33c8657109625fc13282bf03fa10bccad8906857f552c14cd8ed025a2afa13dc21b0d261a6c35686a91c26087613297ab0382214c3f583950e8a0a2c04f8099081207f4cd781e884371a4c34d86ad0d52099410d86690cde19142d880cf0d26070417d92ff10a61a94348869b04f61e5450987cb0bb21fa44ea83f7043a624cbc5836484f7) (q (ReplayFast.packedGroup 6 0x126c0f8946f0346110c3ed876b0fd6108c06380d90d7a38b4a5f816528ea118406d9755170a2e2446898bf10021e545c082ed06bd036605f8425081a107c045849b03e251bc22197b10fd6108c2f988030e8a036403980a701b61fe43ed876b03e252fc06f850105b9031e22187db0ed607c4212840d083e02fc045849b0846031c06c87f901b652fc06f868517c9036ebd8882702ca51d423080410f96200c9e689850a561e54029404180822f6a06cc443084a103420f80bf0116126c4138b8517061a143e58dc11701031e12a825708e202fc212840d083e022c24d81f128de068c22187db0ed61b5c41384230fee1a2c99894bf12fa25ec0b28939119a244ca3a800308c20cac0638b8511a216b46f380c98b422dfa063c15d07ae0f643da86050c06138cb04881b058e5ee2001c003138502fe212802080a716e402982d481271b940b898330875023e6ee83eb02a1018e03191272042083c8cf40639aea36ca027c7650ec62fba019c77928ba089401940218042006c412850917fa2fe40278bb3091e018c23f869101e22f9c2868169067207040d58685229d018e0108bfd176603c41ea8be6809f00845fe8bf904622d1400d804f00c61c4ca56816680c700845fe8bf904622d1400d8437019625f44bc804f00ba024c3d38bd10dae4c0c4a087810a12018c3d587a90f5a1f940a48edf295a0a4c5fa881533421bec5f3808f088e2f0c19c86813182379c4a184b70b8606bc0d6847f04ce1a4c8d840938fce101c0a48edf295a2fd44038815054a2e32031c04f0042006c5f38bfd17f208c45a2805d0a12023c0318bc2811f127c3bc983f0b4202fc3e7816710765062031cbd10b561a0420381491dbe2fd42d4838f1719013e0108bfd17f2032c4bc801b17de013c5e887e10d8e2e345f3838f0ff25f62027c02117fa2fe4065897d123a08c45a2801b086e1424323804f17862f9c03183730f4e08ac2d08339038203640d584731d05018ecd4849d0ef260fc05f864701b61fa43b183c306761c4c5fa88010f2652e4385870d103a21b40c08197108e090a027c6470a12036c0108bf90ec61b1c5fe8231168a032c4be801b086e156477087a70ec6059c028836706fa0dfc19d858917ea1f343e385b10b6a1e5424182b311550086206801b9746031c23f801b1002023c5ce401b973e006c0278b93018e11fc5d092f112fa247420f823102922ccc010849b009e01640898ba10eca031c23f80630c8e20740478713173a603c95087270f4e053c125401b809e2e4c063847f17424bc44c0884d12f6244c4be891d0d0e1fdc3c6801b08c6207c4d289a107b62e7c3b28059083e08c4089814916660f8c1f2851716f627745cc850f317e16b412c8b950c8e01747718b9b0d321b1c3ed8ddf03e2256c1348093072606c4028883f111e0d9c25a891908ee1e8c5568600818f2e840278b9f00b2044c031801b08c62e645c98ba3338619845ca941117361f6c31f9443093a122ca458765100617cc0a5841f01962ccc0a488ad12fa126c0a7874f0eb624e4ad686e30dba2e7413c8713294e0d44ae280bf10d9006e0278b9300c62e8428486c10d7e1ab45d18b9f00b2107c065811312f24c0c063847f10062e64287868124a22e54456948b1256296c06c8ad3003608a479540c797462e7c065897d12722e8420f8149093608c4599808f173a3b7c5cd80c70e26205c76c97b8818f2e845d18b9f0196107c0a482311666023c5ce880113022134027805902261afc284825100c620745cc83db01a262fc23b8b9506ce0142047cba3173e032c4be894104622ccc5d0841f0292013c5c9894332ae1c4cc3a404f834a2e8c5d0804f08fe032428486ad173e107c11880cb02922ccc4be849b257a023c12f8b99317e19f40638b95022608ac3bc825d307a11041b9849d070a0f7c0cc9910811f2e8c027847f06721a2c0d297e317422e7c1188b330d5a14240cf80c900c62e640e098bf018e2e5408980db0ef260f42ba80d92dd6184c2d0844b08be023a0d2c19f17462e84027847f0192118c3e986790d2a2e7c5cc83390eca652c20f8231317e031c4be814916662e54089893909364cac3bc9339307a2e6c245849d017e1f6c371883b1db1067e027847f17462e843238020809f2e8c064811d173a1fd45d08b9f0d2218fc3e988030be6018c20f814909362e6402783390d0a62d428480c7172a22b406c8112809f1a44401863f04c2097c262883b009e021c40e40c99746018c5d0858d0b3e16745cf819f08fe18fc401841f019605244be883b123a207438980c8833f2e8c5cf8781174216645c8827f1731066e17a8777051e4b3cbd94165967a2d1433086650181058634287f902ba49bc38f85ad072218120afc399072e121c23e832c82af19a46864143a862647ca17407b906601ea02fca5500be0c0c91c413783b257c4a2486f2825f1164a1788270add00c64138030800f1b541558bfd0fb6205c00e85a70faa16d49508be90bae053c0038b47025e08da003c2ab003a16c4003412f97fa1424aed91ef05c20a1c0d182af11420dac5da4129803a1b541558be90b6a1f1c3ea85a70c8e1fa45fe85092b4a29bc1f282af02522fc43ed840d1746080c2118b4723de51940d1836b176a1de402897eb10f607ac1794129803a1b5415585b1025100765fe801d024b) (ReplayFast.packedGroup 6 0x6c004802508f2002c1aa800d156500e616c833e804b006c005823f004a0d2401c8473132d00e600d80250692002c11f8227230211948b540258016089c004965f047e006c0a2802480370024005801b0072089ca8340398036012c0059161007208fc8e4846b08da470c8de819105c6112201cc04b22c2002400d936501ea46f4013804b001650bc049401b8096002c00d823f2392089c233916080370024005800d0072012c8b0801b23920024aa58fb5029e44c40e581f68073012c8b082fb0096006c8e4800b08d6050c8e1401b8096002c1a591bd00364584076845e80370024005800d8072634a004c04b017e00240069131009a03ac00d845f2391006e02d8a8f13ce069c00d405b886a03244fa404d8096003402691c90012052a026c00b047e002422d400d801600341aa8076801b048c07586e9001a002409180eb01c2016c073800b044e01340a5920f012a49dc5594095899a13442438d3680b7002c02682d92922016c0a584c7241d003609180e101d6002c00682d929223bcc02d400d801657bc091806b01d6002405f814b001a45048fc91ab21360eac04a8a67082e294a091c009009a048c054920e8247002c09183cf2a1205d40168a1d1565048e2bc8573001652bc00480bf001a516493c812f005a04d450e95e7078205440919141213647848fc91ab03a60c2404a4123801652bc19e812314a10546025804d173a670454e412f8af215cca2c800b290250bc0b6808305760d2455940ed825e024a03bc23f00ee03b401480270a3a0af4169817480ef01fc03e82b5005a01da049c475238500e60139480801302fc025804d2b0a00e42b98577239600ec00483ff0f92381a004c04d0096472c005823f2d2252bc3748fd1214e00248d7403b86aa56c201cc0bf0016024c01c9515290100e605f800b009600e407495b106aa13048b08473237900e600580bf01265a4400594af0076118401c4093ab0a209c11f80eb01ce237c1ff950f08021f043e487530c4a1b6c04940bf801608cc05f414f85b6002a0a5ca33029629b42268a86829728cc2298445153904ce0be8179212d044e22786630cd236d2078cdeb0882331206fc0031689028e53597890f4901ee16f8522804b03c40998113004a11947cf80030876064406f880b00f605b40b881f10466091480a937933ee028c21c84331a0d01ee21d800301be24d403d40f181be03c400f412980063012089c467004903c6a51802081bf009421d846508ce1df45a78bbf1d5a037a012c0f1004a078c2398fb8804b009421d800302260c1403d4113892e00960a5812901e210ec40c91dd23b614243e991df029e044c77d843b0fd615a48ed8fb923be14a44058151004a4b120a8c003307630b4ab992aa829f3ee4294818903e2574cc3d889d226a4dd411d8d2c8297000c21d83e507c6145c351848e825311cc078d1651f460c340788003087604a403dcb4500f60082094d1651f460c340788003168a044ea32802081e33e8c759843b117664040eb911d01bf60842ea929081b719a407c40d98c9a1762063c00318ce4fb462580c70672314c2878276819306a419c40c78672109461d40c18d26092205fc09f263d022e33786690c89021e1898315002501060438a6e800f08e44954003817e209c20f8423084a1034045849b00060ce4c0387a7018e03046b084030446032447a800701f22e145f088310ed625f448e8be5314e163406c4007884a010405f841f0116032447a8bf1000e04a2020c0bf083e10940458003067203240188423018e103424d80c10806088c6b0980708c6209c020867d01b6236c00983e507c60efc2b340db83320e1c08f80d987521f4a018c54d100600c2064c425017e107c04580030672108c063840d0936030420181a3085e601c3d38827167a05942be8b470ff262ecc6e897916761c743e58b38818310940018339017e108c20f808b300e1e9c17a82ff06022cf45a387450f1e2cec13f98bf0181031ec0387a725565774a5194650602068c59e81650afa1d1421c8b3b10862d1a001c1f1084a103420f80bf0116126c41384230006031c32e816523de51d447a81a3085e2f84183866113922f2c3e5864717ae132c3ff867f0b5a2ef46f38bf0818f000c0f88425081a107c05f808b0936108ca3781a301922cf42be8b470d0a10f406340c983e251bc0d1947511ea10bc5f08307330e2fc2063c7f9293d000e0f88425081a107c05f808b0936209c21187db0006031c5a3946f01f251d40d1846128d2259c5fd932707da27345e28bdf0b421f2c5da92c117a5031e00180bf03e21094206841f0116126c211816528ea47bc32e97b1104e03e4c4784610cca2f4c5da86470ef22324028828d06860dfc02b858880071f6c3b586d7017e07c4bd88425081a107c045849b104e108c221946f25fe031c98c865d02ca000c3e58745279a026405387793085000e211842508861f6c3b580c72632059405f841f01161af402084250dae110c063931712fa24e400187db0ed64c6405f840d083e022c24d81f128de068c0648b852eaa11cc19d8be4819307c4212840d083e02fc045849b08460594a3a846108864c5c4be894132a225ec48988cd0f0e1fd4a3781a3104e62fc2d68de701925d540ae847104ae0f6415181608193032446840c7817e1094206841f0116)))) (q (q (ReplayFast.packedGroup 6 0x287c050826b02262074022807b0bd1028635286a90cf202842df80af01ea0de424783bd0e7e1452052d279014702942304085828a027c00986a901460bd452b83f70072142441383050a9e021457d8a970f3a2d3cc0d80b710ca23dcc4e85590d321f2c9e6408587ee11841aa80850002209c284831f013e153c0a282f500261a9435480a32bbe295c0a1814b0d3203bc3e587c5010201f4256869f240e124a0a5ca210ab21a442bd931d152e2a0402f81873005050e04f8142810b004c3548ac1104e200438687110e2620342bd828b0109051604f80130d521424413854f028a2bec54b85293035051657d8a970a5211cc57f4143901a201c38b41378d0a107c5f3405b80b660da086d3390d3103e60f68d7a81d3107c5e140c58db219a43338d768167010c35a84f30ce202ca02cc05905fa1f7a05ec0430d3200fc14d40bb8d5a034c01f80ab8c825fbc0ca8706810b209c0218699007e004c3e9954b102a05bc51f405b83ce07b4837403b981209bc394402f805e209c05e402f805e021401c880b1032204440b80bd0a12050c2cc803b07ee0764724805b00f211649488e271bda17a400993cd053a239c05d405b805e00e405e85991016204401d83f703b239242148085085e11842d381430a12202c40c8817018a0434a78944b0006052a01dc59d0b3e050c19186c100b621b416c81971696231c1d8958500760ad202dc02f0072166419186c1010a205c2178ec90156010c29984b100b616340a185991ada000c07497f51bd233fc9a68d3281d30dcc0a240ab9ada205c1ed858d085e07c40da8a651836118422f946f069615cc9fa83d301f2000c074838b0faa09bc3bd8781050a018418f897d12f6122405588fd119a122c09b814f0fbe5374687414f8a1a14ba09bcdbd29ba348207cc0f92fea1994cb740c5a84617a205ec143118d00be4058819102e00bc191859f028602f416f807b097212842f488c706461c64bb386c10406149c0628459012a091ca798563063903160218461036a026c1bd40bd8286205c1208094805f021401c880b1022205c36083230b3a167c0a1859902aa053c988802f0de209043a180c5157e052436a841f00d900be0aa82df026e129405e86ed005e0fdc1fa8b4b0a4e0ec209bc13711d25c620a7d7ff2e262a22042c8191022205ca6b892b0c3e15cc2b8814f2ffe0b7c0a187710d4628b4924826d010a11820a7c8190c3e607c2d380391256205ca6b842f2bd6000ccfa814b9016206440888170b1a208428481430b3205540a5410d828604320a5d3e702a2053c673814b092505461838d2b1a1e14c468b414fa89e1fe41c6897b12f264c41388dae829733dc38a8cf2828b1e044ca8960811b02341248042828716742cf883a8173200c31d84bd0fd202e40a19443269e1ac42e586a30e5a587a0a1c8030c761f2c25e80b913724abc52e83350b461ac2097ca83153e077c15b412986e20722091c18f028103d600a869881e31a4c35840c78006031c21787eb008603c43c080f508b23204683876906ee1fe4a278d0b12fa2604389891d109a4b642c681230d261ac43c5825107e1048e0638043024603c207ac043018e03c407a812380f201b207ac8030c7e1a4c078850928020e0c3f5806d16aa0e54458840304461f4cbfc8b4e81e33554413839533ea1f2c03c8bfc818f0fa420580208087000c01c80431826107419c40438086209c1ca812301e21f2c0638c4b0672319c3c08c531a3a30b42d082a881e3319c60e87f9087a4b744be891d127203c462d87630086310c07a814318be04bc389830b0251050e3b195d70e2a04a609486df26ee09e493f8c2c825f048c021839501e2044ca3741238086319c23094650a763012089c82710021fac09c839503b21e546a7980b0566015ca75828b0d8a021c30540f580860e546338c1d0ff210f40788c5b0ec60d9c0738d0b18be1c4c079946528420e0a079c461069a249a078c043042a0ce2076c7670ff210f496e897b119a25f448e878108e605ec3d18d0b09de16441cf9728800f1fa4003405b8006228c076805b0f4d03b64628c7080c30e6c03040eba1da44e4103903481cf1d8c19d40e38d02379a070c6750f2103264958430817f0a9c5664095849e125a049c7cd068901de0048e8480eb07c4306405b806201e2026c7eb0c7e1a4c12f826104520044bc1847b0386549c3c58859068a0e9201cc0031bd614246eb803900ee354c0268c6317f2005425d80751b6a5f2c3fc8d2e809b01dc6a9805b007237ac284804d0d261164697843d242a01d601c8bf90976044a02dc09301e201346f58cc5299e25e498180390a12016c3498039100601346eb8bf9097601ac6da87eb072a66640d1807480b737ac69787f9198a1e3c2848dd70072318c5fc8015317212ec6da404d9bae37ac3428c6300b60134049cd5300ef102c5fc404d9bd600e46eb868518c62fe40188772807334bc01c804d18c5016e0358bf8809b01e45fc4039807237aa025c0e30b3e5e1201ccdd71b921a2c5fc81a704a6096c93788950e7606f2016d89117a5009e5c08b83171a2e14c5f8b8e803f528c00f40258a7e53d4161401ba132074c89f400d8896283c2848cf9089668645754009804a006c004800b001a50bc1e78535007203cc01680270e8a0d540548f2a801b006c004802501e6) (q (ReplayFast.packedGroup 6 0xbc003c005001e063ca5797e32e7e0e1400e80050012001c00794af031e5fbcbf1973f070a005c012803906e61e9c17d9481026a100a00bc0171f8100960108005001e52bcbf1818f2e7e0e1400e400f800e002400680050086002c01280a1089600d40248077001e034410490f521da0b3c08180750836049c28480531cfa1714b6f407599f20012007c02500ee478487c804300120034050844b006a002c003800519f212cc007841b23f239f40dc82cf10ea13ec03a407780860024012800d0142112c01a8007000a5fbc0ca841b001e39f4a97887910c61dbc029820900eb1b0490840538d824412024c0430012009400680a1089600d400281d119f2106a01acf8f04123f22012c00700120034002973f006a112c0878cf9096659a4131819d03ae012400b830d004a037c1d08013118d005e28486c1002d012684b846f211d00d60048005008600d40e981d700a500d600286b90016001c00480050086023c3608075129601dc08285292e1e218443288f710ee54bc02481952fde03ac13e8035031605fc1f38817222500d629484ed020a5c3c43288f70b2e00d40b14077a092081c8824075800e00240028043022a1ecc9468e7100921714a97887d121a1b0403a82071316412203ad52f10fa24342e2898b2209014e4a587b300933fa4103905e803b1ae44c14017a11e47cc8f585c50a5202ba007c6b90009001e00286bf001200340028017000e0124a578554800f01d491b8005001a002400b8fd92fc6142401c92410a52007406c93cd055655cc2ab85192ace00841188165001e1234957800731a65d32007c803001a003c26795eb249e0184c0081d90512014a003c0071a490076002800d0012005c7ec8075246e041428492410a525c3c43288f710c221dc01c97e300ee2004007801d0b2662742739245243e203439187032bd6511430980450b7a442cb52917719f242ca00ec4af0a1215643c184d3288a12142ab801d0fbe1ef45d5400f900200140068009002e3f64082970f10ca23dcb9f97e3008648bc270800f0b2641342ac85dd0966541c7398e9306aa0d64a58944a80ef00140068009002e3f6491b8105006a5cfcbf18043011a164c2ac84d900ee5d342ee8cf90966541c739910b026648241aa9669058a2152046c4e109ce48bc990921e80eb1b040024049801200340028043002e442c2aa820719f2413200bd73f2fc6010c1c2844b031e0da2004c00500920234004800d0d7e1b0401c8017229a452427680752272042c3ce9151101a201c40b913d03160b3c42b85bd0b8a0eec836408d806e00d483687b31f3500260238009202101d602480050d82452435f914d002e5fbc0bb818f032a432c83685c503da1e22024c00d000a1afc28486c100ea112c08785dd19f212cc015861f18ea12bc024802d279901262f98509008601a4835913b228e43248a58f99115e0aac01b8049042e041408e82dd052a54a2015c0430d7a00ac0344075808600bc05084610a12023c00286c10d7e019430f892b00c74f3403186fd21190196021802b0d79018e9e696a5115e022c274402f800a00340c7802f0fd6178a017c0430246052409b86d4805b3684c27402b808613cc17b80da801b4a244138043001a3cac7518443064d00360028043001a0844107820b1cda1774714400d800a010c74782170432397c2ee8e18800b010c002882708be361a002c02b001a010c0028063005a4f3401c820108be00b40158005001a010c03a81f50fa6166432284fd0d6a0d845e891ef024900b601580050086003403a813f036a080422f84bb1c8500ae021800d0a4a06d2006c02d0c7e00b4015800d295e02343e9952707a61d2c201402d801a00ac016802f012a103c404852a805f47bc3fd402d80860034a5787d3000a023401c8c1b089600b40178469165e02da017c5990166140c0b282f90cca08c45fe402d80860034a5787d3000a02341e98c1b0056112c8f78779005a00bc05988f90292107c1ee8b8c805b11a4092848e80570034a57845f01190036225802b001a00140a38020801b18fc006402b805a003419180430056306c04683d30e964fd43a181130d76187c2b98039165e03ba015c00d0c7e0034016844b0646051c2c68065005602941e980390ec212ec40182ab0c3a1e043df85510f161c4c175879e8057135425f857307fe00ac9d9835506b236fc40694a680cb0c8c9fa80430f821f241ce839519b220aca178149055612fc2b9813700564ecc6df8795015a0cdc37f88da805b1ac4006c44b008600b4463809102860234032800d02222a4c009830d02ca118c60d4111965e0d2c08884de8287024466987d2812300b4225809082270c8c4e582ad279a191c2f48e49082902464638e6b0122044c230834b00260252089d4f7011900b622580430fd614240a38021072a47bc01686c300720834077868f07de050c2f5811307a613da0a1c50505560d843fb806d316a0532089c5eb0bd21204bb340ef8896051c0218c1b016f2a4c1bb8164805b14242258147004247bc021864719a6306c01c8165046200b2057c18509f10296415840501231d4c3ae809105f60bbc2c040a3945e2a8a050c1c502b102163e387d50106010203dc03905ea004c192874914ae577c560831f010a0294051846110020f141e385a70fd61a9421785090346) (ReplayFast.packedGroup 6 0x4f3400880250e7900d601086ad003e1424091821f2c9a001403c85d910060fec19780258006041a010c509157e00ec0108509007e214c021844b1b3e0092010c03f0076214c284802108520a7a010c03f0076005498e86a50d52214c00f8509034200dc01a80212ea2190c6a8831b021a17f404488b3312651d201ac03f0076142422f80a9006a4f5a01bc03f0076005498e86a910a6010c2848abf089600da01dc021007a01e400f806b03ba03c4072803b02d6618c01fc509169500f603c81dd00d603c401897f9005500ee3f5861f2a4e13d441d878b0342104200fc509003e1b0408c8abe803f01f4284801f00761afc3568261023605040048043000a214c9c797ab004e1c1c1db8429102e015c0df8dad08c200b4248819309d25e0c27e808b075a0c44322403b803e00862848abe803f03dc03e807f0102142408a811714c600ec2ef8cc7007a010c002801f002a1a940238173021216ec52c81d503c2339440b8021059e24fa01dc115007600f60ee86b100f100ee040807f00fa298c08b811500864e3c01bc509004a005c0fe81ed014500d604c88c7038e1fc2017c0ab120d00b6025809a805707c40639834804f33bc0f681ef1f05002e35f86c100be002cbd185bd050649048f9924701aa02fc0bf88ee804b03e42884021806e07840ea91250b8a2cfa00fc1290085004e7c783cd1f69003601c800300422ff4036800d11ea013c1ca88270752519417a80bb00261e9c5fe80cb12fa2474c53858d27621f4a009cbfd001a0e5441382fb0a1201b4065946511ea25f421783a917de24e4009848f0ef2007c5fa80e710520d9c0288bd0803f47bc41387eb2f6e1e5440081391155004e5fe800d019625e4981806d28ca11648f781a30a1200f400980251765004e5f382f5104e16843488bb309762f4432f81a3000a5f3422c92d52f4212ac139400d812a009c46386d500062f74065897b002600b446682f517ce00bc00687a7003e00d43bc83210056358434a883d0f821f246a0803a805700ac5ee4035891e2ecc34a88b703461fba00fc7a708820bd41b38117062e53ccaa692cd033629f417182e517de039cc498bf51ac22004b6b8698801b1b540138003019625ec4668bdd0292007c006402f804e231c36a800317ba16b433e80cb12f6004c01687f71042142417a8827029200bc01f8317063600d41388bef0fce090437a99b9102e201ca918b8d0dca0f741f04035871604041d1402f8cfa032c4bd88cd12fa24743c088c702921f4c2c6802f006a1e8cc53847308ca1e9c8c08459001900d6520805d009d00be08c867d118e0bd44138bd12a1609d43648499176611cc23884670ef214dc8f3909312d20d0cab5402d918e1b543fb882102921a9435f8819102a191c4078809065254f45f3867d11b60c5c12083a304e22fba009c0270daa000c5ee801306ce032c4c0884d12f623343fb89d313ae20842848149005a07c45f38b8d0b5a0e341ee843d07ae2ad423b8bef01da1ddc5d9805d307e2f446a088c317e900b601386d500062f74065897b119a00ae0a4800d801a010a009c8c705ea052452b95df0026123c5f786950d8e1f8c0218be7016a2e32013c8c7104e052428480950daa18fc17a800317ce032c4bc9303004e19e434986912f62123c5e1802b17a21f2ca0883748057010c17a88270fca16acc0481a308061fbc1c5839d115616a43ca8bf4804f1b54065897926062f9c3c088c705ea200c31f814909762f442d5802717861a04287865b0346100c44f838b02b6136c5c64027918e12ec5e8880315da1b540a4802b17ea009ca5c93cc80572f9c2d581490fca032c4bd882129f22e32013d31511ba535c1e28817003100965f388b717b9007e0a4802108b2142434a86a50daa38b40748095003e51d40d181bb00b20154013841f087a2f9c5ee953d01c500767c382131ec9005e00b802b0071005e34d823d025a289401c86a5002e00944df8121192a06fc40b801d00521f540e0800f00f61b4c11095db019a1cac14b401d90a6104c403801c804b1a6c01c8025002a08f4b1f97a529d60f1c3218807192900ae00a823d0d362afc04e94eb002e214c021845f07ee104c3398ac700562d8402d402b847a1a6c1a740258d3608f44df812d10a6155c64a84ff100e06fc28c85d70ada00761e383f7118d005e34d823d10a6112c14c400f849e231c01c83f700d65eac4138017003a003c463869b18ee020c94986ad157d007634d80150086389cb8a89bf0c86141c6cf809d022e53ac209812e802f231c035803901ea1a6c1fc92ff2f56209c24685a10b3266a42bf9567137e367c04e80172f1e0c5c0cd84a8802f01ac021976f2efe1ab4097400f80d6231c07a8827049e241c06e81b706ce01ac01c80f5001e0c6c3bb87610d36231c1fc83f7085e19e441386ad0d521a94cac8abf0b7e25f4948950b008a24743dc83c30e26142a007c06b118e03d434d83f9104e606430386ad157e04b494981bf013653ca006d4e9171900260e08004800f2aa40ab8d0e800b010c00480070416003400286bf0a121b04007844b021e177467c802b04c631d430f819d005a03249e6806920ba440c88481e521f5003e00286c10a121afc0218009000e082c107800d001e023c7fc8ffb09da005c2f9851b100624acb6183bb1fbd005e0328006801f))) (q (ReplayFast.packedGroup 5 0x654bf7800b142e07bc0098006801f155ca0785d70ada0a5c33995c08003004403c8003137e004403c8003025a53fc0088079263a142400e800103d207bc72540018a12004403c804300364c7428986a9135600740078acf09de005c0798461068e29fc19580fb000604b4be286a5003e000450d8fac800300040088079263a29fc001812d0a12078c810919922be05fc163973110ae03f46ff85bd0ab2221c0a9401f83de03ec0f3801f1f55003e008807910a61184001812d2f8a1aa400b8343102e06fc014800f0632576a00fc17f0a1226ac2768461068e3e740218acf01e60b1c000989510ae05742fc85bd0cde19b47d3984f1a1d0076008807900864c740018509320201c40f381ef0039006e00880790a12117c05499008023000c0968509002a060c00895ef2d06063410f87eb28861f4c00c8803097612f43a3875b0f9e2b4c5aa8041064a047c5274019831a0ecc05c4011802a000c09685090a8a200c495863f303e5e0c0e187eb2b06054c1dc87d30b6e020c03e878b2ed6004400d81f10032643405680c901ae093409e947f018d006e02182b10a25006600180150386200c49583b90c7e607c09695830fa616642b285b72f0615143f5878b2ed6054c28481f100322bc4ab8845d1156031a00cc1f1006249240638281316d0046321851f061d000e00f80210d7e1ab4001801100d601e43f588030032006c10f82d71121006e00f8021000600440358079100614242ec86ad0d7e1b04012801b045208b402699c505ae4f3404b974f0045006e28480270036076c0f69066804f007c0108003002201ac00c850900f217642128106804b007c0108003002201ac5aa801983e2034c6a883952ea6031c20240118042000c35686bf0d82094400f85090086001400497e3251a4bfc6cf81a310a65d4cb8a8099013a17c46a887070ef206fc030813b303e104c1d78583092200442178461017a353c315802f069a2abc530856b0bfa25fc44b8019248e151c92090b7236614f491140198116130c20e854319d9004601080030d5a001404c801f0012354497f806107f9000e01086ad0d7e1b042848035000624ac20a8079000a5eac1bd8057013e004401384912f0a1502008c0210d5a00d4001892b00f2001435f8509082a16d4aac8009123e0ff2001c0210d5a1424013801100f2000c27940118022209c01086ad0a12009c01a86bf0d82007c28d88030c3e607ca93889f00de16e40398a0d037e11849468043014e027c03192a101860254483834d0d0a1a34552808700323372008c03500421ab435f86c1003e142446380090832097cce2847b2a4e02149508a4f0aae) (q (ReplayFast.packedGroup 4 0x510c058934f2e9e00cc0af8199149d001e00080030a1200240ee8067008616ec00393cd000e0004001800900ce1aa42848aeb160207742258043149616ec0f381db200603fc85e86a5224a14840bf81dd0086005407a808b0986156406798ff02ba1e043fc98b91ac5001e00080030012019c0ee80430a122bac580844b0b76079c0ed90bd0d4a44940bf86a9149613b480180ff002a16f407a80070ab2148467e4007800e05743ef86670ce236f2004c50900022c04001800500d601e400482472d0604ac00c40098002001403587eb00f2142457580032dfe0024b4186372886038425387d280130004002807900060024098847a80130004002807901821424575806b00565bfc3bc91ef160211741178359115500060088079000604b400086ad037e029cbd58009324202ec1ca973f06c626fcbd186bf0d82214c98e85091b5a11840168193001e004c3ef8ae70bae19cc209800a80271424001801100f2214c00086c132425e8c35689bf2e7e00241ca80bb2f5604b40df80a7001e5f8c97f83631b5a118401684d30d7e0944021931d034603540629755000d002e008807900021ab4bd5973f0d7e002400199210176576c14b8e930572142442986c12f4626fc1ca812d037e029c00797e325fe0d8c6d68461005a134c98e819301ee) (ReplayFast.packedGroup 1 0x680390002000c28480070d7e1ab40ca800502824aa403c82611006024c30e847b0a565a0c09585dd16aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40529 : (runProg 6 (evenMask 217) (s40529,get4 s40529 0) p40529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h30 h32 h64 h78 h91 h96 h109 h112 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have good : Claims4 f s40529 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 (R u121 Z3027 121) 124),Z6915,(R u1 Z4 1)⟩,⟨Z713,(R Z4113 u126 126),Z7713,Z713⟩,⟨(R Z1497 u94 94),(R Z4913 u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2210,Z5994,Z2210,Z2210⟩⟩,⟨⟨(R u68 Z170 68),Z3424,Z7080,(R u68 Z170 68)⟩,⟨Z888,(R (R Z4361 u91 91) u126 126),Z888,Z888⟩,⟨(R u65 Z1694 65),(R Z5113 u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2415,Z6234,Z2415,Z2415⟩⟩,⟨⟨(R u4 Z345 4),Z3683,Z7275,(R u4 Z345 4)⟩,⟨(R u117 Z1069 117),(R (R Z4714 u120 120) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1862 68),(R Z5420 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2639,Z6470,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z557 4),Z3886,Z7458,(R u4 Z557 4)⟩,⟨(R Z1229 u96 96),(R (R Z4803 u78 78) u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2024,(R Z5716 u127 127),Z2024,Z2024⟩,⟨(R u53 Z2808 53),Z6744,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 (R u53 Z3116 53) 57),Z6942,(R u65 Z21 65)⟩,⟨Z733,Z4170,Z7810,Z733⟩,⟨(R u32 (R u30 Z1514 30) 32),Z4968,(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨Z2238,Z6050,Z2238,Z2238⟩⟩,⟨⟨(R u65 Z213 65),Z3472,Z7149,(R u65 Z213 65)⟩,⟨Z922,(R Z4498 u120 120),Z922,Z922⟩,⟨Z1752,(R Z5206 u126 126),Z1752,Z1752⟩,⟨(R u112 Z2484 112),Z6282,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z384,Z3735,Z7300,Z384⟩,⟨(R Z1124 u94 94),(R (R Z4743 u78 78) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1924,(R (R (R Z5486 u91 91) u109 109) u126 126),Z1924,Z1924⟩,⟨(R Z2691 u60 60),Z6578,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z595,(R Z3993 u78 78),Z7484,Z595⟩,⟨Z1288,(R (R Z4824 u78 78) u126 126),Z1288,Z1288⟩,⟨(R u112 Z2067 112),Z5756,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2881 u64 64),Z6782,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3325,Z7017,(R u68 (R u65 Z64 65) 68)⟩,⟨Z749,(R Z4239 u120 120),Z7843,Z749⟩,⟨(R u32 Z1562 32),(R Z5013 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u124 Z2276 124),Z6108,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R Z275 u78 78),Z3538,Z7177,(R Z275 u78 78)⟩,⟨(R u4 Z973 4),(R Z4586 u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1790,(R Z5303 u120 120),Z1790,Z1790⟩,⟨(R u128 (R u112 Z2500 112) 128),Z6332,(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩⟩,⟨⟨Z459,Z3789,Z7367,Z459⟩,⟨Z1156,(R Z4763 u78 78),Z1156,Z1156⟩,⟨Z1963,(R Z5551 u109 109),Z1963,Z1963⟩,⟨(R u53 Z2736 53),Z6642,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4020 u78 78) u109 109),Z7584,(R (R Z648 u78 78) u109 109)⟩,⟨Z1338,(R (R Z4855 u78 78) u120 120),Z1338,Z1338⟩,⟨Z2147,Z5802,Z2147,Z2147⟩,⟨(R u121 Z2934 121),Z6826,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3375,Z7053,(R u4 Z152 4)⟩,⟨(R u112 Z793 112),(R Z4298 u120 120),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z5050 u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2354,Z6174,Z2354,Z2354⟩⟩,⟨⟨Z316,Z3614,Z7212,Z316⟩,⟨(R u68 Z1012 68),(R (R Z4645 u109 109) u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),(R Z5372 u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2583,Z6394,Z2583,Z2583⟩⟩,⟨⟨Z515,Z3861,Z7420,Z515⟩,⟨Z1179,(R (R Z4783 u78 78) u127 127),Z1179,Z1179⟩,⟨Z1986,(R Z5671 u127 127),Z1986,Z1986⟩,⟨Z2753,Z6702,Z2753,Z2753⟩⟩,⟨⟨Z665,Z4052,Z7657,Z665⟩,⟨(R Z1418 u60 60),(R (R Z4877 u78 78) u109 109),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2179,(R (R Z5859 u120 120) u127 127),Z2179,Z2179⟩,⟨(R u57 Z2954 57),Z6885,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u128 (R u124 Z3084 124) 128),Z6925,(R u1 Z8 1)⟩,⟨Z717,Z4122,Z7724,Z717⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z4922 u91 91),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2222,Z6010,Z2222,Z2222⟩⟩,⟨⟨(R u68 Z174 68),Z3430,Z7103,(R u68 Z174 68)⟩,⟨Z897,(R (R Z4368 u91 91) u127 127),Z897,Z897⟩,⟨Z1706,(R Z5163 u126 126),Z1706,Z1706⟩,⟨Z2419,Z6246,Z2419,Z2419⟩⟩,⟨⟨(R u4 Z352 4),Z3691,Z7283,(R u4 Z352 4)⟩,⟨(R u30 Z1087 30),(R (R Z4730 u126 126) u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1871,(R (R Z5430 u91 91) u127 127),Z1871,Z1871⟩,⟨Z2659,Z6482,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z564 4),(R Z3959 u120 120),Z7464,(R u4 Z564 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4808 u78 78) u91 91),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2028,(R Z5721 u120 120),Z2028,Z2028⟩,⟨(R u53 Z2818 53),Z6758,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3179 u64 64),Z6966,(R u65 Z29 65)⟩,⟨Z737,(R Z4176 u120 120),Z7819,Z737⟩,⟨(R u30 Z1518 30),Z4993,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2242,Z6068,Z2242,Z2242⟩⟩,⟨⟨Z225,Z3491,Z7158,Z225⟩,⟨Z940,(R Z4509 u127 127),Z940,Z940⟩,⟨Z1762,(R (R Z5220 u91 91) u126 126),Z1762,Z1762⟩,⟨(R u128 (R u112 Z2488 112) 128),Z6298,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩⟩,⟨⟨(R u1 Z398 1),Z3741,Z7304,(R u1 Z398 1)⟩,⟨(R Z1128 u94 94),(R (R Z4749 u78 78) u126 126),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1939,(R (R Z5498 u91 91) u127 127),Z1939,Z1939⟩,⟨(R u124 Z2701 124),Z6590,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z609,(R Z4001 u78 78),Z7518,Z609⟩,⟨(R u30 Z1300 30),(R Z4840 u78 78),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u57 Z2086 57),(R Z5762 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2914 57),Z6787,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3335,Z7024,(R u4 (R u1 Z90 1) 4)⟩,⟨Z754,(R Z4250 u127 127),Z754,Z754⟩,⟨Z1566,(R Z5025 u120 120),Z1566,Z1566⟩,⟨(R u112 Z2281 112),Z6122,(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨(R Z280 u78 78),Z3566,Z7184,(R Z280 u78 78)⟩,⟨(R u4 Z982 4),(R Z4607 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1799,(R (R Z5312 u126 126) u127 127),Z1799,Z1799⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6340,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z466,Z3803,Z7385,Z466⟩,⟨Z1161,(R Z4768 u78 78),Z1161,Z1161⟩,⟨Z1969,(R (R Z5564 u109 109) u126 126),Z1969,Z1969⟩,⟨(R u117 Z2740 117),Z6658,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z653,(R Z4032 u78 78),Z7602,Z653⟩,⟨Z1346,(R (R Z4860 u78 78) u109 109),Z1346,Z1346⟩,⟨Z2154,(R (R Z5812 u120 120) u126 126),Z2154,Z2154⟩,⟨(R u121 Z2938 121),Z6853,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3384,Z7062,(R u4 Z156 4)⟩,⟨(R u1 Z828 1),(R Z4310 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u32 Z1611 32),(R Z5058 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2358,Z6186,Z2358,Z2358⟩⟩,⟨⟨Z323,Z3639,Z7229,Z323⟩,⟨Z1023,Z4676,Z1023,Z1023⟩,⟨(R u4 Z1833 4),(R Z5381 u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2600,Z6418,Z2600,Z2600⟩⟩,⟨⟨Z526,Z3874,Z7430,Z526⟩,⟨(R u32 Z1184 32),(R Z4788 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2003,(R (R Z5685 u109 109) u126 126),Z2003,Z2003⟩,⟨(R u53 Z2757 53),Z6725,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u30 Z669 30),Z4068,Z7674,(R u30 Z669 30)⟩,⟨Z1447,(R (R (R Z4882 u78 78) u109 109) u127 127),Z1447,Z1447⟩,⟨Z2184,(R (R Z5868 u126 126) u127 127),Z2184,Z2184⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6898,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 (R u124 Z3091 124) 128),Z6929,(R u1 Z12 1)⟩,⟨Z721,Z4134,Z7784,Z721⟩,⟨(R u30 Z1506 30),(R Z4948 u120 120),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2228,Z6030,Z2228,Z2228⟩⟩,⟨⟨(R u1 Z186 1),Z3446,Z7120,(R u1 Z186 1)⟩,⟨Z905,Z4398,Z905,Z905⟩,⟨Z1734,(R (R Z5171 u109 109) u127 127),Z1734,Z1734⟩,⟨(R u112 Z2432 112),Z6262,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u68 Z366 68),Z3713,Z7288,(R u68 Z366 68)⟩,⟨Z1099,(R Z4734 u78 78),Z1099,Z1099⟩,⟨(R u53 Z1888 53),(R Z5454 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2665,Z6506,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z580 68),(R Z3979 u78 78),Z7474,(R u68 Z580 68)⟩,⟨(R u57 Z1250 57),(R Z4814 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2046,(R (R Z5730 u109 109) u126 126),Z2046,Z2046⟩,⟨(R u53 Z2822 53),Z6764,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3233 u64 64),Z6976,(R u65 Z33 65)⟩,⟨Z741,(R Z4194 u91 91),Z7825,Z741⟩,⟨(R u32 Z1554 32),Z5002,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2266 u60 60),Z6082,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z250,Z3498,Z7163,Z250⟩,⟨Z950,(R Z4539 u120 120),Z950,Z950⟩,⟨Z1770,(R Z5256 u126 126),Z1770,Z1770⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6314,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩⟩,⟨⟨(R u65 Z422 65),Z3763,Z7329,(R u65 Z422 65)⟩,⟨Z1135,(R (R Z4753 u78 78) u91 91),Z1135,Z1135⟩,⟨Z1948,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1948,Z1948⟩,⟨(R u53 Z2721 53),Z6606,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z620,(R Z4008 u78 78),Z7558,Z620⟩,⟨Z1316,(R (R Z4845 u78 78) u120 120),Z1316,Z1316⟩,⟨(R u121 Z2112 121),(R Z5778 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2922 57),Z6791,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3351,Z7034,(R u68 (R u65 Z116 65) 68)⟩,⟨Z758,(R Z4255 u91 91),Z758,Z758⟩,⟨Z1570,(R (R Z5032 u109 109) u120 120),Z1570,Z1570⟩,⟨Z2299,Z6142,Z2299,Z2299⟩⟩,⟨⟨Z291,Z3581,Z7191,Z291⟩,⟨(R u4 Z989 4),(R Z4616 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1808,(R (R Z5326 u91 91) u127 127),Z1808,Z1808⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6366,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z487 u78 78),Z3827,Z7395,(R Z487 u78 78)⟩,⟨Z1167,(R Z4773 u78 78),Z1167,Z1167⟩,⟨Z1973,(R Z5579 u126 126),Z1973,Z1973⟩,⟨(R u117 Z2744 117),Z6674,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z657,(R (R Z4036 u78 78) u120 120),Z7634,Z657⟩,⟨Z1355,(R (R Z4866 u78 78) u126 126),Z1355,Z1355⟩,⟨Z2166,(R (R Z5826 u109 109) u126 126),Z2166,Z2166⟩,⟨(R u121 Z2942 121),Z6866,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3390,Z7071,(R u68 Z161 68)⟩,⟨(R u65 Z849 65),(R Z4322 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5071 u126 126),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2368,Z6206,Z2368,Z2368⟩⟩,⟨⟨Z330,Z3645,Z7243,Z330⟩,⟨(R u117 Z1053 117),(R Z4686 u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1838 4),(R (R Z5395 u109 109) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2608,Z6434,Z2608,Z2608⟩⟩,⟨⟨(R Z543 u91 91),Z3878,Z7439,(R Z543 u91 91)⟩,⟨(R u32 Z1190 32),(R Z4793 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2009,(R Z5701 u127 127),Z2009,Z2009⟩,⟨(R u53 Z2761 53),Z6732,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z705,Z4088,Z7680,Z705⟩,⟨Z1459,(R (R Z4893 u78 78) u127 127),Z1459,Z1459⟩,⟨Z2188,Z5958,Z2188,Z2188⟩,⟨(R u121 Z2982 121),Z6905,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R u124 Z3097 124) 128),Z6937,(R u1 Z16 1)⟩,⟨Z725,Z4153,Z7804,Z725⟩,⟨(R u30 Z1510 30),(R (R Z4958 u91 91) u109 109),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2234,Z6040,Z2234,Z2234⟩⟩,⟨⟨(R u65 Z206 65),Z3467,Z7141,(R u65 Z206 65)⟩,⟨Z914,(R Z4414 u126 126),Z914,Z914⟩,⟨Z1744,(R Z5186 u127 127),Z1744,Z1744⟩,⟨(R (R Z2453 u109 109) u127 127),Z6274,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩⟩,⟨⟨(R u68 Z373 68),Z3727,Z7295,(R u68 Z373 68)⟩,⟨Z1115,(R Z4739 u78 78),Z1115,Z1115⟩,⟨(R u117 Z1907 117),(R (R Z5472 u91 91) u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2670,Z6522,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z587 68),(R Z3985 u78 78),Z7479,(R u68 Z587 68)⟩,⟨(R u121 Z1271 121),(R (R Z4818 u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2058 112),(R (R Z5748 u120 120) u126 126),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2857 u120 120) u127 127),Z6775,(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3317,Z6986,(R u4 (R u1 Z38 1) 4)⟩,⟨Z745,Z4206,Z7835,Z745⟩,⟨(R u32 Z1558 32),(R Z5008 u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2270,Z6092,Z2270,Z2270⟩⟩,⟨⟨Z257,Z3505,Z7168,Z257⟩,⟨(R Z967 u91 91),Z4566,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1782,(R Z5283 u126 126),Z1782,Z1782⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6324,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩⟩,⟨⟨(R u65 Z430 65),Z3780,Z7340,(R u65 Z430 65)⟩,⟨Z1151,(R Z4758 u78 78),Z1151,Z1151⟩,⟨Z1957,Z5533,Z1957,Z1957⟩,⟨(R u53 Z2726 53),Z6622,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z637,(R Z4013 u78 78),Z7573,Z637⟩,⟨Z1330,(R Z4850 u78 78),Z1330,Z1330⟩,⟨(R u121 Z2125 121),(R (R Z5788 u126 126) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),Z6820,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3357,Z7044,(R u4 Z144 4)⟩,⟨(R u32 Z770 32),Z4274,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1593,(R Z5043 u120 120),Z1593,Z1593⟩,⟨Z2320,Z6158,Z2320,Z2320⟩⟩,⟨⟨Z304,Z3591,Z7197,Z304⟩,⟨(R u68 Z1004 68),(R (R Z4634 u109 109) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1816,(R Z5361 u126 126),Z1816,Z1816⟩,⟨Z2576,Z6378,Z2576,Z2576⟩⟩,⟨⟨(R Z492 u78 78),Z3835,Z7408,(R Z492 u78 78)⟩,⟨Z1175,(R Z4778 u78 78),Z1175,Z1175⟩,⟨Z1977,(R Z5661 u126 126),Z1977,Z1977⟩,⟨(R u117 Z2749 117),Z6689,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z661,(R (R Z4044 u78 78) u126 126),Z7641,Z661⟩,⟨Z1366,(R Z4871 u78 78),Z1366,Z1366⟩,⟨Z2173,(R (R (R Z5834 u109 109) u120 120) u127 127),Z2173,Z2173⟩,⟨Z2946,Z6875,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3417,Z7076,(R u68 Z165 68)⟩,⟨Z864,(R Z4345 u91 91),Z864,Z864⟩,⟨Z1659,(R Z5086 u126 126),Z1659,Z1659⟩,⟨Z2401,Z6220,Z2401,Z2401⟩⟩,⟨⟨(R u4 Z335 4),Z3671,Z7262,(R u4 Z335 4)⟩,⟨(R u117 Z1062 117),(R Z4704 u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1854 68),(R Z5411 u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2623,Z6458,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z548 4),Z3882,Z7454,(R u4 Z548 4)⟩,⟨(R u32 Z1200 32),(R (R Z4798 u78 78) u127 127),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2016,Z5708,Z2016,Z2016⟩,⟨(R u117 Z2789 117),Z6739,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z709,Z4100,Z7702,Z709⟩,⟨Z1487,(R (R (R Z4899 u78 78) u120 120) u126 126),Z1487,Z1487⟩,⟨Z2198,Z5974,Z2198,Z2198⟩,⟨(R u57 Z3012 57),Z6911,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 (R u121 Z3028 121) 124),Z6917,(R u1 Z5 1)⟩,⟨Z714,(R Z4116 u126 126),Z7715,Z714⟩,⟨(R Z1498 u94 94),(R Z4917 u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2212,Z5998,Z2212,Z2212⟩⟩,⟨⟨(R u68 Z171 68),Z3425,Z7084,(R u68 Z171 68)⟩,⟨Z890,(R (R Z4362 u91 91) u126 126),Z890,Z890⟩,⟨(R u65 Z1698 65),(R Z5136 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2416,Z6236,Z2416,Z2416⟩⟩,⟨⟨(R u4 Z346 4),Z3684,Z7279,(R u4 Z346 4)⟩,⟨Z1070,(R (R Z4716 u120 120) u126 126),Z1070,Z1070⟩,⟨(R u68 Z1863 68),(R Z5422 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2645,Z6474,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z560 4),Z3930,Z7459,(R u4 Z560 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z4804 u78 78) u91 91),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2025,(R Z5717 u109 109),Z2025,Z2025⟩,⟨(R u53 Z2809 53),Z6745,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u57 (R u53 Z3122 53) 57),Z6943,(R u65 Z24 65)⟩,⟨Z734,Z4171,Z7812,Z734⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z4977 u126 126),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2239,Z6054,Z2239,Z2239⟩⟩,⟨⟨(R u65 Z214 65),Z3475,Z7150,(R u65 Z214 65)⟩,⟨Z926,(R Z4499 u120 120),Z926,Z926⟩,⟨Z1755,(R Z5208 u91 91),Z1755,Z1755⟩,⟨(R u112 Z2485 112),Z6284,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z387,Z3737,Z7301,Z387⟩,⟨Z1125,(R Z4745 u78 78),Z1125,Z1125⟩,⟨Z1926,(R (R (R Z5487 u91 91) u109 109) u127 127),Z1926,Z1926⟩,⟨(R u124 Z2694 124),Z6582,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z599,(R Z3994 u78 78),Z7486,Z599⟩,⟨(R u30 Z1293 30),(R (R Z4825 u78 78) u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u112 Z2071 112),(R Z5757 u120 120),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2883 u64 64),Z6784,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3327,Z7018,(R u68 (R u65 Z65 65) 68)⟩,⟨Z751,(R Z4240 u120 120),Z7844,Z751⟩,⟨(R u32 Z1563 32),(R Z5019 u126 126),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u124 Z2278 124),Z6110,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R Z276 u78 78),Z3539,Z7179,(R Z276 u78 78)⟩,⟨(R u4 Z976 4),(R Z4590 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1793,(R Z5305 u126 126),Z1793,Z1793⟩,⟨(R u112 Z2502 112),Z6334,(R u112 Z2502 112),(R u112 Z2502 112)⟩⟩,⟨⟨Z461,Z3794,Z7373,Z461⟩,⟨Z1157,(R (R Z4764 u78 78) u120 120),Z1157,Z1157⟩,⟨Z1965,(R Z5555 u120 120),Z1965,Z1965⟩,⟨(R u117 Z2737 117),Z6646,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4025 u78 78),Z7585,(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1339 u94 94),(R (R Z4857 u78 78) u126 126),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2148,(R Z5805 u126 126),Z2148,Z2148⟩,⟨(R u121 Z2935 121),Z6835,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3376,Z7056,(R u4 Z153 4)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4305 u126 126),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R (R Z5052 u120 120) u126 126),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2355,Z6176,Z2355,Z2355⟩⟩,⟨⟨Z317,Z3619,Z7220,Z317⟩,⟨(R u68 Z1013 68),(R (R Z4647 u109 109) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),Z5373,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2585,Z6402,Z2585,Z2585⟩⟩,⟨⟨Z517,Z3866,Z7423,Z517⟩,⟨Z1180,(R (R Z4784 u78 78) u91 91),Z1180,Z1180⟩,⟨Z1995,(R Z5672 u109 109),Z1995,Z1995⟩,⟨(R u53 Z2754 53),Z6713,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u30 Z666 30),Z4056,Z7661,(R u30 Z666 30)⟩,⟨(R u124 Z1435 124),(R (R Z4878 u78 78) u109 109),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2180,(R (R Z5862 u126 126) u127 127),Z2180,Z2180⟩,⟨(R u57 Z2955 57),Z6886,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u124 Z3085 124) 128),Z6926,(R u1 Z9 1)⟩,⟨Z718,Z4124,Z7727,Z718⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z4935 u126 126),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨Z2224,Z6014,Z2224,Z2224⟩⟩,⟨⟨Z175,Z3441,Z7107,Z175⟩,⟨Z899,Z4374,Z899,Z899⟩,⟨Z1712,(R Z5164 u127 127),Z1712,Z1712⟩,⟨Z2420,Z6250,Z2420,Z2420⟩⟩,⟨⟨(R u4 Z353 4),Z3692,Z7284,(R u4 Z353 4)⟩,⟨Z1088,(R (R Z4731 u126 126) u127 127),Z1088,Z1088⟩,⟨(R u53 Z1874 53),(R Z5445 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2660,Z6486,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z566 4),(R Z3966 u126 126),Z7465,(R u4 Z566 4)⟩,⟨Z1235,(R (R (R Z4809 u78 78) u91 91) u120 120),Z1235,Z1235⟩,⟨Z2029,(R Z5723 u126 126),Z2029,Z2029⟩,⟨(R u53 Z2819 53),Z6759,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3230,Z6967,(R u65 Z30 65)⟩,⟨Z738,(R Z4181 u126 126),Z7821,Z738⟩,⟨(R u30 Z1519 30),(R Z4994 u109 109),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R (R Z2263 u48 48) u60 60),Z6070,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩⟩,⟨⟨Z228,Z3493,Z7159,Z228⟩,⟨Z941,Z4517,Z941,Z941⟩,⟨Z1763,(R (R Z5221 u91 91) u127 127),Z1763,Z1763⟩,⟨(R u112 Z2489 112),Z6302,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u65 Z415 65),Z3743,Z7305,(R u65 Z415 65)⟩,⟨Z1129,(R (R Z4750 u78 78) u127 127),Z1129,Z1129⟩,⟨Z1942,(R (R Z5501 u91 91) u126 126),Z1942,Z1942⟩,⟨(R u124 Z2706 124),Z6592,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z615,(R Z4002 u78 78),Z7536,Z615⟩,⟨Z1302,(R (R Z4841 u78 78) u109 109),Z1302,Z1302⟩,⟨(R u57 Z2089 57),(R (R Z5766 u109 109) u126 126),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2917 57),Z6788,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3337,Z7027,(R u4 (R u1 Z91 1) 4)⟩,⟨Z755,(R Z4251 u127 127),Z755,Z755⟩,⟨Z1567,(R Z5027 u126 126),Z1567,Z1567⟩,⟨(R u124 Z2284 124),Z6126,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z281,Z3574,Z7185,Z281⟩,⟨(R u4 Z984 4),(R Z4608 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1802,(R Z5313 u91 91),Z1802,Z1802⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6342,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z470,Z3806,Z7388,Z470⟩,⟨Z1163,(R (R Z4769 u78 78) u91 91),Z1163,Z1163⟩,⟨Z1970,(R (R Z5565 u109 109) u127 127),Z1970,Z1970⟩,⟨(R u117 Z2741 117),Z6660,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z654,(R (R Z4033 u78 78) u120 120),Z7615,Z654⟩,⟨Z1347,(R Z4862 u78 78),Z1347,Z1347⟩,⟨Z2159,(R (R Z5813 u120 120) u127 127),Z2159,Z2159⟩,⟨(R u121 Z2939 121),Z6859,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3385,Z7064,(R u4 Z157 4)⟩,⟨(R u65 Z840 65),(R Z4314 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1612 32),(R Z5065 u109 109),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2365,Z6198,Z2365,Z2365⟩⟩,⟨⟨Z327,Z3641,Z7234,Z327⟩,⟨(R u53 Z1027 53),(R Z4678 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),(R Z5386 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2602,Z6422,Z2602,Z2602⟩⟩,⟨⟨Z532,Z3875,Z7431,Z532⟩,⟨Z1186,(R Z4789 u78 78),Z1186,Z1186⟩,⟨Z2004,(R (R Z5686 u109 109) u127 127),Z2004,Z2004⟩,⟨(R u53 Z2758 53),Z6727,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z670,Z4076,Z7675,Z670⟩,⟨(R u30 Z1450 30),(R Z4889 u78 78),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2185,(R (R (R Z5871 u120 120) u126 126) u127 127),Z2185,Z2185⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6901,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u124 Z3092 124),Z6933,(R u1 Z13 1)⟩,⟨Z722,Z4142,Z7788,Z722⟩,⟨(R u30 Z1507 30),(R Z4950 u126 126),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2230,Z6034,Z2230,Z2230⟩⟩,⟨⟨(R u1 Z192 1),Z3460,Z7123,(R u1 Z192 1)⟩,⟨Z908,(R Z4406 u120 120),Z908,Z908⟩,⟨Z1735,(R Z5181 u126 126),Z1735,Z1735⟩,⟨(R u112 Z2434 112),Z6266,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u68 Z367 68),Z3719,Z7290,(R u68 Z367 68)⟩,⟨Z1103,(R Z4735 u78 78),Z1103,Z1103⟩,⟨(R u53 Z1891 53),(R (R Z5462 u91 91) u126 126),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2666,Z6510,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z581 68),(R Z3980 u78 78),Z7475,(R u68 Z581 68)⟩,⟨(R u57 Z1251 57),(R Z4815 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2052 u48 48),(R (R Z5731 u109 109) u127 127),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2844 117),Z6767,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3234 u64 64),Z6978,(R u65 Z34 65)⟩,⟨Z742,(R Z4195 u91 91),Z7827,Z742⟩,⟨(R u32 Z1555 32),Z5003,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6086,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩⟩,⟨⟨Z251,Z3500,Z7164,Z251⟩,⟨Z956,(R Z4545 u126 126),Z956,Z956⟩,⟨Z1773,(R Z5260 u109 109),Z1773,Z1773⟩,⟨(R u112 Z2493 112),Z6316,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨(R u65 Z424 65),Z3775,Z7332,(R u65 Z424 65)⟩,⟨Z1137,(R Z4754 u78 78),Z1137,Z1137⟩,⟨Z1949,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1949,Z1949⟩,⟨(R u53 Z2722 53),Z6610,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z621,(R Z4009 u78 78),Z7561,Z621⟩,⟨Z1317,(R (R Z4847 u78 78) u126 126),Z1317,Z1317⟩,⟨(R u121 Z2117 121),(R Z5782 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2926 57),Z6814,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3352,Z7037,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z761 32),Z4259,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1571,(R (R Z5034 u109 109) u126 126),Z1571,Z1571⟩,⟨Z2316,Z6146,Z2316,Z2316⟩⟩,⟨⟨Z301,Z3585,Z7193,Z301⟩,⟨(R u4 Z990 4),(R Z4617 u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1813,(R Z5336 u120 120),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6368,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z488 u78 78),Z3828,Z7398,(R Z488 u78 78)⟩,⟨Z1169,(R Z4774 u78 78),Z1169,Z1169⟩,⟨Z1974,(R (R Z5582 u120 120) u126 126),Z1974,Z1974⟩,⟨(R u117 Z2745 117),Z6676,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4041 u78 78) u126 126),Z7637,(R u30 Z658 30)⟩,⟨Z1358,(R (R Z4867 u78 78) u127 127),Z1358,Z1358⟩,⟨Z2167,(R (R Z5830 u109 109) u126 126),Z2167,Z2167⟩,⟨(R u121 Z2943 121),Z6870,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3412,Z7073,(R u68 Z162 68)⟩,⟨(R u65 Z851 65),(R Z4330 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5072 u127 127),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R Z2374 u48 48),Z6210,(R Z2374 u48 48),(R Z2374 u48 48)⟩⟩,⟨⟨Z332,Z3647,Z7244,Z332⟩,⟨(R u117 Z1056 117),(R Z4694 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1848 68),(R Z5406 u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2610,Z6438,Z2610,Z2610⟩⟩,⟨⟨(R Z544 u91 91),Z3879,Z7440,(R Z544 u91 91)⟩,⟨(R u32 Z1191 32),(R Z4794 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2010,(R (R Z5703 u120 120) u126 126),Z2010,Z2010⟩,⟨(R u53 Z2763 53),Z6733,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z706,(R Z4089 u109 109),Z7682,Z706⟩,⟨Z1473,(R (R Z4894 u78 78) u120 120),Z1473,Z1473⟩,⟨Z2189,Z5962,Z2189,Z2189⟩,⟨Z2999,Z6906,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u124 Z3098 124),Z6939,(R u1 Z17 1)⟩,⟨Z728,Z4154,Z7805,Z728⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z4960 u91 91),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2235,Z6042,Z2235,Z2235⟩⟩,⟨⟨(R u65 Z207 65),Z3469,Z7142,(R u65 Z207 65)⟩,⟨Z915,(R Z4418 u127 127),Z915,Z915⟩,⟨Z1746,(R (R Z5188 u120 120) u126 126),Z1746,Z1746⟩,⟨(R u112 Z2481 112),Z6276,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u68 Z377 68),Z3729,Z7296,(R u68 Z377 68)⟩,⟨Z1118,(R Z4740 u78 78),Z1118,Z1118⟩,⟨(R u117 Z1909 117),(R (R Z5473 u91 91) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2672,Z6526,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z589 68),(R Z3987 u78 78),Z7480,(R u68 Z589 68)⟩,⟨(R u121 Z1279 121),(R Z4820 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2060,(R (R Z5752 u126 126) u127 127),Z2060,Z2060⟩,⟨Z2865,Z6776,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3319,Z6989,(R u4 (R u1 Z39 1) 4)⟩,⟨Z746,Z4214,Z7837,Z746⟩,⟨(R u32 Z1559 32),(R Z5010 u126 126),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u124 Z2271 124),Z6094,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z258,Z3506,Z7170,Z258⟩,⟨(R Z968 u91 91),(R Z4574 u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1787,(R Z5287 u109 109),Z1787,Z1787⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6326,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩⟩,⟨⟨(R u65 Z431 65),Z3784,Z7349,(R u65 Z431 65)⟩,⟨Z1153,(R Z4759 u78 78),Z1153,Z1153⟩,⟨Z1959,(R Z5534 u109 109),Z1959,Z1959⟩,⟨(R u53 Z2728 53),Z6630,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z639,(R Z4016 u78 78),Z7574,Z639⟩,⟨(R Z1335 u94 94),(R (R Z4851 u78 78) u109 109),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2131 u109 109),(R (R Z5792 u109 109) u120 120),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2931 121),Z6821,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3359,Z7048,(R u4 Z145 4)⟩,⟨(R u32 Z772 32),Z4278,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5045 u126 126),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2321,Z6162,Z2321,Z2321⟩⟩,⟨⟨Z306,Z3595,Z7198,Z306⟩,⟨(R u68 Z1006 68),(R (R Z4641 u109 109) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1817,Z5363,Z1817,Z1817⟩,⟨Z2580,Z6382,Z2580,Z2580⟩⟩,⟨⟨Z493,Z3837,Z7411,Z493⟩,⟨Z1176,(R Z4779 u78 78),Z1176,Z1176⟩,⟨Z1981,Z5663,Z1981,Z1981⟩,⟨(R u117 Z2750 117),Z6690,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u30 Z662 30),(R (R Z4045 u78 78) u127 127),Z7654,(R u30 Z662 30)⟩,⟨Z1394,(R (R Z4872 u78 78) u120 120),Z1394,Z1394⟩,⟨Z2175,(R (R (R Z5837 u109 109) u126 126) u127 127),Z2175,Z2175⟩,⟨(R u57 Z2951 57),Z6878,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3418,Z7077,(R u68 Z166 68)⟩,⟨Z879,(R Z4346 u91 91),Z879,Z879⟩,⟨(R u1 Z1663 1),(R Z5087 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2412,Z6222,Z2412,Z2412⟩⟩,⟨⟨(R u4 Z339 4),Z3674,Z7268,(R u4 Z339 4)⟩,⟨(R u117 Z1064 117),(R Z4706 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1857 68),(R (R Z5413 u120 120) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2634,Z6460,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z551 4),Z3883,Z7455,(R u4 Z551 4)⟩,⟨Z1205,(R (R Z4799 u78 78) u91 91),Z1205,Z1205⟩,⟨Z2021,(R Z5709 u109 109),Z2021,Z2021⟩,⟨(R (R Z2805 u120 120) u126 126),Z6741,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨Z710,Z4104,Z7707,Z710⟩,⟨Z1490,(R (R (R Z4900 u78 78) u120 120) u127 127),Z1490,Z1490⟩,⟨Z2199,Z5978,Z2199,Z2199⟩,⟨(R u57 Z3013 57),Z6912,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z3039 121),Z6921,(R u1 Z6 1)⟩,⟨Z715,(R Z4118 u127 127),Z7720,Z715⟩,⟨Z1499,(R Z4919 u126 126),Z1499,Z1499⟩,⟨Z2215,Z6002,Z2215,Z2215⟩⟩,⟨⟨(R u68 Z172 68),Z3427,Z7091,(R u68 Z172 68)⟩,⟨Z891,(R (R Z4366 u91 91) u127 127),Z891,Z891⟩,⟨(R u65 Z1700 65),(R Z5146 u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2417,Z6238,Z2417,Z2417⟩⟩,⟨⟨(R u4 Z347 4),Z3689,Z7280,(R u4 Z347 4)⟩,⟨Z1076,(R (R Z4719 u120 120) u127 127),Z1076,Z1076⟩,⟨(R u68 Z1864 68),(R (R Z5423 u91 91) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2649,Z6478,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z561 4),Z3954,Z7462,(R u4 Z561 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z4805 u78 78) u91 91) u109 109),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2026,Z5719,Z2026,Z2026⟩,⟨(R u53 Z2810 53),Z6748,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 (R u53 Z3123 53) 57),Z6944,(R u65 Z25 65)⟩,⟨Z735,(R Z4174 u120 120),Z7813,Z735⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z4978 u127 127),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨Z2240,Z6058,Z2240,Z2240⟩⟩,⟨⟨(R u65 Z218 65),Z3488,Z7154,(R u65 Z218 65)⟩,⟨Z935,(R Z4505 u126 126),Z935,Z935⟩,⟨Z1760,(R Z5217 u91 91),Z1760,Z1760⟩,⟨(R u128 (R u112 Z2486 112) 128),Z6286,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩⟩,⟨⟨(R u1 Z389 1),Z3738,Z7302,(R u1 Z389 1)⟩,⟨(R Z1126 u94 94),(R Z4746 u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1935,(R Z5494 u91 91),Z1935,Z1935⟩,⟨Z2696,Z6586,Z2696,Z2696⟩⟩,⟨⟨Z602,(R Z3995 u78 78),Z7508,Z602⟩,⟨(R u30 Z1294 30),(R Z4838 u78 78),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2079 u120 120),(R Z5759 u126 126),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z2884 u64 64),Z6785,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3331,Z7019,Z88⟩,⟨Z752,(R Z4245 u126 126),Z7846,Z752⟩,⟨Z1564,(R Z5021 u109 109),Z1564,Z1564⟩,⟨(R u112 Z2279 112),Z6114,(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨Z277,Z3540,Z7181,Z277⟩,⟨(R u4 Z978 4),(R Z4592 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1796,(R (R Z5308 u120 120) u126 126),Z1796,Z1796⟩,⟨Z2507,Z6336,Z2507,Z2507⟩⟩,⟨⟨Z462,Z3799,Z7379,Z462⟩,⟨Z1158,(R (R Z4766 u78 78) u126 126),Z1158,Z1158⟩,⟨Z1966,(R Z5557 u126 126),Z1966,Z1966⟩,⟨(R u117 Z2738 117),Z6654,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4028 u78 78),Z7586,(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1340 u94 94),(R (R Z4858 u78 78) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2149,(R Z5809 u126 126),Z2149,Z2149⟩,⟨(R u121 Z2936 121),Z6836,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3380,Z7057,(R u4 Z154 4)⟩,⟨Z811,(R Z4306 u126 126),Z811,Z811⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5053 u120 120) u127 127),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2356,Z6178,Z2356,Z2356⟩⟩,⟨⟨Z321,Z3620,Z7223,Z321⟩,⟨(R u68 Z1015 68),(R (R Z4648 u109 109) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),Z5376,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2598,Z6406,Z2598,Z2598⟩⟩,⟨⟨Z518,Z3868,Z7425,Z518⟩,⟨Z1181,(R Z4785 u78 78),Z1181,Z1181⟩,⟨Z1998,Z5675,Z1998,Z1998⟩,⟨(R u53 Z2755 53),Z6716,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z667,Z4060,Z7663,Z667⟩,⟨(R u124 Z1436 124),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2182,(R (R Z5864 u120 120) u126 126),Z2182,Z2182⟩,⟨(R u57 Z2956 57),Z6892,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 (R u124 Z3089 124) 128),Z6927,(R u1 Z10 1)⟩,⟨Z719,Z4126,Z7730,Z719⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z4936 u127 127),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2225,Z6018,Z2225,Z2225⟩⟩,⟨⟨(R u1 Z176 1),Z3443,Z7114,(R u1 Z176 1)⟩,⟨Z901,Z4382,Z901,Z901⟩,⟨Z1718,(R Z5167 u109 109),Z1718,Z1718⟩,⟨Z2421,Z6258,Z2421,Z2421⟩⟩,⟨⟨(R u68 Z361 68),Z3696,Z7285,(R u68 Z361 68)⟩,⟨(R u30 Z1090 30),(R (R Z4732 u126 126) u127 127),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u53 Z1879 53),(R (R Z5446 u91 91) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2661,Z6498,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z574 68),(R Z3976 u78 78),Z7470,(R u68 Z574 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,(R Z5724 u127 127),Z2030,Z2030⟩,⟨(R u53 Z2820 53),Z6760,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3231,Z6971,(R u65 Z31 65)⟩,⟨Z739,(R Z4182 u126 126),Z7823,Z739⟩,⟨(R u30 Z1520 30),(R Z5000 u126 126),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R Z2264 u48 48),Z6074,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨Z248,Z3495,Z7160,Z248⟩,⟨Z942,Z4520,Z942,Z942⟩,⟨Z1764,(R Z5233 u126 126),Z1764,Z1764⟩,⟨(R u128 (R u112 Z2490 112) 128),Z6304,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩⟩,⟨⟨(R u65 Z418 65),Z3754,Z7317,(R u65 Z418 65)⟩,⟨Z1132,(R Z4751 u78 78),Z1132,Z1132⟩,⟨Z1945,(R (R Z5502 u91 91) u127 127),Z1945,Z1945⟩,⟨(R u124 Z2707 124),Z6594,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z618,(R Z4004 u78 78),Z7542,Z618⟩,⟨(R u30 Z1305 30),(R Z4843 u78 78),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u57 Z2095 57),(R (R Z5767 u109 109) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z6789,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3339,Z7028,(R u4 (R u1 Z92 1) 4)⟩,⟨Z756,(R Z4252 u127 127),Z756,Z756⟩,⟨Z1568,(R Z5028 u127 127),Z1568,Z1568⟩,⟨(R u124 (R u112 Z2285 112) 124),Z6134,(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩⟩,⟨⟨Z289,Z3575,Z7186,Z289⟩,⟨(R u4 Z986 4),(R Z4613 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1803,(R Z5318 u91 91),Z1803,Z1803⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6350,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z476,Z3823,Z7389,Z476⟩,⟨Z1164,(R Z4770 u78 78),Z1164,Z1164⟩,⟨Z1971,Z5572,Z1971,Z1971⟩,⟨(R u117 Z2742 117),Z6662,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4034 u78 78) u120 120),Z7625,(R u30 Z655 30)⟩,⟨Z1349,(R Z4863 u78 78),Z1349,Z1349⟩,⟨Z2160,(R (R Z5816 u126 126) u127 127),Z2160,Z2160⟩,⟨(R u121 Z2940 121),Z6860,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3386,Z7065,(R u4 Z158 4)⟩,⟨(R u65 Z843 65),(R Z4315 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1614 32),Z5068,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2366,Z6200,Z2366,Z2366⟩⟩,⟨⟨Z328,Z3642,Z7235,Z328⟩,⟨(R u53 Z1038 53),(R Z4679 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1836 4),(R Z5388 u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2605,Z6426,Z2605,Z2605⟩⟩,⟨⟨(R Z540 u91 91),Z3876,Z7435,(R Z540 u91 91)⟩,⟨(R u32 Z1187 32),(R Z4790 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2007,(R Z5696 u126 126),Z2007,Z2007⟩,⟨(R u53 Z2759 53),Z6728,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u30 Z671 30),Z4080,Z7678,(R u30 Z671 30)⟩,⟨(R u30 Z1453 30),(R (R Z4890 u78 78) u120 120),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2186,Z5947,Z2186,Z2186⟩,⟨(R u121 Z2980 121),Z6902,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u128 (R u124 Z3095 124) 128),Z6934,(R u1 Z14 1)⟩,⟨Z723,Z4143,Z7791,Z723⟩,⟨(R u30 Z1508 30),(R Z4951 u127 127),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2232,Z6036,Z2232,Z2232⟩⟩,⟨⟨(R u1 Z193 1),Z3462,Z7124,(R u1 Z193 1)⟩,⟨Z911,(R Z4407 u120 120),Z911,Z911⟩,⟨Z1738,(R Z5182 u127 127),Z1738,Z1738⟩,⟨(R u112 Z2436 112),Z6270,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u68 Z371 68),Z3725,Z7293,(R u68 Z371 68)⟩,⟨Z1108,(R (R Z4736 u78 78) u91 91),Z1108,Z1108⟩,⟨(R u117 Z1900 117),(R (R Z5465 u91 91) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2667,Z6514,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z583 68),(R Z3982 u78 78),Z7476,(R u68 Z583 68)⟩,⟨(R u121 Z1268 121),(R Z4816 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2055 u48 48),(R Z5742 u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2845 117),Z6768,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3235 u64 64),Z6979,(R u4 (R u1 Z36 1) 4)⟩,⟨Z743,Z4198,Z7833,Z743⟩,⟨(R u32 Z1556 32),(R Z5004 u109 109),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2268 u48 48) u60 60),Z6088,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩⟩,⟨⟨Z253,Z3501,Z7165,Z253⟩,⟨(R Z964 u91 91),(R Z4548 u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1776,(R Z5266 u126 126),Z1776,Z1776⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6318,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩⟩,⟨⟨(R u65 Z427 65),Z3776,Z7334,(R u65 Z427 65)⟩,⟨Z1146,(R Z4756 u78 78),Z1146,Z1146⟩,⟨Z1951,(R Z5530 u126 126),Z1951,Z1951⟩,⟨(R u53 Z2724 53),Z6614,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z622,(R Z4010 u78 78),Z7567,Z622⟩,⟨Z1328,(R (R Z4848 u78 78) u127 127),Z1328,Z1328⟩,⟨(R u121 Z2119 121),(R (R Z5784 u120 120) u126 126),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2928 57),Z6815,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3353,Z7038,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z764 32),Z4266,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1572,(R (R Z5035 u109 109) u127 127),Z1572,Z1572⟩,⟨Z2318,Z6150,Z2318,Z2318⟩⟩,⟨⟨Z302,Z3586,Z7195,Z302⟩,⟨(R u68 Z999 68),(R Z4620 u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1814,(R Z5338 u126 126),Z1814,Z1814⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6370,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z490,Z3829,Z7399,Z490⟩,⟨Z1172,(R Z4775 u78 78),Z1172,Z1172⟩,⟨Z1975,(R (R Z5586 u126 126) u127 127),Z1975,Z1975⟩,⟨(R u117 Z2747 117),Z6678,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z659,(R (R Z4042 u78 78) u126 126),Z7639,Z659⟩,⟨Z1363,(R (R Z4868 u78 78) u109 109),Z1363,Z1363⟩,⟨Z2169,(R (R Z5831 u109 109) u127 127),Z2169,Z2169⟩,⟨(R u121 Z2944 121),Z6871,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3413,Z7074,(R u68 Z163 68)⟩,⟨(R u65 Z854 65),(R Z4334 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1623 32),Z5074,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u112 Z2385 112),Z6214,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z333,Z3649,Z7245,Z333⟩,⟨(R u117 Z1058 117),(R Z4695 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1851 68),(R Z5407 u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2611,Z6442,Z2611,Z2611⟩⟩,⟨⟨(R Z545 u91 91),Z3880,Z7441,(R Z545 u91 91)⟩,⟨Z1192,(R (R Z4795 u78 78) u120 120),Z1192,Z1192⟩,⟨Z2012,(R (R Z5704 u120 120) u127 127),Z2012,Z2012⟩,⟨(R u117 Z2785 117),Z6736,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z707,(R Z4091 u109 109),Z7683,Z707⟩,⟨Z1484,(R (R Z4896 u78 78) u126 126),Z1484,Z1484⟩,⟨Z2194,Z5966,Z2194,Z2194⟩,⟨(R u57 Z3010 57),Z6908,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3102 124),Z6940,(R u1 Z18 1)⟩,⟨Z731,(R Z4158 u109 109),Z7806,Z731⟩,⟨(R u32 (R u30 Z1512 30) 32),(R (R Z4964 u91 91) u126 126),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2236,Z6044,Z2236,Z2236⟩⟩,⟨⟨(R u65 Z208 65),Z3470,Z7147,(R u65 Z208 65)⟩,⟨Z916,(R Z4419 u127 127),Z916,Z916⟩,⟨Z1749,(R (R Z5189 u120 120) u127 127),Z1749,Z1749⟩,⟨(R u112 Z2482 112),Z6278,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u68 Z378 68),Z3732,Z7298,(R u68 Z378 68)⟩,⟨Z1121,(R Z4741 u78 78),Z1121,Z1121⟩,⟨(R u117 Z1913 117),(R Z5476 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2678,Z6570,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z590 68),(R Z3988 u78 78),Z7481,(R u68 Z590 68)⟩,⟨(R u121 Z1280 121),(R Z4821 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2061 112),(R Z5753 u109 109),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2878,Z6780,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3321,Z7005,(R u68 (R u65 Z62 65) 68)⟩,⟨Z747,Z4218,Z7838,Z747⟩,⟨(R u32 Z1560 32),(R Z5011 u127 127),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 Z2273 112),Z6102,(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨Z264,Z3522,Z7173,Z264⟩,⟨(R Z969 u91 91),(R Z4581 u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1788,(R (R Z5290 u109 109) u126 126),Z1788,Z1788⟩,⟨(R u112 Z2498 112),Z6328,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨Z436,Z3786,Z7350,Z436⟩,⟨Z1154,(R (R Z4760 u78 78) u109 109),Z1154,Z1154⟩,⟨Z1961,(R Z5540 u126 126),Z1961,Z1961⟩,⟨(R u53 Z2729 53),Z6634,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4017 u78 78) u109 109),Z7575,(R Z646 u78 78)⟩,⟨(R Z1336 u94 94),(R Z4853 u78 78),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2136,(R (R Z5794 u109 109) u126 126),Z2136,Z2136⟩,⟨(R u121 Z2932 121),Z6823,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3372,Z7049,(R u4 Z150 4)⟩,⟨(R Z780 u48 48),(R Z4282 u109 109),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5046 u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2348,Z6170,Z2348,Z2348⟩⟩,⟨⟨Z307,Z3596,Z7199,Z307⟩,⟨(R u68 Z1008 68),(R (R Z4642 u109 109) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,(R Z5365 u109 109),Z1818,Z1818⟩,⟨Z2581,Z6386,Z2581,Z2581⟩⟩,⟨⟨Z512,Z3839,Z7414,Z512⟩,⟨Z1177,(R (R Z4780 u78 78) u120 120),Z1177,Z1177⟩,⟨Z1982,(R Z5664 u109 109),Z1982,Z1982⟩,⟨(R u117 Z2751 117),Z6692,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z663,(R (R Z4046 u78 78) u127 127),Z7655,Z663⟩,⟨(R u32 Z1395 32),(R (R Z4874 u78 78) u126 126),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2177,(R Z5855 u126 126),Z2177,Z2177⟩,⟨(R u57 Z2952 57),Z6879,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3420,Z7078,(R u68 Z168 68)⟩,⟨Z885,(R (R Z4354 u91 91) u120 120),Z885,Z885⟩,⟨(R u65 Z1689 65),(R (R Z5100 u91 91) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2413,Z6224,Z2413,Z2413⟩⟩,⟨⟨(R u4 Z340 4),Z3675,Z7269,(R u4 Z340 4)⟩,⟨(R u117 Z1065 117),(R Z4708 u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1859 68),(R (R Z5414 u120 120) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2635,Z6462,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z554 4),Z3884,Z7456,(R u4 Z554 4)⟩,⟨Z1209,(R (R Z4801 u78 78) u91 91),Z1209,Z1209⟩,⟨Z2022,(R Z5713 u120 120),Z2022,Z2022⟩,⟨Z2806,Z6742,Z2806,Z2806⟩⟩,⟨⟨Z711,(R Z4107 u120 120),Z7708,Z711⟩,⟨(R Z1495 u94 94),(R (R (R Z4903 u78 78) u126 126) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2200,Z5982,Z2200,Z2200⟩,⟨(R u57 Z3014 57),Z6913,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 (R u124 Z3083 124) 128),Z6923,(R u1 Z7 1)⟩,⟨Z716,(R Z4120 u127 127),Z7723,Z716⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z4920 u127 127),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2220,Z6006,Z2220,Z2220⟩⟩,⟨⟨(R u68 Z173 68),Z3428,Z7092,(R u68 Z173 68)⟩,⟨Z895,(R (R Z4367 u91 91) u127 127),Z895,Z895⟩,⟨(R u65 Z1703 65),(R Z5157 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2418,Z6242,Z2418,Z2418⟩⟩,⟨⟨(R u4 Z351 4),Z3690,Z7281,(R u4 Z351 4)⟩,⟨Z1079,(R (R Z4729 u126 126) u127 127),Z1079,Z1079⟩,⟨Z1865,(R (R Z5429 u91 91) u126 126),Z1865,Z1865⟩,⟨Z2658,Z6481,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z563 4),(R Z3958 u120 120),Z7463,(R u4 Z563 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4807 u78 78) u91 91),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2027,Z5720,Z2027,Z2027⟩,⟨(R u53 Z2817 53),Z6749,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 (R u117 Z3149 117) 121),Z6956,(R u65 Z28 65)⟩,⟨Z736,(R Z4175 u120 120),Z7818,Z736⟩,⟨(R u30 Z1517 30),Z4992,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2241,Z6066,Z2241,Z2241⟩⟩,⟨⟨(R u65 Z219 65),Z3489,Z7155,(R u65 Z219 65)⟩,⟨Z938,(R Z4506 u126 126),Z938,Z938⟩,⟨Z1761,(R (R Z5218 u91 91) u120 120),Z1761,Z1761⟩,⟨(R u112 Z2487 112),Z6294,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u1 Z392 1),Z3739,Z7303,(R u1 Z392 1)⟩,⟨(R Z1127 u94 94),(R (R Z4747 u78 78) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1937,(R (R Z5497 u91 91) u126 126),Z1937,Z1937⟩,⟨(R u124 Z2700 124),Z6588,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z603,(R Z3996 u78 78),Z7514,Z603⟩,⟨(R u30 Z1299 30),(R Z4839 u78 78),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2083,(R Z5760 u127 127),Z2083,Z2083⟩,⟨(R Z2885 u64 64),Z6786,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3333,Z7023,(R u4 (R u1 Z89 1) 4)⟩,⟨Z753,(R Z4247 u126 126),Z7849,Z753⟩,⟨Z1565,Z5023,Z1565,Z1565⟩,⟨(R u124 (R u112 Z2280 112) 124),Z6118,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩⟩,⟨⟨(R Z279 u78 78),Z3550,Z7182,(R Z279 u78 78)⟩,⟨(R u4 Z980 4),(R Z4606 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1797,(R (R Z5309 u120 120) u127 127),Z1797,Z1797⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6338,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z464,Z3801,Z7384,Z464⟩,⟨Z1160,(R (R Z4767 u78 78) u127 127),Z1160,Z1160⟩,⟨Z1968,(R Z5558 u127 127),Z1968,Z1968⟩,⟨(R u117 Z2739 117),Z6657,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4029 u78 78),Z7601,(R Z651 u109 109)⟩,⟨Z1343,(R Z4859 u78 78),Z1343,Z1343⟩,⟨Z2151,(R Z5810 u127 127),Z2151,Z2151⟩,⟨(R u121 Z2937 121),Z6852,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3382,Z7059,(R u4 Z155 4)⟩,⟨(R u1 Z814 1),(R Z4307 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R Z5056 u126 126) u127 127),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2357,Z6182,Z2357,Z2357⟩⟩,⟨⟨Z322,Z3637,Z7224,Z322⟩,⟨(R u68 Z1016 68),Z4674,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),(R Z5380 u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2599,Z6414,Z2599,Z2599⟩⟩,⟨⟨Z523,Z3873,Z7428,Z523⟩,⟨Z1182,(R Z4787 u78 78),Z1182,Z1182⟩,⟨Z2001,(R Z5678 u126 126),Z2001,Z2001⟩,⟨(R u53 Z2756 53),Z6719,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u30 Z668 30),Z4067,Z7664,(R u30 Z668 30)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z4881 u78 78) u109 109) u126 126),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2183,(R (R Z5865 u120 120) u127 127),Z2183,Z2183⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6897,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 (R u124 Z3090 124) 128),Z6928,(R u1 Z11 1)⟩,⟨Z720,(R Z4130 u91 91),Z7779,Z720⟩,⟨(R u30 Z1505 30),Z4938,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2226,Z6022,Z2226,Z2226⟩⟩,⟨⟨(R u1 Z180 1),Z3445,Z7115,(R u1 Z180 1)⟩,⟨Z903,(R Z4391 u109 109),Z903,Z903⟩,⟨Z1729,(R (R Z5170 u109 109) u126 126),Z1729,Z1729⟩,⟨(R Z2423 u48 48),Z6260,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u68 Z365 68),Z3710,Z7287,(R u68 Z365 68)⟩,⟨(R u30 Z1093 30),(R Z4733 u78 78),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u53 Z1885 53),(R (R Z5452 u91 91) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2663,Z6502,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z577 68),(R Z3977 u78 78),Z7471,(R u68 Z577 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2033,(R (R Z5728 u109 109) u120 120),Z2033,Z2033⟩,⟨(R u53 Z2821 53),Z6761,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3232 u64 64),Z6973,(R u65 Z32 65)⟩,⟨Z740,(R Z4187 u127 127),Z7824,Z740⟩,⟨Z1553,(R Z5001 u127 127),Z1553,Z1553⟩,⟨(R (R Z2265 u48 48) u60 60),Z6078,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩⟩,⟨⟨Z249,Z3496,Z7161,Z249⟩,⟨Z947,(R Z4524 u109 109),Z947,Z947⟩,⟨Z1765,(R Z5234 u127 127),Z1765,Z1765⟩,⟨(R u112 Z2491 112),Z6306,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u65 Z421 65),Z3756,Z7328,(R u65 Z421 65)⟩,⟨Z1134,(R Z4752 u78 78),Z1134,Z1134⟩,⟨Z1947,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1947,Z1947⟩,⟨(R Z2715 u120 120),Z6602,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z619,(R Z4005 u78 78),Z7549,Z619⟩,⟨Z1312,(R Z4844 u78 78),Z1312,Z1312⟩,⟨(R u57 Z2100 57),(R Z5777 u126 126),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2921 57),Z6790,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3341,Z7031,(R u68 (R u65 Z115 65) 68)⟩,⟨Z757,(R Z4254 u91 91),Z757,Z757⟩,⟨Z1569,(R Z5030 u109 109),Z1569,Z1569⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6138,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩⟩,⟨⟨Z290,Z3577,Z7190,Z290⟩,⟨(R u4 Z987 4),(R Z4614 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,(R (R Z5325 u91 91) u126 126),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6358,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z482,Z3826,Z7392,Z482⟩,⟨Z1165,(R Z4772 u78 78),Z1165,Z1165⟩,⟨Z1972,(R Z5575 u126 126),Z1972,Z1972⟩,⟨(R u117 Z2743 117),Z6666,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z656,(R (R Z4035 u78 78) u120 120),Z7627,Z656⟩,⟨Z1352,(R (R Z4864 u78 78) u120 120),Z1352,Z1352⟩,⟨Z2161,(R Z5823 u109 109),Z2161,Z2161⟩,⟨(R u121 Z2941 121),Z6865,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3388,Z7070,(R u68 Z160 68)⟩,⟨(R u65 Z845 65),(R Z4321 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5069 u120 120),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2367,Z6202,Z2367,Z2367⟩⟩,⟨⟨Z329,Z3644,Z7241,Z329⟩,⟨Z1044,(R Z4685 u126 126),Z1044,Z1044⟩,⟨(R u4 Z1837 4),(R Z5389 u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2607,Z6430,Z2607,Z2607⟩⟩,⟨⟨Z541,Z3877,Z7438,Z541⟩,⟨Z1189,(R (R Z4791 u78 78) u109 109),Z1189,Z1189⟩,⟨Z2008,(R Z5697 u127 127),Z2008,Z2008⟩,⟨(R u53 Z2760 53),Z6731,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u30 Z672 30),Z4084,Z7679,(R u30 Z672 30)⟩,⟨(R u30 Z1455 30),(R (R Z4892 u78 78) u126 126),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2187,Z5954,Z2187,Z2187⟩,⟨(R u121 Z2981 121),Z6904,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R u124 Z3096 124) 128),Z6935,(R u1 Z15 1)⟩,⟨Z724,Z4150,Z7803,Z724⟩,⟨(R u30 Z1509 30),(R Z4952 u91 91),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2233,Z6038,Z2233,Z2233⟩⟩,⟨⟨(R u65 Z202 65),Z3465,Z7125,(R u65 Z202 65)⟩,⟨Z913,(R Z4413 u126 126),Z913,Z913⟩,⟨Z1743,(R Z5185 u126 126),Z1743,Z1743⟩,⟨Z2445,Z6272,Z2445,Z2445⟩⟩,⟨⟨(R u68 Z372 68),Z3726,Z7294,(R u68 Z372 68)⟩,⟨Z1114,(R Z4737 u78 78),Z1114,Z1114⟩,⟨(R u117 Z1903 117),(R (R Z5471 u91 91) u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2669,Z6518,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z586 68),(R Z3984 u78 78),Z7477,(R u68 Z586 68)⟩,⟨(R u121 Z1270 121),(R Z4817 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2056 u48 48),(R Z5746 u127 127),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2848 117),Z6770,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3237,Z6985,(R u4 (R u1 Z37 1) 4)⟩,⟨Z744,Z4199,Z7834,Z744⟩,⟨(R u32 Z1557 32),Z5007,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2269 112),Z6090,(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨Z254,Z3503,Z7167,Z254⟩,⟨Z966,(R Z4549 u127 127),Z966,Z966⟩,⟨Z1777,(R Z5275 u126 126),Z1777,Z1777⟩,⟨(R u112 Z2495 112),Z6322,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u65 Z428 65),Z3778,Z7339,(R u65 Z428 65)⟩,⟨Z1150,(R Z4757 u78 78),Z1150,Z1150⟩,⟨Z1954,(R Z5531 u127 127),Z1954,Z1954⟩,⟨(R u53 Z2725 53),Z6618,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z623,(R Z4012 u78 78),Z7572,Z623⟩,⟨Z1329,(R Z4849 u78 78),Z1329,Z1329⟩,⟨(R u121 Z2123 121),(R (R Z5785 u120 120) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z6818,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3355,Z7042,(R u4 Z143 4)⟩,⟨(R u32 Z766 32),Z4270,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1573,Z5042,Z1573,Z1573⟩,⟨Z2319,Z6154,Z2319,Z2319⟩⟩,⟨⟨Z303,Z3589,Z7196,Z303⟩,⟨(R u68 Z1002 68),(R Z4626 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1815,(R Z5339 u127 127),Z1815,Z1815⟩,⟨Z2560,Z6374,Z2560,Z2560⟩⟩,⟨⟨(R Z491 u78 78),Z3830,Z7402,(R Z491 u78 78)⟩,⟨Z1174,(R (R Z4776 u78 78) u109 109),Z1174,Z1174⟩,⟨Z1976,(R Z5655 u109 109),Z1976,Z1976⟩,⟨(R u117 Z2748 117),Z6682,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4043 u78 78) u126 126),Z7640,(R u30 Z660 30)⟩,⟨Z1364,(R Z4870 u78 78),Z1364,Z1364⟩,⟨Z2171,(R (R (R Z5833 u109 109) u120 120) u126 126),Z2171,Z2171⟩,⟨(R u121 Z2945 121),Z6874,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3415,Z7075,(R u68 Z164 68)⟩,⟨Z859,(R (R Z4338 u91 91) u109 109),Z859,Z859⟩,⟨(R (R u32 Z1631 32) u64 64),Z5077,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R (R (R Z2399 u78 78) u109 109) u126 126),Z6218,(R (R (R Z2399 u78 78) u109 109) u126 126),(R (R (R Z2399 u78 78) u109 109) u126 126)⟩⟩,⟨⟨Z334,Z3651,Z7261,Z334⟩,⟨(R u117 Z1059 117),(R Z4701 u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1853 68),(R Z5410 u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2613,Z6450,Z2613,Z2613⟩⟩,⟨⟨Z546,Z3881,Z7453,Z546⟩,⟨(R u32 Z1197 32),(R (R Z4797 u78 78) u126 126),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2013,(R (R Z5707 u126 126) u127 127),Z2013,Z2013⟩,⟨(R u117 Z2786 117),Z6737,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z708,(R Z4092 u109 109),Z7701,Z708⟩,⟨Z1485,(R (R Z4897 u78 78) u127 127),Z1485,Z1485⟩,⟨Z2196,Z5970,Z2196,Z2196⟩,⟨(R u57 Z3011 57),Z6910,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 (R u53 Z3110 53) 57),Z6941,(R u65 Z20 65)⟩,⟨Z732,Z4167,Z7809,Z732⟩,⟨(R u32 (R u30 Z1513 30) 32),(R (R Z4965 u91 91) u127 127),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2237,Z6046,Z2237,Z2237⟩⟩,⟨⟨(R u65 Z212 65),Z3471,Z7148,(R u65 Z212 65)⟩,⟨Z917,Z4474,Z917,Z917⟩,⟨Z1750,(R (R Z5192 u126 126) u127 127),Z1750,Z1750⟩,⟨(R u128 (R u112 Z2483 112) 128),Z6280,(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩⟩,⟨⟨(R u68 Z379 68),Z3733,Z7299,(R u68 Z379 68)⟩,⟨(R Z1123 u94 94),(R Z4742 u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1919 u109 109),(R (R Z5479 u91 91) u126 126),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2690 u60 60),Z6574,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z3990 u78 78) u91 91),Z7483,(R u68 Z592 68)⟩,⟨(R Z1282 u91 91),(R (R Z4822 u78 78) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u112 Z2065 112),Z5755,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2880 u64 64),Z6781,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3323,Z7006,(R u68 (R u65 Z63 65) 68)⟩,⟨Z748,(R Z4222 u109 109),Z7840,Z748⟩,⟨(R u32 Z1561 32),Z5012,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6106,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩⟩,⟨⟨Z270,Z3531,Z7176,Z270⟩,⟨Z970,(R Z4582 u126 126),Z970,Z970⟩,⟨Z1789,(R Z5301 u126 126),Z1789,Z1789⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6330,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩⟩,⟨⟨Z440,Z3787,Z7366,Z440⟩,⟨Z1155,(R Z4762 u78 78),Z1155,Z1155⟩,⟨Z1962,(R Z5549 u126 126),Z1962,Z1962⟩,⟨(R u53 Z2735 53),Z6638,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4018 u78 78) u109 109),Z7576,(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1337 u94 94),(R Z4854 u78 78),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2145,(R (R Z5795 u109 109) u127 127),Z2145,Z2145⟩,⟨(R u121 Z2933 121),Z6825,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3373,Z7050,(R u4 Z151 4)⟩,⟨(R u112 Z791 112),Z4290,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z5049 u126 126),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨Z2353,Z6172,Z2353,Z2353⟩⟩,⟨⟨Z315,Z3613,Z7200,Z315⟩,⟨(R u68 Z1010 68),(R (R Z4644 u109 109) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),(R Z5371 u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2582,Z6390,Z2582,Z2582⟩⟩,⟨⟨Z514,Z3854,Z7419,Z514⟩,⟨Z1178,(R (R Z4782 u78 78) u126 126),Z1178,Z1178⟩,⟨Z1984,(R Z5670 u126 126),Z1984,Z1984⟩,⟨(R u117 Z2752 117),Z6694,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4048 u78 78) u127 127),Z7656,(R u30 Z664 30)⟩,⟨(R u32 Z1399 32),(R (R Z4875 u78 78) u127 127),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2178,(R Z5856 u127 127),Z2178,Z2178⟩,⟨(R u57 Z2953 57),Z6884,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3422,Z7079,(R u68 Z169 68)⟩,⟨Z887,(R (R Z4355 u91 91) u120 120),Z887,Z887⟩,⟨(R u65 Z1692 65),(R (R Z5101 u91 91) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2414,Z6226,Z2414,Z2414⟩⟩,⟨⟨(R u4 Z341 4),Z3682,Z7274,(R u4 Z341 4)⟩,⟨(R u117 Z1067 117),(R (R Z4713 u120 120) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1860 68),(R (R Z5417 u126 126) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2637,Z6466,Z2637,Z2637⟩⟩,⟨⟨(R u4 Z555 4),Z3885,Z7457,(R u4 Z555 4)⟩,⟨Z1211,(R (R Z4802 u78 78) u91 91),Z1211,Z1211⟩,⟨Z2023,(R Z5715 u126 126),Z2023,Z2023⟩,⟨(R u53 Z2807 53),Z6743,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z712,(R Z4108 u120 120),Z7712,Z712⟩,⟨(R Z1496 u94 94),Z4912,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2207,Z5986,Z2207,Z2207⟩,⟨(R u57 Z3015 57),Z6914,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40529 ok40529)
