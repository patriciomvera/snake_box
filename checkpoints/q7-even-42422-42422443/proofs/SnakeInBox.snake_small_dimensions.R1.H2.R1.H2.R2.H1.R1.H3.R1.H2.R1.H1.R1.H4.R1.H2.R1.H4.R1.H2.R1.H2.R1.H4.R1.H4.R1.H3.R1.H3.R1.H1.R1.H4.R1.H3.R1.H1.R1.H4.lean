import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s33316 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490127) (lf 114362497499206) (lf 155653)) (node (lf 8412526040113556504708) (lf 136348368355448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436448781) (lf 918833286070501428) (lf 5436448781) (lf 5436448781)) (node (lf 811051) (lf 1022425978204897318) (lf 811051) (lf 811051))) (node (node (lf 1384593) (lf 3441023) (lf 1384593) (lf 1384593)) (node (lf 11142328842871013457958) (lf 131948912001052) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8855446076609906966728) (lf 1026932871938129996) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057660081) (lf 81373255860236) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879587985) (lf 138546786844677) (lf 11879587985) (lf 11879587985)) (node (lf 2023575) (lf 1135001672419213342) (lf 2023575) (lf 2023575)) (node (lf 12691900407449987383320) (lf 1080989263351119972) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2039929) (lf 84672327663636) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 112159246467148) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681079912863791333380) (lf 9297969755648862617644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678058756990325784612) (lf 15234924564) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178773) (lf 999889287967440928) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 138546786844700) (lf 3825606697) (lf 3825606697)) (node (lf 44535523106831) (lf 9150611980239078457396) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 1022420481854636088) (lf 1663147) (lf 1663147))) (node (node (lf 10403045515) (lf 98964972404764) (lf 10403045515) (lf 10403045515)) (node (lf 16174686377) (lf 1008919572671741980) (lf 16174686377) (lf 16174686377)) (node (lf 16443449541) (lf 8855473095452583051340) (lf 16443449541) (lf 16443449541)) (node (lf 679987) (lf 96766418878476) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 1135001673158066220) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 6040272926) (lf 16711622837) (lf 16711622837)) (node (lf 9150593986187843141784) (lf 1022401787203895308) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9187586568371679461560) (lf 999913476418306068) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4093878299) (lf 1117005966346223694) (lf 4093878299) (lf 4093878299)) (node (lf 127007486189767) (lf 1080958476085837868) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777063) (lf 1044959918186889238) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244321) (lf 14899478560) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1220741) (lf 3506535) (lf 1220741) (lf 1220741)) (node (lf 3959808043) (lf 98959536537628) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125297862) (lf 1117004865827602490) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177901) (lf 1044959921273897028) (lf 16175177901) (lf 16175177901))) (node (node (lf 918813498284261508) (lf 125351036682245) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864357) (lf 125351037190172) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 1080977168723214414) (lf 65426780905495) (lf 65426780905495)) (node (lf 1728691) (lf 6051225688587089690638) (lf 1728691) (lf 1728691))) (node (node (lf 118207768879251) (lf 98964972453940) (lf 118207768879251) (lf 118207768879251)) (node (lf 68723570860061) (lf 117653784674334) (lf 68723570860061) (lf 68723570860061)) (node (lf 15034212566) (lf 1130485979371716622) (lf 15034212566) (lf 15034212566)) (node (lf 1139548161054703804) (lf 999902481436082198) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 53328528793629) (lf 125353251864666) (lf 53328528793629) (lf 53328528793629)) (node (lf 7047028805) (lf 918833285130780718) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738601) (lf 124809469181978) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457327) (lf 101166210285606) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335889) (lf 3252619) (lf 335889) (lf 335889)) (node (lf 103915460059277) (lf 963869282075574300) (lf 103915460059277) (lf 103915460059277)) (node (lf 101553901283135817486237712) (lf 1135033558256894010) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449731119) (lf 124809469689944) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731791) (lf 138547525812252) (lf 2214731791) (lf 2214731791)) (node (lf 9002839869819446395028) (lf 125352782102556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 1080990361923141722) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007269) (lf 101164599672846) (lf 2007269) (lf 2007269))) (node (node (lf 10805780631) (lf 117656804573242) (lf 10805780631) (lf 10805780631)) (node (lf 12685090993) (lf 125352782102558) (lf 12685090993) (lf 12685090993)) (node (lf 123709958062240) (lf 15234875406) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211529) (lf 91269800181786) (lf 3211529) (lf 3211529))) (node (node (lf 11476967587) (lf 1035953267547095140) (lf 11476967587) (lf 11476967587)) (node (lf 6107537483) (lf 1080987063388209198) (lf 6107537483) (lf 6107537483)) (node (lf 136905372803241) (lf 138003608764448) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522875) (lf 107764488110136) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548871) (lf 3293521) (lf 127557308317776) (lf 548871)) (node (lf 88859811084653856798556166) (lf 3087253532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082829) (lf 918833288486420532) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941731) (lf 15235072038) (lf 1941731) (lf 1941731))) (node (node (lf 1646761) (lf 9059926021) (lf 1646761) (lf 1646761)) (node (lf 26941189365801) (lf 927853678659469340) (lf 26941189365801) (lf 26941189365801)) (node (lf 8855446076609906933904) (lf 112158642487372) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8892402629997261095088) (lf 6936669403027247153164) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1543675923) (lf 9060728862) (lf 1543675923) (lf 1543675923)) (node (lf 66524279119897) (lf 136347495284766) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564384921) (lf 9298240003512342544486) (lf 14564384921) (lf 14564384921)) (node (lf 13872496543863466164280) (lf 6936696429023057936404) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269898) (lf 1035940073407561804) (lf 1269898) (lf 1269898)) (node (lf 13758963909) (lf 1008900880973905964) (lf 13758963909) (lf 13758963909)) (node (lf 134705812644005) (lf 1022405086409916438) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293461) (lf 96767761055776) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3244381) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 94561892663324) (lf 11879653543) (lf 11879653543)) (node (lf 122609573945547) (lf 9150666023434607001652) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389533805) (lf 124809469427768) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624369291) (lf 3892543495) (lf 13624369291) (lf 13624369291)) (node (lf 3959857203) (lf 1117005965339246620) (lf 3959857203) (lf 3959857203)) (node (lf 134154915823812) (lf 9298239989218691383372) (lf 134154915823812) (lf 134154915823812)) (node (lf 2007267) (lf 107761535320076) (lf 2007267) (lf 2007267))) (node (node (lf 10182728842672787832836) (lf 112159112134702) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064422427) (lf 138546787074078) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510305309) (lf 1022413881831981068) (lf 6510305309) (lf 6510305309)) (node (lf 1024123) (lf 127553281785876) (lf 1024123) (lf 1024123))) (node (node (lf 2214830093) (lf 117656804606038) (lf 2214830093) (lf 2214830093)) (node (lf 7896134315035445444742) (lf 9298167914032467279916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394278) (lf 16845553686) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227941) (lf 6936768495413189017636) (lf 3227941) (lf 3227941)))) (node (node (node (lf 122887) (lf 3441003) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 117653515911196) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 123151745499194) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484301) (lf 1022435875957178438) (lf 16980484301) (lf 16980484301))) (node (node (lf 1171471) (lf 126452763508764) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 138546787336220) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110882003) (lf 1135024762163773526) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131109) (lf 8559982882616152113166) (lf 8121131109) (lf 8121131109))) (node (node (lf 1253401) (lf 1008905281503756340) (lf 1253401) (lf 1253401)) (node (lf 68723570745373) (lf 123151745499166) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 1130491476929937422) (lf 1843297) (lf 1843297)) (node (lf 210015244730478) (lf 108861718052886) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 10625473221738958618640) (lf 131950321729626) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13490512069) (lf 98964502642734) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404901) (lf 16845586458) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522869) (lf 114360350015526) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598057) (lf 3449251) (lf 598057) (lf 598057)) (node (lf 103915728511117) (lf 1035926877187244060) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573325) (lf 1135043453861691450) (lf 123709085573325) (lf 123709085573325)) (node (lf 131957436235982) (lf 127558584352872) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 3288473613) (lf 9060728860) (lf 3288473613) (lf 3288473613)) (node (lf 12416606359) (lf 126452293746716) (lf 12416606359) (lf 12416606359)) (node (lf 9076770979996205891734) (lf 8486529217773582450784) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 108861181181966) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 125353386082362) (lf 12416393365) (lf 12416393365)) (node (lf 103366442483872) (lf 131949851967518) (lf 103366442483872) (lf 103366442483872)) (node (lf 827491) (lf 1022401787740766228) (lf 827491) (lf 827491)) (node (lf 3326217) (lf 999902481704517658) (lf 3326217) (lf 3326217))) (node (node (lf 88253503491431971867082756) (lf 1135032459349426276) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893214411) (lf 1135039055815114798) (lf 13893214411) (lf 13893214411)) (node (lf 9150634525732254580904) (lf 1022408385884373028) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195205) (lf 118759604551736) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 113254932398108) (lf 1384489) (lf 1384489)) (node (lf 1062963875027697860) (lf 1026919677798596660) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1958115) (lf 1022431476434206768) (lf 1958115) (lf 1958115))) (node (node (lf 1812045835) (lf 126452897726469) (lf 1812045835) (lf 1812045835)) (node (lf 11215841098488869093392) (lf 1026932871938015260) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761491) (lf 9150593979034708475980) (lf 1761491) (lf 1761491)) (node (lf 974965) (lf 6936696424625011425292) (lf 974965) (lf 974965))) (node (node (lf 10134659219) (lf 94566925942828) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289616048152) (lf 963869282075574302) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 1135033558391292006) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456473) (lf 999889287162134548) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18143888236557) (lf 1117004866834595916) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 1135001672419328044) (lf 1630279) (lf 1630279)) (node (lf 8707908163813707907236) (lf 1022413882503069718) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227927) (lf 999902482107170848) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 94564040146972) (lf 12416524453) (lf 12416524453)) (node (lf 131406606508239) (lf 1116991672091082804) (lf 131406606508239) (lf 131406606508239)) (node (lf 7315693645) (lf 1022425979681292348) (lf 7315693645) (lf 7315693645))) (node (node (lf 80999653353768227677749252) (lf 113254932381701) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170915) (lf 1008923970718318620) (lf 12148170915) (lf 12148170915)) (node (lf 134154513055892) (lf 8486466157483194499150) (lf 134154513055892) (lf 134154513055892)) (node (lf 2023651) (lf 14899314700) (lf 2023651) (lf 2023651))) (node (node (lf 12147925139) (lf 8926216238) (lf 12147925139) (lf 12147925139)) (node (lf 94905178115550791936065562) (lf 1026932871938015262) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389402701) (lf 1022431474018287628) (lf 8389402701) (lf 8389402701)) (node (lf 2072827) (lf 6493974572352735019030) (lf 2072827) (lf 2072827))) (node (node (lf 4093878293) (lf 1026938371845161046) (lf 4093878293) (lf 4093878293)) (node (lf 8486466157489704943750) (lf 1035922480751755308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243941) (lf 1022408385213284378) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211559) (lf 103365099356196) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1171591) (lf 3375473) (lf 1171591) (lf 1171591)) (node (lf 59926672416781) (lf 126450682675228) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843434573) (lf 136347495645242) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523751535) (lf 15235334214) (lf 8523751535) (lf 8523751535))) (node (node (lf 81605370651179753903570950) (lf 131948911755271) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103916265447589) (lf 1080987063388209180) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 1026943867054456922) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564533) (lf 7969714093854136991758) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893719) (lf 1080962875541815348) (lf 5972893719) (lf 5972893719)) (node (lf 16980091053) (lf 136347495645214) (lf 16980091053) (lf 16980091053)) (node (lf 53332287299617) (lf 1022418280012775438) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227907) (lf 127553416003606) (lf 3227907) (lf 3227907))) (node (node (lf 15100813465) (lf 138547525812314) (lf 15100813465) (lf 15100813465)) (node (lf 14027399365) (lf 112158642372654) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803303) (lf 1022418281220735008) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277113) (lf 103365904662576) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1253511) (lf 3391869) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486564) (lf 98964502642716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178595473) (lf 8265069198701746569292) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510992432) (lf 15570108515) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5436219409) (lf 112159246352414) (lf 5436219409) (lf 5436219409)) (node (lf 12416508055) (lf 1135043453861691420) (lf 12416508055) (lf 12416508055)) (node (lf 53332287348809) (lf 8855473106447699329120) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800663) (lf 118756785979406) (lf 8523800663) (lf 8523800663))) (node (node (lf 14564139161) (lf 136348368306234) (lf 14564139161) (lf 14564139161)) (node (lf 13356277955) (lf 1135001672419229740) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 1022413882368851988) (lf 1876195) (lf 1876195)) (node (lf 3260685) (lf 108861986488346) (lf 3260685) (lf 3260685))) (node (node (lf 125906229436579) (lf 1135033558861054054) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893197963) (lf 98962086772788) (lf 13893197963) (lf 13893197963)) (node (lf 893027) (lf 1022425978070679588) (lf 893027) (lf 893027)) (node (lf 3342661) (lf 108864268189756) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 125351036698652) (lf 7046766631) (lf 7046766631)) (node (lf 1062962225558880396) (lf 98964502954036) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859787) (lf 11811971120) (lf 1859787) (lf 1859787))) (node (node (lf 9597722763) (lf 94566925828124) (lf 9597722763) (lf 9597722763)) (node (lf 132503030833321) (lf 1135019264605519900) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134419) (lf 8855464088253328293964) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 999889286625263628) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 1035922481221517356) (lf 10403111059) (lf 10403111059)) (node (lf 1515689) (lf 1116991671687872542) (lf 1515689) (lf 1515689)) (node (lf 16711885001) (lf 1135043453995942008) (lf 16711885001) (lf 16711885001)) (node (lf 136904835801273) (lf 96766955749396) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537051025429) (lf 963883579015348302) (lf 33537051025429) (lf 33537051025429)) (node (lf 98530627489893313900199942) (lf 8412634126500250615852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 1022431474689376278) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244315) (lf 999913477223612448) (lf 3244315) (lf 3244315)))) (node (node (node (lf 172037) (lf 3539301) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 1080958476085461020) (lf 15637881001) (lf 15637881001)) (node (lf 122609439694991) (lf 1008918473160097850) (lf 122609439694991) (lf 122609439694991)) (node (lf 7315497005) (lf 15235252284) (lf 7315497005) (lf 7315497005))) (node (node (lf 112709673787531) (lf 117656804573212) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 1117010363385823260) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 1135020364117262414) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056403) (lf 6493929531958414721038) (lf 2056403) (lf 2056403))) (node (node (lf 10256524826167014998022) (lf 131950321729582) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 33539064504349) (lf 112158642372638) (lf 33539064504349) (lf 33539064504349)) (node (lf 1567320846488928284) (lf 15234859020) (lf 1567320846488928284) (lf 1567320846488928284)) (node (lf 139105000128748) (lf 90170020102166) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 18144022421519) (lf 1117010364392734806) (lf 18144022421519) (lf 18144022421519)) (node (lf 5973286983) (lf 9298276000423524368428) (lf 5973286983) (lf 5973286983)) (node (lf 66527500754985) (lf 1130506870898262042) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375405) (lf 118758262374436) (lf 3375405) (lf 3375405)))) (node (node (node (lf 139271) (lf 3482023) (lf 139271) (lf 139271)) (node (lf 90673421238057828838834188) (lf 8456093724) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434513) (lf 1135030259721961530) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927759) (lf 1044959922079203408) (lf 7449927759) (lf 7449927759))) (node (node (lf 113259362508934) (lf 136348502523932) (lf 113259362508934) (lf 113259362508934)) (node (lf 134702322458773) (lf 1035953265466703900) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976631495) (lf 1080989262411497562) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114357) (lf 999889286759481358) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825475609) (lf 98964973010996) (lf 3825475609) (lf 3825475609)) (node (lf 1548449) (lf 123153758814238) (lf 1548449) (lf 1548449)) (node (lf 123710025113761) (lf 124809469083662) (lf 123710025113761) (lf 123710025113761)) (node (lf 3416479) (lf 999887088541499418) (lf 3416479) (lf 3416479))) (node (node (lf 2617548835) (lf 1026943869403299936) (lf 2617548835) (lf 2617548835)) (node (lf 15638077641) (lf 125351037190190) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803301) (lf 1022425977802244128) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 118759067680816) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253509) (lf 3539325) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488437388) (lf 6040272924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556881) (lf 9150548943038434689100) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074417) (lf 78074720927756) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940559) (lf 9060433950) (lf 14026940559) (lf 14026940559)) (node (lf 1466519) (lf 810742494416699422) (lf 1466519) (lf 1466519)) (node (lf 66526963769417) (lf 9298194966416557129828) (lf 66526963769417) (lf 66526963769417)) (node (lf 2040055) (lf 5903651739295679725588) (lf 2040055) (lf 2040055))) (node (node (lf 50031738724379) (lf 8926511162) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 8264952087519248678956) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1022431474555158548) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 14899429402) (lf 3244303) (lf 3244303))) (node (node (lf 125906229502117) (lf 1135039056553410672) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336231399437) (lf 1116991671687921716) (lf 42336231399437) (lf 42336231399437)) (node (lf 909411) (lf 15235055652) (lf 909411) (lf 909411)) (node (lf 3260743) (lf 127555966140476) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 14899789894) (lf 90119)) (node (lf 8412526040113757855876) (lf 138547391611004) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5167947789) (lf 8265060178308352278580) (lf 5167947789) (lf 5167947789)) (node (lf 614443) (lf 1022431475763118118) (lf 614443) (lf 614443))) (node (node (lf 1646737) (lf 3473791) (lf 1646737) (lf 1646737)) (node (lf 11142328842871013457934) (lf 136347495383068) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8265082710607389065360) (lf 1080976068271882316) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132506789224625) (lf 5682272791614206427148) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027071633) (lf 138546786844679) (lf 14027071633) (lf 14027071633)) (node (lf 1107986675349635222) (lf 94566456066078) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101272279) (lf 9298276031209849946212) (lf 15101272279) (lf 15101272279)) (node (lf 66528305946681) (lf 6051252713483388846100) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10403070090) (lf 1008918475643289676) (lf 10403070090) (lf 10403070090)) (node (lf 11953940559313576148996) (lf 810742499382820908) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076771388835266596) (lf 16845537300) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195157) (lf 90170691190816) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3473755) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 8455962652) (lf 7046832169) (lf 7046832169)) (node (lf 12322920481182758551622) (lf 9298185932829023305780) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9224444023323630321834) (lf 1022425979412856888) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476787339) (lf 98965106622492) (lf 11476787339) (lf 11476787339)) (node (lf 16174686353) (lf 1026933971449659420) (lf 16174686353) (lf 16174686353)) (node (lf 14564237461) (lf 9150621000632472748108) (lf 14564237461) (lf 14564237461)) (node (lf 111830139851395718072385586) (lf 999900281741705228) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7748434236364146507923) (lf 94566926499884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622825) (lf 123151745237022) (lf 16711622825) (lf 16711622825)) (node (lf 12765696388194831515674) (lf 1022405085738827788) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1121531562716496056) (lf 114359142055956) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 18143888187405) (lf 1135020364855738446) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393151171) (lf 1116987273641672748) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608413863) (lf 10067140630) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277089) (lf 127554087092256) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1351813) (lf 3309929) (lf 1351813) (lf 1351813)) (node (lf 11611234467) (lf 3892690972) (lf 11611234467) (lf 11611234467)) (node (lf 8191291231262545068174) (lf 1135019264605519930) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484325) (lf 15235317828) (lf 16980484325) (lf 16980484325))) (node (node (lf 7527046280383705464964) (lf 125353251864604) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538661720085) (lf 126450683035676) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419557713788998) (lf 9298276019115222040654) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9224480056518695862450) (lf 6493947546356924235790) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429659287) (lf 918833288956182580) (lf 14429659287) (lf 14429659287)) (node (lf 33538661785629) (lf 1026938369496236062) (lf 33538661785629) (lf 33538661785629)) (node (lf 15034212558) (lf 1022401787338113038) (lf 15034212558) (lf 15034212558)) (node (lf 1720444884832141422) (lf 103364159832086) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 53328528793625) (lf 125353386082394) (lf 53328528793625) (lf 53328528793625)) (node (lf 5973352521) (lf 98962086723630) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642313) (lf 138003608715290) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309873) (lf 103365233573926) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598033) (lf 3375481) (lf 598033) (lf 598033)) (node (lf 103915728511141) (lf 98962086723612) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553901350691461298454544) (lf 1117024657037197370) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194343) (lf 1044959922616074328) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473615) (lf 8455946245) (lf 3288473615) (lf 3288473615)) (node (lf 9002857884217955877012) (lf 1080990361923141660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 1117024657037197402) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443547829) (lf 999902480899211278) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393367) (lf 9060433978) (lf 12416393367) (lf 12416393367)) (node (lf 12685090977) (lf 1117019159478976542) (lf 12685090977) (lf 12685090977)) (node (lf 123709957996704) (lf 9530466318) (lf 123709957996704) (lf 123709957996704)) (node (lf 3227913) (lf 8560081968405024210970) (lf 3227913) (lf 3227913))) (node (node (lf 12013838499) (lf 1035953267681312868) (lf 12013838499) (lf 12013838499)) (node (lf 6107553867) (lf 123153758814254) (lf 6107553867) (lf 6107553867)) (node (lf 9150666052579048063176) (lf 1044959918857977888) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309885) (lf 108863999754296) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 14899937368) (lf 155659)) (node (lf 10847144904496058220550) (lf 98959536406556) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306155323589) (lf 7896134304032744914996) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056429) (lf 16845684774) (lf 2056429) (lf 2056429))) (node (node (lf 7379454317793767374980) (lf 98965106622469) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 62125695688749) (lf 963882476215304220) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855446076609772716176) (lf 8412724216084984234060) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919390896) (lf 999883789067042828) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812111379) (lf 94566925844524) (lf 1812111379) (lf 1812111379)) (node (lf 1405154423310975000) (lf 138546786975774) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123709622509769) (lf 1080990362862747750) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496543863466033208) (lf 999887088138846228) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10403070090) (lf 1035940073541779532) (lf 10403070090) (lf 10403070090)) (node (lf 15369576645) (lf 1026915279751823404) (lf 15369576645) (lf 15369576645)) (node (lf 128108474179749) (lf 1130491477466808342) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326229) (lf 6936804522011184791584) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 918828887084204060) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300559) (lf 9298239976024551850036) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194637) (lf 1044959920468590648) (lf 7584194637) (lf 7584194637))) (node (node (lf 7453250302387237781643) (lf 9060171804) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959840803) (lf 1135020364117164060) (lf 3959840803) (lf 3959840803)) (node (lf 118761350267028) (lf 1080976069211586636) (lf 118761350267028) (lf 118761350267028)) (node (lf 2007251) (lf 108861046964236) (lf 2007251) (lf 2007251))) (node (node (lf 10182836929063844724740) (lf 113258623778862) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104750433446281258) (lf 8456192030) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 8389353549) (lf 1022418279878557708) (lf 8389353549) (lf 8389353549)) (node (lf 1040507) (lf 6493947550754970746902) (lf 1040507) (lf 1040507))) (node (node (lf 4093911069) (lf 1008923973201428566) (lf 4093911069) (lf 4093911069)) (node (lf 8486430125394151096454) (lf 1008900882987483180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8781695141208057757862) (lf 1022405086678351898) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260709) (lf 999895885305741348) (lf 3260709) (lf 3260709)))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (node (lf 33538393350181) (lf 6040174620) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092016033906830) (lf 125351037190202) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484269) (lf 124809469542470) (lf 16980484269) (lf 16980484269))) (node (node (lf 43433863553039) (lf 126450682527751) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915996995749) (lf 8456454172) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748119) (lf 1026938371241181270) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131061) (lf 84671925010446) (lf 8121131061) (lf 8121131061))) (node (node (lf 1677910037) (lf 1026919680013271092) (lf 1677910037) (lf 1677910037)) (node (lf 11658617006051033448476) (lf 125351037190174) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6510288977) (lf 1022407284896333838) (lf 6510288977) (lf 6510288977)) (node (lf 1720444884832141422) (lf 114359276273686) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 87046200935750735069642768) (lf 131950455947354) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14027399367) (lf 131948912001070) (lf 14027399367) (lf 14027399367)) (node (lf 136904835916005) (lf 1022407286104293408) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178809) (lf 118758396592166) (lf 3178809) (lf 3178809)))) (node (node (node (lf 79791760605869320014184452) (lf 3187075) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 1080962874132037660) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178595533) (lf 136347898544186) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 1818723) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 98964972404766) (lf 5435957261) (lf 5435957261)) (node (lf 1515687) (lf 1117024657037197340) (lf 1515687) (lf 1515687)) (node (lf 9076798002144061472918) (lf 8855464099248444571744) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 7969930266636251168782) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877013) (lf 126452763508794) (lf 14563877013) (lf 14563877013)) (node (lf 1597507) (lf 1135043453861691422) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 1022405086275698708) (lf 843875) (lf 843875)) (node (lf 3178765) (lf 103364428267546) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414891845003001860) (lf 1135032459483644004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980291) (lf 131949851967534) (lf 13758980291) (lf 13758980291)) (node (lf 9150666052579047833768) (lf 1022413883442593828) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227973) (lf 14899675192) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3178841) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 117653515780124) (lf 2751782949) (lf 2751782949)) (node (lf 936861435992506508) (lf 1080962874132348980) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056431) (lf 1022435874480783408) (lf 2056431) (lf 2056431))) (node (node (lf 2885787659) (lf 131950455947269) (lf 2885787659) (lf 2885787659)) (node (lf 11216124826914795094032) (lf 1035940071326973980) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728707) (lf 9298167931624653324364) (lf 1728707) (lf 1728707)) (node (lf 958563) (lf 7674566187574735667212) (lf 958563) (lf 958563))) (node (node (lf 10403094675) (lf 94566926204972) (lf 10403094675) (lf 10403094675)) (node (lf 1515701) (lf 98962086723614) (lf 1515701) (lf 1515701)) (node (lf 15101272265) (lf 9298276037806919712880) (lf 15101272265) (lf 15101272265)) (node (lf 136905775456441) (lf 8560027921910960783380) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537319477275) (lf 1135019265209892940) (lf 33537319477275) (lf 33537319477275)) (node (lf 56630687899719) (lf 94566456180780) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003056068993060733092) (lf 1022418280549646358) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277079) (lf 103364830920736) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 1008900880973791260) (lf 15637749925) (lf 15637749925)) (node (lf 122609573945487) (lf 1135006070600597556) (lf 122609573945487) (lf 122609573945487)) (node (lf 7315693613) (lf 1022431477239513148) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000833945388945089052676) (lf 113258757996572) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170899) (lf 1026938369496236060) (lf 12148170899) (lf 12148170899)) (node (lf 134154915709076) (lf 9150548944137946316878) (lf 134154915709076) (lf 134154915709076)) (node (lf 2023635) (lf 127552744914956) (lf 2023635) (lf 2023635))) (node (node (lf 12147957909) (lf 9060433966) (lf 12147957909) (lf 12147957909)) (node (lf 11585104749883086422042) (lf 1080976068271767582) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510190621) (lf 1022435872064864268) (lf 6510190621) (lf 6510190621)) (node (lf 2072701) (lf 999887088273063958) (lf 2072701) (lf 2072701))) (node (node (lf 4093878285) (lf 1035945570965700694) (lf 4093878285) (lf 4093878285)) (node (lf 1646665) (lf 9150666019036560490540) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 1022413882771505178) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227943) (lf 107763145932836) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1237127) (lf 3408241) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 131948911902748) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750412361) (lf 138546787336250) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211023) (lf 16845946950) (lf 7584211023) (lf 7584211023))) (node (node (lf 81605370723237347941498886) (lf 131950455947292) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103916265447573) (lf 1117015860944044060) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 1117015860944044122) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980582645) (lf 999887087736193038) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214797333) (lf 1116991672560844852) (lf 2214797333) (lf 2214797333)) (node (lf 138551150149804) (lf 138546787336222) (lf 138551150149804) (lf 138551150149804)) (node (lf 1585320401054597152) (lf 1022425976594284558) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260675) (lf 6493974574551758274586) (lf 3260675) (lf 3260675))) (node (node (lf 15100813457) (lf 8926511194) (lf 15100813457) (lf 15100813457)) (node (lf 14564270277) (lf 1135020364117164078) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404873) (lf 1022420480244023328) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309881) (lf 107763951239216) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384583) (lf 3416479) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 112155286781980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556937) (lf 9298086866831360507980) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510795824) (lf 15571116136) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9731956877) (lf 113258757996574) (lf 9731956877) (lf 9731956877)) (node (lf 16577405095) (lf 136347898544156) (lf 16577405095) (lf 16577405095)) (node (lf 66526963769431) (lf 9298240000213807661152) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 14899331086) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 136348502523962) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 94566456082476) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 1022418280415428628) (lf 1892579) (lf 1892579)) (node (lf 3326221) (lf 999913476820959258) (lf 3326221) (lf 3326221))) (node (node (lf 99517413531813) (lf 1135033558995271782) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679437) (lf 1008905279020417076) (lf 1679437) (lf 1679437)) (node (lf 1007725) (lf 1022431475628900388) (lf 1007725) (lf 1007725)) (node (lf 3162439) (lf 114361826410556) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 126450682544156) (lf 3288670245) (lf 3288670245)) (node (lf 1062963875027648652) (lf 8855446060660679245876) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859755) (lf 15235153968) (lf 1859755) (lf 1859755))) (node (node (lf 10403029131) (lf 94567060045852) (lf 10403029131) (lf 10403029131)) (node (lf 11879686289) (lf 112158642372636) (lf 11879686289) (lf 11879686289)) (node (lf 14564352197) (lf 9150611993433217990732) (lf 14564352197) (lf 14564352197)) (node (lf 974899) (lf 90169349013516) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 1080958477495304236) (lf 12013723795) (lf 12013723795)) (node (lf 2039993) (lf 1135006070465789982) (lf 2039993) (lf 2039993)) (node (lf 16711884953) (lf 1022395190134030348) (lf 16711884953) (lf 16711884953)) (node (lf 1121531563521933528) (lf 101165002326036) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1946378261) (lf 1008919575289135182) (lf 1946378261) (lf 1946378261)) (node (lf 98531217785703672605851654) (lf 9150503889449974857772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798918) (lf 1022435872735952918) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408159) (lf 114359947362336) (lf 3408159) (lf 3408159)))) (node (node (node (lf 303109) (lf 3408231) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 1116987273641295900) (lf 1400875) (lf 1400875)) (node (lf 131406606491847) (lf 1026932871938015290) (lf 131406606491847) (lf 131406606491847)) (node (lf 16175177957) (lf 12617474108) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552835723) (lf 8926216220) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538930286629) (lf 1135024762163740700) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 9298167932724164952142) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 999881590177972238) (lf 2056371) (lf 2056371))) (node (node (lf 84023517438318590189256710) (lf 138547391594542) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 68723570860085) (lf 113255738097694) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025162959) (lf 16845471756) (lf 123710025162959) (lf 123710025162959)) (node (lf 1139548161054703804) (lf 91269531746326) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 17044242358287) (lf 1135024762768031830) (lf 17044242358287) (lf 17044242358287)) (node (lf 7047028807) (lf 1116987274044571692) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 1022425977399590938) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440941) (lf 14899511332) (lf 3440941) (lf 3440941)))) (node (node (node (lf 335879) (lf 3359091) (lf 335879) (lf 335879)) (node (lf 97318390292645) (lf 98959939239964) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 123153758814266) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927727) (lf 13959454800) (lf 7449927727) (lf 7449927727))) (node (node (lf 113259295359110) (lf 138546786828293) (lf 113259295359110) (lf 113259295359110)) (node (lf 6936804533563976614036) (lf 1080989262411497500) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976631447) (lf 1117018059967332442) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549861) (lf 90169483231246) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972959257) (lf 112159112134714) (lf 5972959257) (lf 5972959257)) (node (lf 1515697) (lf 1035953265466703902) (lf 1515697) (lf 1515697)) (node (lf 123709622460577) (lf 138003608616974) (lf 123709622460577) (lf 123709622460577)) (node (lf 3514795) (lf 87971265249306) (lf 3514795) (lf 3514795))) (node (node (lf 2886000675) (lf 1035951068523839584) (lf 2886000675) (lf 2886000675)) (node (lf 15638143177) (lf 131948912263214) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388489) (lf 1022431475360464928) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440955) (lf 14899609648) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384581) (lf 3359103) (lf 1384581) (lf 1384581)) (node (lf 26941189316623) (lf 123151745237020) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178579089) (lf 9298122895628379537484) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 5903624713299868942348) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805715085) (lf 125353386082334) (lf 10805715085) (lf 10805715085)) (node (lf 12013854871) (lf 94561892663326) (lf 12013854871) (lf 12013854871)) (node (lf 12691792317210438467608) (lf 1035953267077333092) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577781975) (lf 6493947549655459119124) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738740763) (lf 9060728890) (lf 50031738740763) (lf 50031738740763)) (node (lf 8338874188302428700867) (lf 8412526040109193527340) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 1022435872601735188) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260687) (lf 127553684439066) (lf 3260687) (lf 3260687))) (node (node (lf 6641602578041397330052) (lf 131950321844336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436448837) (lf 1135006070465839156) (lf 5436448837) (lf 5436448837)) (node (lf 909387) (lf 16845668388) (lf 909387) (lf 909387)) (node (lf 3293511) (lf 114362363281476) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155655) (lf 3244369) (lf 127556637229126) (lf 155655)) (node (lf 1368103) (lf 138547525828732) (lf 1368103) (lf 1368103)) (node (lf 7315496973) (lf 8855355988668131672116) (lf 7315496973) (lf 7315496973)) (node (lf 109412288176133264657432618) (lf 1022435873809694758) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1384601) (lf 3506559) (lf 1384601) (lf 1384601)) (node (lf 11142328842320922066958) (lf 138546787074076) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8855378520966094717072) (lf 1117004865827717196) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367919587536) (lf 82472767504396) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14027202705) (lf 138547525812254) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 6040174622) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 1117018060370149476) (lf 14564384969) (lf 14564384969)) (node (lf 66527500640313) (lf 6493974571253223391252) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403070090) (lf 1026932874152804428) (lf 10403070090) (lf 10403070090)) (node (lf 11953940561512800755716) (lf 918828887084318764) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 130307766132933) (lf 1022401787874983958) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227925) (lf 91270202834976) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 94561087356956) (lf 7046897705) (lf 7046897705)) (node (lf 12322920481182758551566) (lf 1026919679543509044) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1941613) (lf 1022431476971077688) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3892543493) (lf 13624270987) (lf 13624270987)) (node (lf 1080961228892078224) (lf 1035941170838618140) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16443449493) (lf 1035940072937799756) (lf 16443449493) (lf 16443449493)) (node (lf 2023669) (lf 101164465455116) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 98964972404782) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 131948912001054) (lf 16711622809) (lf 16711622809)) (node (lf 6510305357) (lf 1022407284762116108) (lf 6510305357) (lf 6510305357)) (node (lf 1121530463204868280) (lf 118757188632596) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2214830101) (lf 113258758389838) (lf 2214830101) (lf 2214830101)) (node (lf 127008023044291) (lf 94566456442924) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 15234940950) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326241) (lf 6936723459416915230756) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1613957) (lf 3359083) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 112155286683676) (lf 11611234443) (lf 11611234443)) (node (lf 8781587041621250719886) (lf 112158642372666) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906676941) (lf 16845930564) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891447050372) (lf 125351036682247) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 131948912263196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713788950) (lf 1135020364251758670) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007157) (lf 6936669404126758780942) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 927840488345157684) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810925) (lf 1117010363385823262) (lf 68723570810925) (lf 68723570810925)) (node (lf 123160269340878) (lf 1130488178395004942) (lf 123160269340878) (lf 123160269340878)) (node (lf 1720444884832141422) (lf 107762206408726) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 53328528793617) (lf 126452763508826) (lf 53328528793617) (lf 53328528793617)) (node (lf 7047094345) (lf 1008905279020367918) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642281) (lf 1044959918455324698) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375413) (lf 107763280150566) (lf 3375413) (lf 3375413)))) (node (node (node (lf 335897) (lf 3408249) (lf 335897) (lf 335897)) (node (lf 97318390243469) (lf 1008905279020367900) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461164236816) (lf 1135039055815114810) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194319) (lf 15235481688) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957263) (lf 8926511132) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424645268) (lf 1117019159478976540) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 1135039055815114842) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007221) (lf 103363622961166) (lf 2007221) (lf 2007221))) (node (node (lf 14563877015) (lf 123154362794042) (lf 14563877015) (lf 14563877015)) (node (lf 12685025441) (lf 1135033558256893982) (lf 12685025441) (lf 12685025441)) (node (lf 1013431976446263456) (lf 16845488142) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260681) (lf 96767358402586) (lf 3260681) (lf 3260681))) (node (node (lf 1351717) (lf 1080989263820882020) (lf 1351717) (lf 1351717)) (node (lf 6107521091) (lf 125352782102574) (lf 6107521091) (lf 6107521091)) (node (lf 9150666052579048063144) (lf 15235022880) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3350935) (lf 999913478834225208) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3424599) (lf 127557845188696) (lf 286731)) (node (lf 15503515811) (lf 3892559900) (lf 15503515811) (lf 15503515811)) (node (lf 114912724033677) (lf 927840485325258804) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 1022418282294476848) (lf 1941707) (lf 1941707))) (node (node (lf 1138699) (lf 113258757996549) (lf 1138699) (lf 1138699)) (node (lf 62125695688721) (lf 112156226453532) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107619411) (lf 8486511192379956658252) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367650955440) (lf 84671790792716) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1812127763) (lf 94567060062252) (lf 1812127763) (lf 1812127763)) (node (lf 11511308765289616048152) (lf 8456093726) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930391) (lf 9298276032309361573990) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543862660726840) (lf 87970862596116) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10403070090) (lf 1080976069681348684) (lf 10403070090) (lf 10403070090)) (node (lf 15369609413) (lf 1080958476085575724) (lf 15369609413) (lf 15369609413)) (node (lf 9003074085041039229124) (lf 1022407285433204758) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162391) (lf 999900283083882528) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 927836086473162780) (lf 15637749927) (lf 15637749927)) (node (lf 122609573945543) (lf 1080962875072053300) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194605) (lf 15235219512) (lf 7584194605) (lf 7584194605))) (node (node (lf 1155085) (lf 112155286536199) (lf 1155085) (lf 1155085)) (node (lf 3959840787) (lf 113258154016796) (lf 3959840787) (lf 3959840787)) (node (lf 134154915823764) (lf 1117004866230616140) (lf 134154915823764) (lf 134154915823764)) (node (lf 2007219) (lf 114358605185036) (lf 2007219) (lf 2007219))) (node (node (lf 10182836931263069331460) (lf 113258757996590) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11585104750433446281242) (lf 112156226453534) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6107537437) (lf 1022420478901846028) (lf 6107537437) (lf 6107537437)) (node (lf 1007707) (lf 999883789738131478) (lf 1007707) (lf 1007707))) (node (node (lf 33537050976269) (lf 1008923973335646294) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466154191170060422) (lf 9298185928430976794668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 1130491477735243802) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 96768029491236) (lf 3309861) (lf 3309861)))) (node (node (node (lf 319495) (lf 3506539) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 123151745138716) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 126450683035706) (lf 1712209) (lf 1712209)) (node (lf 15906480301) (lf 138003609075782) (lf 15906480301) (lf 15906480301))) (node (node (lf 43433863667727) (lf 126452897726492) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996995733) (lf 1026943867054456860) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610110881991) (lf 9298239994716249522262) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566565) (lf 6493974567954688507918) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797335) (lf 1026919680147488820) (lf 2214797335) (lf 2214797335)) (node (lf 12685058221) (lf 126450683035678) (lf 12685058221) (lf 12685058221)) (node (lf 6510288929) (lf 1022408384407977998) (lf 6510288929) (lf 6510288929)) (node (lf 3162371) (lf 118757322850326) (lf 3162371) (lf 3162371))) (node (node (lf 10625756950164884619280) (lf 136348368306266) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564270279) (lf 138546787074094) (lf 14564270279) (lf 14564270279)) (node (lf 128108608659657) (lf 1022408385615937568) (lf 128108608659657) (lf 128108608659657)) (node (lf 3211577) (lf 127554489745446) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 1116991671687872540) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858316945) (lf 138546921832506) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129454063665) (lf 1859806) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288604689) (lf 98965106622494) (lf 3288604689) (lf 3288604689)) (node (lf 1515671) (lf 1135039055815114780) (lf 1515671) (lf 1515671)) (node (lf 9076798001593970114710) (lf 9298185957018279116896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 114358739402766) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458905) (lf 131950321729594) (lf 12416458905) (lf 12416458905)) (node (lf 4765294659) (lf 138546921832478) (lf 4765294659) (lf 4765294659)) (node (lf 811075) (lf 1022407285298987028) (lf 811075) (lf 811075)) (node (lf 3195149) (lf 999906879751094298) (lf 3195149) (lf 3195149))) (node (node (lf 99517413499043) (lf 125353252077668) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758980235) (lf 1135043453861691438) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052578913616040) (lf 1022418281489170468) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260741) (lf 127555697705016) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 6040043548) (lf 3288670247) (lf 3288670247)) (node (lf 8707800064226900869260) (lf 1116991671688183860) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958091) (lf 124809469362224) (lf 1958091) (lf 1958091))) (node (node (lf 5033271307) (lf 2013495301) (lf 5033271307) (lf 5033271307)) (node (lf 11216124826914660876304) (lf 1080976068271767580) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728659) (lf 1008918475173527628) (lf 1728659) (lf 1728659)) (node (lf 958515) (lf 999887087601975308) (lf 958515) (lf 958515))) (node (node (lf 12013707411) (lf 1008900883457245228) (lf 12013707411) (lf 12013707411)) (node (lf 12416622761) (lf 1026919677798285342) (lf 12416622761) (lf 12416622761)) (node (lf 16711950553) (lf 1117024657439916144) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238745) (lf 90169885884436) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2214830107) (lf 1135019265344110668) (lf 2214830107) (lf 2214830107)) (node (lf 47834057990211) (lf 918828888023990316) (lf 47834057990211) (lf 47834057990211)) (node (lf 9003074083391570215076) (lf 1022420479572934678) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293463) (lf 107762877497376) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (node (lf 12416589993) (lf 1026915279751708700) (lf 12416589993) (lf 12416589993)) (node (lf 131405666967695) (lf 963882476215304250) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501005) (lf 1044959920737026108) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000834017446539126980612) (lf 117653515763717) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466531) (lf 1035945568885194780) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 1008919572671840334) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 5682263785514463297550) (lf 2023603) (lf 2023603))) (node (node (lf 810731505810817156) (lf 123154228576302) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548349) (lf 1117004865827602462) (lf 1548349) (lf 1548349)) (node (lf 8389402653) (lf 124809469067276) (lf 8389402653) (lf 8389402653)) (node (lf 8389500989) (lf 87970996813846) (lf 8389500989) (lf 8389500989))) (node (node (lf 18144022454295) (lf 1035945571099918422) (lf 18144022454295) (lf 18144022454295)) (node (lf 4899528773) (lf 9298239971626505338924) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498665) (lf 1022418280818081818) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260711) (lf 999913477492047908) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1368199) (lf 3441009) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 136347495284764) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843434569) (lf 8456454202) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584210991) (lf 1022435876628267088) (lf 7584210991) (lf 7584210991))) (node (node (lf 79174434898054) (lf 136348368306204) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973625493) (lf 1135030259721961500) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 1135030259721961562) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114405) (lf 87970459942926) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825410069) (lf 1135006071070359604) (lf 3825410069) (lf 3825410069)) (node (lf 1548473) (lf 8456454174) (lf 1548473) (lf 1548473)) (node (lf 123710025179345) (lf 1022431474152505358) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293443) (lf 6936696432321592819738) (lf 3293443) (lf 3293443))) (node (node (lf 123156108083344) (lf 9060728922) (lf 123156108083344) (lf 123156108083344)) (node (lf 15638012101) (lf 117653784674350) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404841) (lf 1130506871300915232) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326265) (lf 108863462883376) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1646727) (lf 3441021) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486540) (lf 113254932627484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178579145) (lf 963882476483821644) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488242360368) (lf 16846225512) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805715087) (lf 117656804573214) (lf 10805715087) (lf 10805715087)) (node (lf 16577405079) (lf 138546921832476) (lf 16577405079) (lf 16577405079)) (node (lf 66526426882121) (lf 9298276029010826690656) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130791) (lf 127552879132686) (lf 16712130791) (lf 16712130791))) (node (node (lf 32437673631771) (lf 138547391594554) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161584323) (lf 810742494819418156) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 1022420479438716948) (lf 1859779) (lf 1859779)) (node (lf 3162383) (lf 114359544709146) (lf 3162383) (lf 3162383))) (node (node (lf 125905692598437) (lf 126452763705446) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436448843) (lf 1026919677798334516) (lf 5436448843) (lf 5436448843)) (node (lf 893003) (lf 1022435873675477028) (lf 893003) (lf 893003)) (node (lf 3211591) (lf 118759872987196) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 131948911771676) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 9298167918430513791028) (lf 1695823) (lf 1695823)) (node (lf 2056395) (lf 11812167728) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 8925855772) (lf 11476770955) (lf 11476770955)) (node (lf 16174686381) (lf 963883575726948380) (lf 16174686381) (lf 16174686381)) (node (lf 14564352149) (lf 9298185946023162839116) (lf 14564352149) (lf 14564352149)) (node (lf 811091) (lf 91268860657676) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 1116987274514333740) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 98964502642718) (lf 12416622761) (lf 12416622761)) (node (lf 136904298930377) (lf 1022398488668962828) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531563521933496) (lf 103364025614356) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537051025421) (lf 1035941172919189582) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217821732469624815622) (lf 918828890439909420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 124809469149206) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178785) (lf 999917875270189088) (lf 3178785) (lf 3178785)))) (node (node (node (lf 565253) (lf 3424615) (lf 565253) (lf 565253)) (node (lf 3154485291) (lf 1135001672419213340) (lf 3154485291) (lf 3154485291)) (node (lf 122609439662223) (lf 1035940071326974010) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980517101) (lf 16845865020) (lf 16980517101) (lf 16980517101))) (node (node (lf 112711552868493) (lf 9060433948) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538930286613) (lf 117656200593436) (lf 33538930286613) (lf 33538930286613)) (node (lf 65426915254295) (lf 1026933973194670158) (lf 65426915254295) (lf 65426915254295)) (node (lf 1859795) (lf 82472901722126) (lf 1859795) (lf 1859795))) (node (node (lf 10256777027746147745798) (lf 138547525812270) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33539064438813) (lf 1080977167783411742) (lf 33539064438813) (lf 33539064438813)) (node (lf 123160269340878) (lf 1022398488803180558) (lf 123160269340878) (lf 123160269340878)) (node (lf 139105000128700) (lf 96767089967126) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1288047087694594062) (lf 1135024762902249558) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 5436416069) (lf 1135001672554086444) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227529) (lf 1022431474957811738) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457325) (lf 127554355527716) (lf 3457325) (lf 3457325)))) (node (node (node (lf 139269) (lf 3424627) (lf 139269) (lf 139269)) (node (lf 97318390292621) (lf 918833285130780700) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192777) (lf 1135032458745249850) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735119) (lf 15235416144) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 138547391594524) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 1117018059967332380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 1135032458745249882) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072821) (lf 91268994875406) (lf 2072821) (lf 2072821))) (node (node (lf 5973155865) (lf 112159246352442) (lf 5973155865) (lf 5973155865)) (node (lf 1515681) (lf 1117018059967332382) (lf 1515681) (lf 1515681)) (node (lf 123709958062288) (lf 1044959917650018318) (lf 123709958062288) (lf 123709958062288)) (node (lf 3383707) (lf 90170288537626) (lf 3383707) (lf 3383707))) (node (node (lf 3422871587) (lf 1035951068658057312) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 138546787336238) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 1022435873407041568) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473723) (lf 127555160834096) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646725) (lf 3383707) (lf 1646725) (lf 1646725)) (node (lf 25841409253391) (lf 125351036928028) (lf 25841409253391) (lf 25841409253391)) (node (lf 132506252353737) (lf 963882478899740748) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 6493920523659648335884) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11879456909) (lf 126452897726494) (lf 11879456909) (lf 11879456909)) (node (lf 1368215) (lf 918828887084204062) (lf 1368215) (lf 1368215)) (node (lf 12691900403601495359512) (lf 9150666049822886068324) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023655) (lf 6936669407425293664276) (lf 2023655) (lf 2023655))) (node (node (lf 50031738707987) (lf 963882479369502796) (lf 50031738707987) (lf 50031738707987)) (node (lf 1613893) (lf 8855247897879028072492) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 124809469132820) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293455) (lf 6789140497428692369440) (lf 3293455) (lf 3293455))) (node (node (lf 8412490009117514285188) (lf 1135043454465704056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388872717) (lf 98964502691892) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 1022413883576811558) (lf 909355) (lf 909355)) (node (lf 3342663) (lf 14899773508) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286727) (lf 3260753) (lf 14899871824) (lf 286727)) (node (lf 10846892702916925472774) (lf 94560953024540) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912724082885) (lf 9150503893848021368884) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958125) (lf 1044959919260631078) (lf 1958125) (lf 1958125))) (node (node (lf 1646745) (lf 3539327) (lf 1646745) (lf 1646745)) (node (lf 1450033) (lf 8456192028) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966672) (lf 1135019264605634636) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919587504) (lf 6125012663782550487052) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1204243) (lf 8926511134) (lf 1204243) (lf 1204243)) (node (lf 66524279119913) (lf 131948911902750) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885015) (lf 1135032458879664228) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543863466164312) (lf 6789122476433113088020) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269906) (lf 1026932874287022156) (lf 1269906) (lf 1269906)) (node (lf 13758931139) (lf 94564040261676) (lf 13758931139) (lf 13758931139)) (node (lf 130307766132901) (lf 1130488178931875862) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277077) (lf 7674638256163890004000) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 810742494416699420) (lf 11342766245) (lf 11342766245)) (node (lf 12322920480632667160590) (lf 1035926878798266420) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194661) (lf 1022435875017654328) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476885643) (lf 8925954076) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1080977167783411740) (lf 1466419) (lf 1466419)) (node (lf 16443285653) (lf 9150666036628746534988) (lf 16443285653) (lf 16443285653)) (node (lf 2056437) (lf 103363488743436) (lf 2056437) (lf 2056437))) (node (node (lf 83417800140907063963435012) (lf 8925954094) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064487963) (lf 136347495383070) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389402715) (lf 1022408384273760268) (lf 8389402715) (lf 8389402715)) (node (lf 2056315) (lf 14899380244) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477261) (lf 117656670388310) (lf 33537319477261) (lf 33537319477261)) (node (lf 127008023109831) (lf 8855446056262632734764) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394310) (lf 10067337238) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195173) (lf 91270471270436) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3391851) (lf 1105927) (lf 1105927)) (node (lf 94569476931722) (lf 113254932529180) (lf 94569476931722) (lf 94569476931722)) (node (lf 8781650092566125297806) (lf 113255738097722) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906676909) (lf 1022431477910601798) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891648401540) (lf 125353386082332) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93091568025196665124454420) (lf 136347495645212) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104419007622332438) (lf 1008923970718351446) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389599349) (lf 999883789201260558) (lf 8389599349) (lf 8389599349))) (node (node (lf 963853893275631750) (lf 98964972716084) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570810909) (lf 1135024762163740702) (lf 68723570810909) (lf 68723570810909)) (node (lf 14967029966) (lf 1022405085873045518) (lf 14967029966) (lf 14967029966)) (node (lf 210015244730486) (lf 999907978994302998) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 53328528777241) (lf 126452897726554) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047159881) (lf 1135006070465789998) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205487591464) (lf 15234973722) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473717) (lf 108862791794726) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598041) (lf 3424633) (lf 598041) (lf 598041)) (node (lf 130304007577765) (lf 1026919677798285340) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858317001) (lf 131949851967546) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040911055) (lf 16846094424) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731789) (lf 8455946247) (lf 2214731789) (lf 2214731789)) (node (lf 1515699) (lf 1135033558256893980) (lf 1515699) (lf 1515699)) (node (lf 9076798002144061571222) (lf 131949851967578) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 107761669537806) (lf 2023543) (lf 2023543))) (node (node (lf 10805780629) (lf 125353251864634) (lf 10805780629) (lf 10805780629)) (node (lf 12416589985) (lf 1135039055815114782) (lf 12416589985) (lf 12416589985)) (node (lf 123709555343520) (lf 1022399588717477908) (lf 123709555343520) (lf 123709555343520)) (node (lf 3293449) (lf 101165404979226) (lf 3293449) (lf 3293449))) (node (node (lf 55528894341157) (lf 1117018060839911524) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107521035) (lf 1135033558256893998) (lf 6107521035) (lf 6107521035)) (node (lf 8855486620552901755048) (lf 16845635616) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3547567) (lf 114361557975096) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3473751) (lf 15571075176) (lf 548875)) (node (lf 1035920284480454790) (lf 112155286552604) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323533) (lf 8486430114392524308532) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 1022425978875985968) (lf 1941675) (lf 1941675))) (node (node (lf 1006739467) (lf 125353386082309) (lf 1006739467) (lf 1006739467)) (node (lf 62125695672361) (lf 1008918473160097820) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107586627) (lf 8855446073854818779212) (lf 6107586627) (lf 6107586627)) (node (lf 1085497268139327664) (lf 6493974566855176880140) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3422773267) (lf 810742499852582956) (lf 3422773267) (lf 3422773267)) (node (lf 1405189058262794264) (lf 98959939239966) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 123709622509721) (lf 1117019159881777254) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872496542763149099064) (lf 7231862348601457147924) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 18143888236565) (lf 1117004866700378188) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412634141899923931268) (lf 1116987273641410604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229092) (lf 1022408384944848918) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211543) (lf 101165807632416) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 963864884028997660) (lf 11879653541) (lf 11879653541)) (node (lf 114912858267791) (lf 9298276004821570879540) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501029) (lf 16845832248) (lf 8389501029) (lf 8389501029))) (node (node (lf 42334217805837) (lf 112159246352412) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482931) (lf 117653784674332) (lf 1482931) (lf 1482931)) (node (lf 1098997070428668052) (lf 8412679181188222074958) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2056439) (lf 118756651761676) (lf 2056439) (lf 2056439))) (node (node (lf 10268876947) (lf 117656804573230) (lf 10268876947) (lf 10268876947)) (node (lf 11585104750433446215706) (lf 1008918473160097822) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 8389353501) (lf 1022425976460066828) (lf 8389353501) (lf 8389353501)) (node (lf 1007675) (lf 84672461881366) (lf 1007675) (lf 1007675))) (node (node (lf 1946329101) (lf 1026938371710943318) (lf 1946329101) (lf 1946329101)) (node (lf 8486466157489772093574) (lf 1026915281496997932) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1908841) (lf 1022407285701640218) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 101166076067876) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 33538393350157) (lf 125351036829724) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523156041) (lf 131948912263226) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211047) (lf 1044959921408114758) (lf 7584211047) (lf 7584211047))) (node (node (lf 81604190059559036492267526) (lf 131950321729564) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 99517816152213) (lf 1035951066443415580) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653084887) (lf 1080981566769725526) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566517) (lf 7674566188674247294990) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 1035926879402246196) (lf 3825410071) (lf 3825410071)) (node (lf 16980091061) (lf 131948912263198) (lf 16980091061) (lf 16980091061)) (node (lf 6510223393) (lf 1022413881966198798) (lf 6510223393) (lf 6510223393)) (node (lf 3195139) (lf 14899396630) (lf 3195139) (lf 3195139))) (node (node (lf 10625756950164750401552) (lf 136348502523994) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15638012103) (lf 963882476215304238) (lf 15638012103) (lf 15638012103)) (node (lf 128108608659625) (lf 1022413883174158368) (lf 128108608659625) (lf 128108608659625)) (node (lf 3227961) (lf 101166881374256) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1187975) (lf 3375485) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 1135006070465789980) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353743) (lf 927853679464792140) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992464) (lf 2056414) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436088337) (lf 9060171806) (lf 5436088337) (lf 5436088337)) (node (lf 2023609) (lf 131949851967516) (lf 2023609) (lf 2023609)) (node (lf 1777753) (lf 1026943868799320160) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 999917874062229518) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563942553) (lf 131950455947322) (lf 14563942553) (lf 14563942553)) (node (lf 5570617411) (lf 94564040163372) (lf 5570617411) (lf 5570617411)) (node (lf 811043) (lf 1022408384810631188) (lf 811043) (lf 811043)) (node (lf 3244301) (lf 107762474844186) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565667) (lf 1117019160351539302) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198019) (lf 138546921832494) (lf 13893198019) (lf 13893198019)) (node (lf 909421) (lf 1022420480512458788) (lf 909421) (lf 909421)) (node (lf 3293509) (lf 107764756545596) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 123151745007644) (lf 3825541159) (lf 3825541159)) (node (lf 1062963875027697804) (lf 1135006070466101300) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1958059) (lf 1044959919931719728) (lf 1958059) (lf 1958059))) (node (node (lf 1812062219) (lf 9059942428) (lf 1812062219) (lf 1812062219)) (node (lf 11879686313) (lf 1117004865827602460) (lf 11879686313) (lf 11879686313)) (node (lf 14430134467) (lf 8486529206778466173004) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 87970325725196) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 1026915281966759980) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 1080962874132037662) (lf 16711622837) (lf 16711622837)) (node (lf 15101272217) (lf 1135039055949430896) (lf 15101272217) (lf 15101272217)) (node (lf 136905641238713) (lf 91269397528596) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15944730714125) (lf 112159112544332) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687948871) (lf 8265060173910305767468) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 1022425977131155478) (lf 1892455) (lf 1892455)) (node (lf 3326231) (lf 108862389141536) (lf 3326231) (lf 3326231)))) (node (node (node (lf 106501) (lf 3457381) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 1035922479140667420) (lf 15637815465) (lf 15637815465)) (node (lf 122609439695047) (lf 112156226453562) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389500973) (lf 12617277500) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000834017453136398098436) (lf 117653515763719) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1466515) (lf 1080981565829988380) (lf 1466515) (lf 1466515)) (node (lf 48934106587207) (lf 1117005965339344974) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056419) (lf 81373390077966) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 125353251864622) (lf 1237015) (lf 1237015)) (node (lf 33539064504365) (lf 1135019264605519902) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389238813) (lf 1044959917515800588) (lf 8389238813) (lf 8389238813)) (node (lf 14020088513050675347516) (lf 999889287296352278) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 18144022454287) (lf 1117010364258517078) (lf 18144022454287) (lf 18144022454287)) (node (lf 5436416071) (lf 1080958477025542188) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642343) (lf 1022420479841370138) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 114360215797796) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 138546786975772) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192783) (lf 1026943867054456890) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735143) (lf 124809469624400) (lf 8523735143) (lf 8523735143))) (node (node (lf 927820697673220230) (lf 136347495137287) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915996881045) (lf 123153758814236) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415255) (lf 123153758814298) (lf 135804250415255) (lf 135804250415255)) (node (lf 2040053) (lf 6936714440123032567822) (lf 2040053) (lf 2040053))) (node (node (lf 5972893717) (lf 1135006071204577332) (lf 5972893717) (lf 5972893717)) (node (lf 1548465) (lf 1135030259721961502) (lf 1548465) (lf 1548465)) (node (lf 123710025179297) (lf 1022435872199081998) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326211) (lf 7231844337501482516506) (lf 3326211) (lf 3326211))) (node (node (lf 1335331) (lf 1026943869269082208) (lf 1335331) (lf 1335331)) (node (lf 14564335817) (lf 1135024762163740718) (lf 14564335817) (lf 14564335817)) (node (lf 136904835915977) (lf 1022424878290599968) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359035) (lf 114361021104176) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187973) (lf 3473789) (lf 1187973) (lf 1187973)) (node (lf 8707709974640019669132) (lf 117653516009500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353741) (lf 8265105227498765598796) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 5682236762817187397644) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456911) (lf 6040043525) (lf 11879456911) (lf 11879456911)) (node (lf 1466535) (lf 94561087356958) (lf 1466535) (lf 1466535)) (node (lf 66526426882073) (lf 1135030259856408672) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130775) (lf 82473304375316) (lf 16712130775) (lf 16712130775))) (node (node (lf 50029859676187) (lf 138547525812282) (lf 50029859676187) (lf 50029859676187)) (node (lf 13624729795) (lf 810742496966901804) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 1022425976996937748) (lf 1859747) (lf 1859747)) (node (lf 3211535) (lf 118757591285786) (lf 3211535) (lf 3211535))) (node (node (lf 125906229469349) (lf 1135039056419192944) (lf 125906229469349) (lf 125906229469349)) (node (lf 5167996997) (lf 1080962874132086836) (lf 5167996997) (lf 5167996997)) (node (lf 892971) (lf 1044959919126413348) (lf 892971) (lf 892971)) (node (lf 3227975) (lf 14899707964) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 136347495153692) (lf 7046766629) (lf 7046766629)) (node (lf 44535523139655) (lf 8855464075059188760628) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056363) (lf 16845766704) (lf 2056363) (lf 2056363))) (node (node (lf 13624254603) (lf 9060073500) (lf 13624254603) (lf 13624254603)) (node (lf 132503030833297) (lf 113255738097692) (lf 132503030833297) (lf 132503030833297)) (node (lf 14161584277) (lf 1026932873683042380) (lf 14161584277) (lf 14161584277)) (node (lf 811059) (lf 7674638245168773726220) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 1135001673023848492) (lf 12013756563) (lf 12013756563)) (node (lf 12416622745) (lf 117653516009502) (lf 12416622745) (lf 12416622745)) (node (lf 136904298930329) (lf 1022399588180606988) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121531563521802424) (lf 107762072190996) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1946378253) (lf 1080977169327194190) (lf 1946378253) (lf 1946378253)) (node (lf 98531217821735768226848774) (lf 1026915279752085548) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777095) (lf 138003608682518) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211553) (lf 118757993938976) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155205) (lf 3457383) (lf 1155205) (lf 1155205)) (node (lf 3959791659) (lf 94566456066076) (lf 3959791659) (lf 3959791659)) (node (lf 131406606491791) (lf 1080976068271767610) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175177933) (lf 1022431477776384068) (lf 16175177933) (lf 16175177933))) (node (node (lf 774698310208405636) (lf 123154362794012) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638464533) (lf 123151745499164) (lf 31339638464533) (lf 31339638464533)) (node (lf 47834326425623) (lf 9298239990318203011150) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859763) (lf 5903651735997144842254) (lf 1859763) (lf 1859763))) (node (node (lf 10256777031044749778950) (lf 8926511150) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 68723570860077) (lf 1135020364117164062) (lf 68723570860077) (lf 68723570860077)) (node (lf 123160269340878) (lf 1022399588314824718) (lf 123160269340878) (lf 123160269340878)) (node (lf 139105000063164) (lf 101165136543766) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1318945) (lf 123154228576346) (lf 1318945) (lf 1318945)) (node (lf 5973286981) (lf 98959939239982) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227497) (lf 1022435873004388378) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522861) (lf 96768163708966) (lf 3522861) (lf 3522861)))) (node (node (node (lf 204817) (lf 3473779) (lf 204817) (lf 204817)) (node (lf 95119232770189) (lf 927840484519739420) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 125352782102586) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735087) (lf 16846028880) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973581) (lf 138546786828295) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759956) (lf 1135032458745249820) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 125352782102618) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 96766553096206) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 113258757996602) (lf 10268893333) (lf 10268893333)) (node (lf 1450145) (lf 1135032458745249822) (lf 1450145) (lf 1450145)) (node (lf 1013431976446263456) (lf 9530269710) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178761) (lf 8560036932408750424090) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 123154228822112) (lf 11208532131) (lf 11208532131)) (node (lf 5302231115) (lf 8456454190) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 124809469231136) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506491) (lf 103366441533496) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253521) (lf 3408255) (lf 1253521) (lf 1253521)) (node (lf 61026049777679) (lf 126450682773532) (lf 61026049777679) (lf 61026049777679)) (node (lf 132506252353681) (lf 1008918473160212556) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856689) (lf 999880490532110348) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14026940557) (lf 131950455947294) (lf 14026940557) (lf 14026940557)) (node (lf 2023591) (lf 94564040146974) (lf 2023591) (lf 2023591)) (node (lf 103972048137830297584074776) (lf 9298240002412830916708) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023639) (lf 999883789603913748) (lf 2023639) (lf 2023639))) (node (node (lf 50031738707979) (lf 112159112249420) (lf 50031738707979) (lf 50031738707979)) (node (lf 11953832472922519257092) (lf 9150395803058917769260) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 107598678076773038304280612) (lf 1044959918052671508) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326223) (lf 6936714450018637217824) (lf 3326223) (lf 3326223))) (node (node (lf 8412526037914533249156) (lf 1135043454599921784) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7315529805) (lf 7896125296833490157620) (lf 7315529805) (lf 7315529805)) (node (lf 811083) (lf 1022418281623388198) (lf 811083) (lf 811083)) (node (lf 3457359) (lf 127556503011396) (lf 3457359) (lf 3457359)))))))
set_option maxRecDepth 524288 in
private def p33316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dec6688b8b21ee38f4151894c9717410c5bd8cd10c3e184c3458c9d1c7a253407f82750642308c5c58bf498470cec611494d8642253482389670676252a4a6c9690676253264eccdd13d227ac045847f08f633b42928c9ca1f3040c045504396f6334435786a70e3a17842ef9042a1ef27a44f590aea08738bc71e90f921ee0cdc19c833b057a2eb48218d82a1f3184c4b48967220643e404550f78d76184c3538c2305be010487b89eb011642bc87cc68b02060da287bc33f068228d4821c0410c260a7434583690206231c0454c2398460d045334b7b99a21aec35786a72086176471e83250e3e38bc0b7816b05be360c15e8c2317ea0da419f829d16f5410e35786a70e3605c438e4b8b868a2e2a668c6a70d5e0c6c38e871f21ee410c309910b22021a2c87c910f0d5e1a9c38f851519a214bc566510f8d4e1abc38e85df0bc21c7c30e86130a9239bc283853d0546022c82c8051088944363b6886d0f1d44062ef85e10a2a44342939101220944364e18cd108f614c4640510b8d4e1abc18d91098a361c7a883c53d1cdd270e4e189c1011544164eb89d90115440e4b48967215d440623d847f191614ac66850ff8a021d960358765103143f61e1815b0aa2140423290fb902e218440250f99cbe1874022803f082a391469d83fd13091ea643087a8a1ef1abc30986a70bb21a1c1b0871ca1eb05c404541898a0e139a0c3c189004e061a821ccdd15be410c2948ceca087337456f89eb13d2410c2968c9ca0871abc30e86130d4e11dc3458685082e08dc2ef80fd0116147c0e89042a15f0a8c150808aa13708fc19f832e9843053c0ae84c4980f0cbc60385228967086c0f444ab89561aac2594c1586f20dc42544c078fc21f9c4134bf98e62426a536ca6d17f12036434880c94db29b460a48458c0a19bc857884496ff20bc4004a6d94da30bc3248c0707c2192c5bf823f0c8630842b4863d18521cbc3128c310ca21814425885921e7220c3a450f18ca21bc486450b5820a022a58cc7e70fc129b658c8b7f0c9a29b2851c859107d2c6658c887d10de0cfc3978625216a29b65368c06a02b181485187dc963330543eb823f067e405458c50ef874e169a43dc87b0fae1d1639587450d360caa876d03d10dd43ae1cb859a8e7718f439d50e988d61112873c3e9082143961ea808aa1c71e8c870c76500d5437e3d087cf90c21f3a40dc81b0fa720ac3e950dd891a13123aec75d0f71436e425860490e30e5c80147598eb221c286cc75d10de1cda86bc38d0821435635686c109591d263958748a1a7020c04381d4905b19743a4475b8eb620b2275c493092a00ca272c4eb0d661392868d0a9219f1cac37786570e8943362b98667074e1bec2d650cb8ae615dc10750c9a02e1d0a863c75d108a1812862c60510de21f442248258eb62092861c873103d0fae1f683eb0065121e243881ea18300bc0c250bf8dba140c25650bd907a220285dc5750aee00ca85ac6490c8a30bc85a8c20a1731bc43a14a6d8a6e29b285bc6490e7d42d63668736a16721c44398852a163404c42850af90fa2142856c6510e8542ae2b886db0c86163a84ed09d182942a684c887a907b21a441e50a7847a0a2c1404847908e1812852c3512091203e41f8859101d424e3a590930501428e42c884aa1430a74138509f82f240ea84ec52f14d91d0e3958742a1371b7439c509990fa21ba84bc8590f8142563958241050a1d2c849c7c110b2220a848c6f906361c82847c03f210604d2846c30f00d61f443b2c84f0ec9422e1b883aa8b4301542d0820e85cb010c11381df03fd0b6e16d86ad05c902fe01f8269017d42263c1908790da1e7a842c0e70391420e08b81150d85420637f8146a0ff010415782b7026941f62ac868aa0f7132426786c2a0f301040b4808aa0ef15cc2d28622a0eb077c0fe50738dca0b7a838c05706ee0fa41d4506f88521554241506d8c8a18fc2f34437886e0ddc1d45069a0d241ac1d783ad085a0dc4208506b87920f2c2085069886e1792833c66720cb0fa4311506380aa08ac0455061822604d282fc2210615417608981690269136626e84d90d85416e1e5842d0911416602b83cf0115415e7d1866d1f3541561ad8f88a0a709b4826505182260b5409a504fa09a03043268270a09b00fc05f47a790da1e9a3f9c86b0fe511ce239808a837b03340de504b81fa0302824c7310c861b6c39d504786464116192808aa087159c38f871b01fe0c8c192904187b2022a2f8c5f10bee1f6e351832b10ba21a43ed503f8e5640cc813874aa07b21f43eb44878eb221fa240c4810106121a810c639204140ee395865f04821d24813832ea03f15a43688633203d40e6398864b0dba0d4439d50378ae2163281ac3df0c0940ce3958175067a08fc197503186420b7a817c17b06651cf6398873ca05b07e4815c571071a1652814c6cf0c6e0d1439b50238dae1c7a80ec72b20511f6639590230eba21bc80e87d90eb221fc814c7470e921a442f78736a03b0cb434a901ca04f21fc812c8730fb1408e39587d710f60cb434d8746a04302bc12c501b85520caa670d01b19c11d063988740a03f079c2c1501d865e17dc39b501b8a522b8a80cc77510d6200a80bc60510fe211e4398846a02b1cb40bd832ea02721f443d50118eb622122f2c3770761178e2f180890bc9) (ReplayFast.packedGroup 6 0x1b449b896720361f5c43e886f205101b637c86cf0c6e1ca40f3806d124e0aa411f832b0fae21f436b913090970104022912480db079c00b807700da035418d801b008601ec4258fb1041e0d5c7d4484b80863b6c89683571f4e09ec7d6475d8eba1f5a3e0c03f008627c43e0890f053a09cc30b868b114214d44a484770a6e250a3e0c7c10d9e1ca4022858d1216244448b901b0c5e2e2a3e0c03f00860a741398fa90476185c30d868b0f82227429a893508ee14dc49447c18df21ca4022858d10961f044b3484b8cbe1ca42b4862f16f625ac464901b0a6a1f744ed885908ee11bc4258989206a26725bdc62f0d9e2dea4f8c959008a16344f68923053a35147d485af13e227d2898c56910621f142bf82c50b5e0c1438e512f8d9a18bc39bc7290e6d25362b9894c8f8f1f1c3dec8590f7944b6020804322573ec478e82bf1fbd449628a84aaa24700fc022847708354366332846f0891406e120901a929b174437a894c8f83197c022858d04820aa419587dd0fc221643f387c1110e433c4f085d1129a43467d48205050e0a0284ccf0d1d2e065c7ad50158cca11bc3454fa98ba23e9633186869daf079c7d6487b8e6e426443d47ff90b21ffa4f8c62f0ad21b3c394803f008a25e44f8893f04820aa419583dd0fae21f4418857d07ee10644cb4b8ba1b21f5a5bdc72921a21cda4f8c979127e0904154832b0cb640523ddc7bb224a01ec0368b8b0ba2006c10789f1127601dc01f801700da010c1af835912ea09e406a891f066e3e947d4827b1dad27c6022858d13d20c6c020803f00860d7c1ac827905b6247c0f38954907f0b1441bc83710b21f1a3ddc93b22464494022858d13d21b445c585d113e216bc2b4831b0f7620fc1b4891f066a18cc11e8a0312ea15fc39582a916f620e23ddc6d10ad20a1c14e891f0c6608f42bf883510d21eec12a9129866e25d2893c83510d21eea891c93b224644964aa87638db21d8a891cb8b0ba227c4022858d13d2079c48f829d107f196c50186ef107d444e30b868a8ec7010402182af0ec5441e0f38deea097084c7035045a22601aa6f0c06b222602da6a2c03f00861a1c30b827297171b5c4974b7b96320caa4a6c6630b5124be18d86f90e3916362b8858c907f00fc0218279066a0d344aa82730e5608ec4ba874b055221fc812832a8b1b1b542ec858c8f4b141c271477590b220da231c4630082011435c86a709611d8e18d82e08e4f0124435877501a1144632b859a89ff21843b1806a88ff202c0e587e50f49118e27f86a70d5e2e2c5bd85e10c2611fc345894d107e24bc6c585d10b5e15e439386bb0cd61c0472f8de701de118c38c8e2f02b20a8c045851102ca05ac6d48d83009600e46a28e53076e378414e82031bf608748464e4585ca0c0a6f0c6cd0c5e15a417082df03ca0cd42bf87371ab720d443488749a8b0eb401886bb0d5e083c18144639cbe1a9c3578d8b1bce03bc3808e670786056c2a88463100a205e43088170a0113fe35386af17162dec2f0861308fe1a2c4978d8b0ba219ac380841d1cbe379c0778d450e3e399c0ad855109fe0ebc89180f7208913fe72f8e670786107435c86af096a13fc40b8861100a11946ad912309d203dc6c3c1630115356e1f983ab211600ac72283fd209634ea6a2cd450a22022c07b9123099a39ba6a2c41d075e448c07b808b1cde147c29e4d419b0e356c6a284df036a35026c3c1b9036e361c26f8dc29b17334464e871e9a9337846d68d4909be06ec6c54d9f90261e36435878c993b05b464e492f8c2618740288057088a367c38c892f220e448e72f8e53224310846b251078d72014c02b86af09d2266473384bb1ca524be0298da888ff2dec5c591070d5e1a9c23f871f0d0617844979044a23f072c87bd0f70f2124be7338e1f0d721abc029805100aa015c6d48d651c16394c274827b097624ba88ec8150f0721b43c1510797162dec23f85d10e0201bc06e80ff020611c4883511b8a56325288ccb8306762e4a88bc3bf0a01441e6f391071a75445603580b1222733b43b051079cce056c35c86a70a9a06a4254908b1ca60ee42809087902e21843bec7a1039d11fe843847f08e2141c88342938526033c3e1882b0ef9421e38c85e10a36022c6cfc05500a61abc35d830299bb042409d483f96f617442f085af129a2e2c3098cdd0d160c6c35786a70e3e1aec3938c23107e367c07c851b011539360e4876da10e1db241fc56917de2f9c32b86ef0e96220c42c883f0a0e146c5eb808b21d611c45e94d9f8d5e1a9c38f86bb1846367c7058d6504f6387a6cfd1130c3a184c17e820f006200a4016818d1b3e444c238808b0a2215041d6844a9b3f1ae435785430756356c6cf8dc309da39340dd8b4716ca0e5c59f51138a3e444623f808a90bb21a442e86a2a21f218440b510b8f3a440e4358774a203205c87bc8610f41337666e86af0d4e410e18d871e901f1bcc261880f0b35337628a8cdc99db21b43b64cdd96f61abc35d871918462e2c73785410a2242ba668c16f193b04040454c2380a601541814bf5867e0cec4874b7b8d4e1abc18d871c929b2e2c35b86af0c261a9c5bd894d0bb21a1c342858d0e3a163c11a8105008a022c011823506420a740fd494d9716184c821894d046a17843434b8b8d5e184c35385df0d0a0f5c38d494da086)) (q (ReplayFast.packedGroup 6 0x1c928d8c2af062e0b728d7c6d72085109e1f18661084d143628691a6a35b0d04577518588d20fa43339184a3571b8c81b51a9813200ca8d3c6f7234b1b648d1c3210e3d46860fc858ea09f1984827519f8b5e16a2816c6e12059467606686610505438e87181c8a0631b64818519b8c4209d28ccc3e3019a19842125197a32e30ac19c8c64a32f0d1c1a08bf6a32b020404281d4a32712442565191870e12a28c7c175065946363c1875ea31707e48c4c6470b29461e0f68270a30b0e9c220513d8b9644f28c1c4ef0e0d46068548736a2ff078c0fd517d86e20ea28bdc73721da0cb28bcc491095145de1c784a887031fa41c05175a1060b2409a517386fe1f9403551718d9215f28b7c8350b5e1c1a8b6cf9f1f2e12ec79a516b860a0b728b4c0a101a9459e36b85190e3d45962179002a2c71134211516183a6411a420c2390bcd20ee1f1848d107621048618b7f1022148c21381bb098d457e3e18760a2bb05a409a515b8fc244da8acc2a90659455e0f38de0a2ab028406d513d8c8a44f28a9d083026945467d18f9f0e0a3e3a8a7c7e906fd167611282170b39453636c82dea29704f43c68756a2930e3424885030dc212a28a3c469228b0fa486bc64521ad450e05080d6a2830aa4199513f8c8a1b8489ec38d206d44ee3218bf8a27303e406c51318c921ce287ec10303a943c62668520a1d7088484650db845e080a853c6d30e39426e11b85e6a12b0a6c14b808aa1271d843e18294a11f13cc383506f84820cca834c1b91f41415640684c2a0a303dc06c504f847a2122221c615088540be1b883aca03716cc3834de18da244c2149c0e30525352601b8de0980f1cbc6034d458e5643c26a0c72b2125029602880a499bb15c46a2480f8ad6203a64ecd411a9121f60b3908e8be700fc82745f18be617c2439c0ef21f921b637990ea90d7197c84a486980ae41a2433c72f205d16762b5859c90c31cbc80d485f80963372288c56b0a211f0632087c090b708d464e48598e5e426a259c03b0965215e32a90a6909f0f5c837484d82d24142419c35d20a920be04d8182865f1cbc197457d8ad215f2093c039024d166e2b5859a83d700ec0f541e9807607a21c0c03d07010dfe01e837e870700f41c140b5806e02d2058c037016102ce01b80b2816f00dc05b413d809604f209dc04b027504fe025813e8273012c09c412b807204aa067c049019d034e02480d281a301240684209809a0822105c04d0415081e0268206825b00e40964385807a0e12094c03902510e6e027839a873b013c1ce4399809e0e621cfc04f073d1d1e3958746900f21cc419476990fa1da23a9c84f0ea51fb642787ec8f6b213c3da47ab909e1eaa3b8c84f0ee11dee427877a8ff3213c40347f7909e1fe23a8c8610ea11fae43087ea8f6721843d9479190c21e423c2c8610f091f9e43087f68f931f9c3e447bf8fce1efa408c82f1021212642c90da9087216442b483590d2219a3f8c86910691f963f287f0903b1f9440e480b8fca202a3fec7e50ff920ae41588428fc720ac3f147c390561f0a3dbc82b0f6d1eb641587ac8e9f21b43a747e990da1fa23a6c86b0e991ebe43587ae8d47217c351476990b61a8a302c84d0c091d9e424860480d71da403547618ece01aa3afc76100d51d5e3af806a802b1d5c00a47538ea600523aac75500291d463a880148e9f1d3c00a47e18fc21f9c4438742a26f05ec19686a10e560cbc301869b0bfa1d0c40fc87f10e6207c291482d8e5620b2195c72f06550cce3978332865b1cbc19643318e5e0cc2291c72d0a4515fe2b4857e8b0315a42c045838ad2160a877c05121dd2dee2358b7a92d718fc4b551238c7e448a231c73108c51cee398873aa103014c84045a18452168205fc0fd017d422e02b908aa16f1cc485b51358cba42e221bc057086d41d61139074a0bb010482e506180824182107c055041d0eb602b83ac8763015c1d843ab80ae0eaa1d4c05707510ebe02b83ae8bcb015c2f241fd808607f2062c03f0189030601f80c086f715d41bd4135808204d206dc05101b516b62b985ac828f014c0a340d980a2036206ac05101a9035e02880d6818700fc06140c7807e031a2c7c5710b1d164e2b885928b5715cc2d545a98ae616a22d3c5730b4d07ee02181fa8407010c10141ff808607fa100c04304010e3e022838ea0531ca481445918ae216422cac5710b291cfe398873e8e731cc439c512580a244924cec0431339163631d858ca19701548655133849e092c74d474d8e9a0052052c0d501460294311512d9dea06dc7bd4379875a15d41bc86c28933125c24c8032a0233e4c7f985511fe9200630d8619015642ea2cec6570b391d2e395865d084a1d2c8088800a24b03e421590eea2131aa4358871aa1df029406b50358c66079c12a4f8d8dee19942b985d121dd3e0602b84e49a8b15dc30d81ff04e52fd636b91088e4b1bdc36b85070e3d1c8e39186a50e492e2e0b281630e3d2dee33283e9088d27c67c08f0b057e3e324cec073004607fa4c4c01f004206124b5c66508d61a2a3ddc6d70a321c6a238c66508e21a2a3b1d013106101b63b187bb00da24d601f8043066a1f045fa8941068a24423e0c29d04f101b6022858d0f8218dc03689251296250411e86cd12b2232632f887b8e5221ea3ebc155211901b639480450b1a) (ReplayFast.packedGroup 6 0xa4298ec14506054c6e07f8482a63308c40ff53179ba2372c15f8d6aa62b392c73084bb1b394c4e6e281a5035235fc69b93118226026c85d530f8ae215cc986c087010a179a985c65126131ba43a151a18dc6468297cc04b25f23af2983c76509f54c16187881b09f9417e3b087d320bd4c0e15f9301826a3ada97fc647206d4bf615f8eb6a5f7044409a52f9809a0bf476e50818fda206217dd08105f54bde0ef81faa5eb1b7489852f381fa413290ac48d24294bc62ca8233206d4bbe3268276a5271b2494952ed81fa041420a52eb8c7e11ec974c0fb082d4b9e07a9168a5cb1a0433d8622a5c7123429152e18d1a0d9c39152dfa08e022c2f08722a2c7458c2ae51a78a0e469a8dfc68d03ca46fa96bd2d714954b7631785b322d5475e24891d6a30346043a152db8dba1cea347d0af0d1b1a3c303868ca5b318fc23b868490db15ac43652d78a4e293296ac52714ad1df627f877ca5a711342d7866ea5a316ec38352cf857615fa833c57320cd4b361be857ca597220441a8706a593404c867502b8dc240aa963c6e303f24b161a682dc90cb21942bf47c98f92295a961c76f01614b0643287068f931b743e452bf8e1220d442a47c98f92294c95ec63d17f14aee2e486630d091f2639e9131148a18ac3e48a5525060cd45fc864b0c86289452785bb148608fc1a78a410552079c2bf8831257340f419552b7a18e1ee2351c8490d454ac68ff8742a34708cc10147c9a2621cc428a8bf90e7a1824312864b0c860cd45128a4f234629040f387c9250b12a425586b3092a457438f47c9949e4a0c1be92b50b0612b441c81250f920b1c1539284a5071b149418a4d2562293c36486d114aa290428a91a2a56b1acc249871b25670f541c752b1a56244ec52b52b1a50629343638a550a2a1b3c52086c523454ab62928a4aa5074a0c52b92ad149e1b4452086c5255f0d3c39e52ada506295c36286430e714aae328862b08b619ba954c23f06554a0e2988a452506295c36291308b1b0e342c652a78dfa1b0a952c6510dd216ec93f52a38dba1cf293fd27f0e854a8613882770536030294fc46921cd40b6326902ca2d7220c4408775106a15fc38481e522d54a7635a82dca5174a2c441529b83f2191c138529986421c8a403c80710a5485e90b8880a52f16ec2bf88650e114a562488520a52716ec2be4865900e2192948c5af21214a3e13c827503da0914019528d8b6215f2945c8430ce14a26367833b0e6d4a1e8588742a50b1be436152838a6a149c5255281871a12c28d0c647234149fe858866ea407120424580f908951c5624485d1075d1c4608d811d0e2a1c4436151ef833e06ec9174141805a009c0a09202a0e30eb41d4907123dd49f608e811b0d8549ee04c80f301a949e60af81350dca420483f86c2a4ef059426a8146a4eb0424095441b8c0e185420a441388361834209447f81de11fc22f5273824e49c618587d30f1149be1da836d0252494c1bf526d8c8e163a935c0ef100a117c20e9228a4d3039c01b804b02121d7c3c19264a4cf068c05b467d8cfa19dc3115265834604a2931c10b031e04a2843c06900ca018484384fa8b0b0f5431f8584a0db1b8c2ca5065879e168c836906507551e5e3fe879688930db41bf4443888611227a3c04f00963d1a930c5512015497e1bf87e50ee54976082848aa4b701fc290525981fe122292bc1390022081a92ac3cf075d494e3f2878aa4a319b4807524f811202042444727812e1c9a926c3bb09fd492e306862104e1492610e803b0096053c87047ad83b2017c03087b70fa61eb4105830d0b6607aa923c5210dae1bd43615245893612843615243885e035a2c2c585071d047e08f86c2a483199c37e85a8a47f0424094523d855e1b0a0f1c1e303fd48ee167813485b308cc016908305b248e62c481fe85eb162c2f642e985ea0ba436142fb85f61b0a91bd1e5025148d60858197025148ce21684df075148c604d80c0a45f023c06880b30eef33b43bb522d824e47c409d522b856e00ca906c08f01a51e669068778830304340c0813b0f221e62914c09901e6035a3a2d013207a1d12913c6bf0d620c0a912c6970d3e488e3a19221a04e0caa90fc09d01fe030290ec22f03fd486e295852f151d48660dc814d241e04343bc87910275439602290e4a42f20d438452158dda13cc26147698ed2218a6adcd5b0af9484e34d832aa423043409c520f812e0342906c79102713c3e01c803d00763c3a905c6fd0b59482632f824110f5481e1e18e58a40b392470285991cc5480e24c84e6a4031bbc86790bd0a210a0e1208282a05f0f2481751ff906a22028fec1d903d147ee13281fca3f3011401f8414a3ef03ec06351f586ba3f7a8f9c0f501b147c63c1878ea3df199c31151ed814206128f5c0f3018d47a632f8742a3cf087c87051e58ee21e1a8f1cd9f0279477e87091dea3c31ba43a351df903213f28eec6f92349476e3788746a3b304640a3514d862e45328d1c6f92345475e37286c2a3ab192c8e9c3510e81350632f8d40a3a3199c37d83a70b4d473e1ed85eca39b079c368857ea397180c19951c9a04a219a8e3c313238b0abc83951c3867621828e0c65f0e914536157914ca35f1be48d751bf8b5e15fa8dec31b0da61c7a8ddc6eb10b946e608081d4a36f1b7c1a78740a36b090443351b38636))) (q (q (ReplayFast.packedGroup 6 0xdfaa33c0fd2871519607b9168a033406422f5463857e04b2a30c76d039d1c5621684cd0e2a1482a2fc787025551760db9370a8b7181c30b8270a08308dc82040a78152029c3115459820a08dc34182a4a8af040c245541b81fe506a05cc0b9006551561588032a8a700c40fe5451886603e424150f982c243e2840d08106fd513e31f8b7b289b03dc05252c5855e4b12a25c6ab0d661c7aa24c5750ae61af435884e3288f0f2c1d54799a77604343cc5445a2061e34068800b0271496e041925aa887221c3a4542fa85e1042a20c6ff09d150fe19f8a7aa51b189c946543d81ea450aa1dc0fb2873026c82654378c7e08dc34190e5082150d63149288a8671b1c8c0543181760914055542f8c9a4134209542d8cc6169a407c3970b66203a720c1091c8148fe0a5923e856f137c0a34121856e048a08fc121023d50ae20081af2853023ca14502b8c8a40aaa14c0df0165509e01e83bd21c150961b683b506fd508e010801902d60f5c045534ba69602caa10c3cd01154efe04b93bea83f0f2c21783a8a83b10f4914511d8252447427e439f873e1ff4035541b881a0302a0cd0e10f46072aa0bc3cd02de13342ab92470759505623d838ea8270afc9c8427987b6502a137c26f0c1e09e2a08c13d0f2e0e72a07c6fd0bd1503615c812aa81705bc9d652a7805a083c15b92a6a813162c2f45081a10213eaa03c19727f150161e783aca8071b840ff540183f64bfc0ff53ff81f603029fec0fb20994fee07583fd01654fe604880b2a7ef0edc1cc511f829a06d488f813aa7eb08e404553f3829e08949c4c139061e1f4c3ca4e4182964e2472053f18c1a112a9f7c08f01be03422ecc5d90c761a1a9f6d27d028d4fae0e490df061d4fa60b89062a7cf0be418086c2a7cb0f341d453e38f3e073a9c2c10927094f861fd837ea7bf026407980c085df04440a342e785de0b9c36153dd846641629eccced0fd24f62484c49d094a0ba2483c909120e022a9edc3d70ab614829ecc40303520dfc00780b2a49b013c92653d78032008404553d5802e007c04553d3809606d4871437386e60e3a9e8c3d7085a13341d453cf826a1b5c84153cd809e0db48b953cb8cce16a29e4c2d322b9498e0a99262a78f0b4c82e409d813a027c31153c589a24ec29e1c039039e1e7c3d0878309fe0014094481b8a02206c18853c18b160e3a97bc22725ed4efe21080d0a77b06ec13d80cea77706ec907537580724dd29dcc03902ae0f0c9ba53b794fa299c19d8adea76b0db42cc839aa767023c1fe80b4853f190414f53b182ca47629d7c0f320994eb601f80fb011510ae21584350c454eae1da836d07320dfc3f487f4a75312ec09d53a781fe102404f80c2a74b021404385a30bd54e8e10b830a85eb0f5417a51018396440427d45898b120b929d0c16509a2051a9cfc04d273b1d849cdc7d306154e6602683bb0b321d843dbc7b70415479e01d815100960f1c8f35397829a04340da911f02714e560ab8129223a13ea9c9c4db023a051a9c8c21d06154e3e21e83a883d7084c0ec81eaa71b10f48a1538b8922141c36b84aea71347c409453878912120c31f8418a70b06949c1c1cb211204a29c0c3c9087a45f2820c10520814dfe01e83bf21c14dc604b80ce834f1b7c36d81fe83274dc40d381931a414df625d8da0a4cf039c9335379814242ea989d313159948660709218a6cf186c9bc4e21a6ce37b471082c31ae54dee0708d54a3a7192c35491d2a6f309dc90e8274981f16646075377857a0554093504b829639060848138994716c46514e3f9c7e39041de8e589bd337a48258df6a6eb43843c38128a6e7026406a5349a69207229b8cdb7032234b29b7c043007e09da9b2d0e10e0a4d929b6c0e726d70244058521d8ae215dc90e536981e2038c6aa5367a6ce35d415d8d6ca6cf0af415f8deea6cb1f441864de9843e08646f44e3f878a0f0471f536381ce03bc698536199e22b4a549ca930b662a429afc01f00de03029aed3291b894d6e16a9318a6b301340248d4ca6af4d5c70b82151c0d4d5e11182191bf94cc61e69330a6ab4ca4739535384f6357299cc1951b814a9631392a4a65315c42b993289af705340a98d9b25f635ea6cfc13b1b3e13ea994d32926722b662db85bb15b14d4606f90e0a69f2064280534da0c201c498852fb82be4bea9a5c76d03954d263ce878d02714c662b88577263133c62b88573159e16cc5664ceb99d633a42dd8cf099d716cc2db8cea8f8b40f43e253479b6a36bc15f8d688527013413d82929baf15ec6eb5345829a04ea849c0ed21254d0e027804b1b2d4d06060933f804e04d299ec6b10d7a15cc2ba84e909ce10b41d5533b9ce639943828e2ca67315c42b98ae395c616cc56d53378a9e153472a531d8d621afc98e53358ae215dc11981fea66710cc914429f853e1a2a66ec077010203fc0828cdc905720ac3b053318ae615d426683aca65f2284451808a913f227444f808aa65b0f441c7532b853208e43434c238d621afc611531180824c42994c5710ae62b9656e8aeb0b622b92993c06b0fca0e12534c5710ae629ac53485b114cd4c961e880ff081a122a991c40d09514c8643f902506594c7e2b8857300ea01cc2f3515f9bc606540d2915f1b8a35fc03890609a3b06940d48d1ca6272b3c2d88ad0a2bf06549894291a2be) (ReplayFast.packedGroup 6 0x1d0c2fd8522aacb139c37d908aaac7140c2b05561974205e451c4c1fa2761ce431e8c1eaabf199431f846b0d09556632f9558978f0ce45e3555d867a295aaadc25b04ce188aaacc65d17a5555e2d7868caaab11dc34655538cc616aaaa8c4770ac52cf6328865d1679461629d91848abf1c1c33784ef0abd553ea459180aa9b05e45a4554b8b92169aaa4c6410d0d54ae331952aa9cf16eca7355478b7652928fcc63f008a00fca8591f8874b0e942d6554580fe0a92aa1c3a306f555060b681d4aa5b011401f8418a65754b498542318462516c995552b8c7654aaa9fc3d909054b062dd92c1252554f6397823f1e830f7c7a04487890e42e2a9dc651217154e62b985e31ce554de313828b239a540e8939034a7ff1bf4a81483781364ffa163c1e7239a20dc16347c5855208fc0f383310f8a0b1aa9ac2a90dd2488e32f8241244554ce0538182a64305d49908742aa630cc4a97d03d106154b643f9025255154ae2e48686a9eb0f8ca7a50f7a1ee04fa82ad055110154a630b8274aa4f197c9ec50378c7640daa92c64104e5548e31b93d8aa4319743a1551f8c8209d2464c33f047e18dc464549d8552522ca4e928899d316ec674505f8442417aa8ec10b24e5546e07a80d6a45708a415242b5856a48aaa8ccff51ff21c147ef5517a90a531c34555158086010417155138cca11ac3445511a0264c2aa82c46b2a0a5432a87c227041d17e630085f8816b023c06f80b4a9db15ac1f194eca89f513c4b554af88d652ba9c3c5c90d1147e603e8045007e01dc9c391f8aa1b18fc23594d8aa1711aca84c3e90829535e05394d6aa0f01140218594a37715ac8dd5505a5f21112a81c6670b4d157e226855eaa0305ec0ba8acaa9ff191420a54fd8daa52c2a7dd045285153e61e284fea9ef1bd42d354f58cc221223dac2070f6a1e4aa68c64f29a153ce0ef820ea9e3442c0e5534b8122039c0c8934aa363194c33846d98db246c2a77c56b0cb22122a76c659218d53a632994e8a9d703bc88f54e988a219baa73d293100f201c33754e582f22d528cfd09710860a043388205233d1d9e3f88766a9c71cbc410882710ba2c643008332a9c313fc935483b872e20ec43642778c1a188413b54cf87d2533aa6fc043007e09baa6ec17502f62b22a6dc46929b30fa420b54d7823e063212bc0af0c72095aa6ac0fd01853d0631c88489dc73d040dc8ee2a9a70f8c29154d18b6e19c2a67c469088d53366898cff0b663422686c5bb1a19532e4218672a52f189c94b54c9813a0302a63c0fd018d531630394c38c2a1042782c37d25253bee77d81a51e09530632a8670a97f1bd42d450c180564302a5ec06b1016117a782cefb03363d4a77dcefb032a3c121d2c057074a00caa5dc165028d52e62db8cfaa56f02bc95b54b78056035aa5ad2f10bd640daa59c413082e01141f554b18b2a4bc40fd54af87d218fc5bd92f9082d52b67538f6b2957026c06254a9a18e2142a53c29d0c821a2a94ec6a52539461e1219186a94b1dd4421857f049619c2a51c5af0ce1528631786cd0afd11ce23c8472a93f189c2dd877510864a4c1fd866ea42f485c985528b8ca2189c98585bb251552768c092b990de17f495c50d1a1a22532a4dc17b0e921d1c2fe85fb0d32301aa4cc3cf075142a681490a92381525e014802d03094ade145823d256e095a95fd2bf0ce152561a2823d051640a481a947d8f7e21e2888c47d2221505e31486cf0dd24c2c2dd8883110221fc3ba88350eb215fc38482bb0e6d4f4e94490ed2385463e1548339231d4aa6154833725514f0e0a993c2a79b05349e9481b82ba206a982c15d260941961169064a48f15cc92350178e56405a38ac5550e2942061df9080a707054c9c15385829a4e1288ed331282d055e0ab911ca7330ed49e652b584324e6224dc49b256949ce0aa927286f3015c1bc547182ba51f2a19c3c728e11e660dd8798a23f043488f52a7a1964a9a9ecc6e928654ef607393d8a4f3025c9de51ef81be47ba0a0c079028149a60a69268a44b044493c45f98bf2489233fc2370cfd51ae1e3946aa8c70554a3150f980a643e2962c31325894efe07293bea76b0f049da53a982a24ea29d9c0e5276535ee0ad8d7aa6571904995526582a64992917c0df245d524e1dc8448a923054493a521b8a4e486aa04c2332811523e2199138a8f30f3ca3c5475846651d291cc23324714f6e0b793daa8630fb4a1842ef82be0bba17ac23305e94f061ea93c0a3fb084c8fe4cdd8c123372949c62725254d9e3049366a6db06449b6486d8cb221b295dc63b257548ce1e59232a41b037c90651fb845e47ea2cec6ef0b3944f636a913c90bf052c42f45118dde14429d7c229041d2136020884ca5f302649d7518b80924be2371c6e3231545f61e4917c88c7182c231508b8792422a83ac04320e9405e2b59017219d51561599454a91b1234603548b8bde17dc91152c7855e0c4c96350f5846a43d2a44c38f0056030aa43c22f03f5521607f80c6a9071b842c95481879610b41d7540987aa5022a3fc49f094e1b0aa3ec705061d51ee025815109fd46ae0fd91ab03f919fe33f8267054951e62d183aaa28703e42199142a8ef183422354758b1607faa39c10b02ae066c0945471844a51be0ae84fea8db1904344546b82ba1c142805469807a1fac27f80098012)) (q (ReplayFast.packedGroup 6 0x16cc613554395e62b842d98ae8a8ef51dc7ad819f1d2d51de0ca81a91d1943a68748f0d03523a02874c1a521d14fc624884e8a5934b2443153099f763f6c1268eb0a1d306bc74b496f8c0e51da4b2c6072ae5258e020803f00863c5474d81a31f05257e1a28349265d23be29389de8e37141c38d480f8bbe178404545ab8b56203c02b80510dba23bc4af873912bb181c9f848ef8b5601d495e880f00de015c028841d25ea121480d45ab91de25940288057101e25744b7895f0b56258a4b7c469088525764bb896f12b9406e803900308423bca4b7c537115523be477896f25ea25da4bdc66500ae01441f490e892e71bac80d49698cba4c22407c96912ee203c4b2896f8a6a22aa4b4c80f12ca4bd4477c9630a4a2572407c96311de257c2d5c5030a2a25cc02b805500e601d42778961091a25bc4bb913b257a2fe44b485ed0c0e203c2d58a7e92df14ac4ae897b0d8e1bb4246805700aa197485c8881101a20d42618707072e16bc53f9553227e25bcae6896891df155c2aa8021003e23bc4b1818d0a2a57ec53f805100e601d44b995430cca25bc2f585b72bfb44b47d1554380ae0144aa155fb80ae01443339543888a2ecc306895d17f214ac4bb552d8cca18342148684a9ef1744a7b54ad868e57ca9eec04327b95086029805709d94086326929e87cb0f94291501789763d3a689c0c1018e190404e4cfd80ae5082310c6210c1e54b2671c3e9070e550a5d9c3e908d21112575cbb315d5329e19f823f1853197c43d48258de2209232bc657047e18e480b4bb399c62ecc2968ca6976730a45d995fd1a26318e1a890b69853338c63195fb067a0924671817925ea329c0578cfd18520d3ca564cfda5ea329c11f833d19c605e415483310fba1ef4810913b03ce33f2afec52f19c557ee2978d12abf305d4a69c3410fb1472e246882523960ccc43f85fd0e8533d624694d299a70f2c1d647e18fc2334a648c6950e6d2b4e954902722691f863f08cf515a614b497a8c90a18b15a431790c5225d57de120832eabeb15cc2b885e8a4431dd48e6487b90f657d434a9220abeb1d0c348887aabe718a439b55f1846607f2af7cf4303723b92aa7c6f12301522e04d80328fc314bc56946998d421a643f0906ea573522caa792b90e6d57b6372804300820b82407c659101d4abe1f492aeabd73b8479f81b91f1d424e3979092abd316cc43655cb891a05ec29150ed867e2164876912ea12705ec1f195cb0fba208c3cdc79b2369114e0bd83e3037a114c3ee88232bd11e6e350852288a7070c066866107c609043978569212e1ffcae59185233a0a148cc8627042a114c84941bd82f60f8c0de879b21864094af4c5230d4241ba847c6ed211d46162b49184abcf03c4a5e55e583c2091aaf1c175066157863108410abbf3f4c2bd8faca0bf417c33845118b661442aeec335225d576e2d795d4abb34e6c3ca55d7a00e156c7d051858c66413a5e9cbd317ae46145f355d58cc64b62ae9c4ef089a159a86fc159039e437c1854d4184823502925d24b2ba3193420855cf89ea0e6c26355cd8dd24c2c8ff92d0ab8f1bc455c51bf853a46fcae352138e921d1c2fe9212ab970904a7a54e3a9c6148aae4c5e90d19571e320945b0d1557163d587d0a2f70d040ba91810d3645ea5b1c5b116c5570e3288748ab8316c4436483b8de620eaadfc105090956f6585828b160156ee3749216a0bf03c482f4d038b6e16c4681482b8a2a408a2e3c82b0b8d56e61e683aca4ff194493f53f586fa12a2630c29d2a3d31361ec93f4987b061c0bb8f7894ff31346308c3d0a5a29fa630d2f518c156ce37c872098c356cc63055b786361be438f55b3ab66313239dc3510e7556d628391bc8b1f1b842c7418989220622ad9c52f14fd56c68ff90b8a4af1e443d99256ab5f023c06755ad84d2519aad5c6d30e7156a61e9804500a203dc87a55a782ce4182ad2c0c5018e52aca6391f7004e01fc09a8efaab470fa42358410ab43009c03f8134904318fc41050ab82124dd22d4d0ab25ee16a2118c299046154e62b89538a9db1cb4a765471844a51c293cc0e324f105060388140a70f18ec9c351f9a24647e2a85c63f2a15473631991cca37b1be48de51b78c7a46da96ec6cd25b945ae364916aa73f00ec9cf559f810217b241fc633239a079c41f559d8b9244fa413c15326e9208623b868a8c032084413885d16321804198559b8c7e1a14a1b868aa55f11ac22046df8dbe4abaaccc6432a0d565e14e834d0dc607e494d945b0f820914a0d94a6ab2b1d7481055938ca6115c33755918c9e19baac7c643236d56362dd8ae08ed315a43b492d0a45b0424916558b84820caaac4c5af2941561e1b8838ea397409486191caa5ff1b8497f55858cca1112ac1c4570ce55606328866eaaff039c87153878cc64e1aabec5af2599460e370913f071a16bc8c184a89b3f05446cf556b8dca12a425683892ad555ee25684b10a260e3a8e5d1cb0a4555e60ef94748c6315a43189570aaef0a74abac641202955ce30a8418aae31cbc32f8241109155be0ba8b4eaadb4a4c968837d09de12a2968c6c925a1551e3649546a98718fc23b83db07a6530c96c556b8266022aab4c6c90c6215faab3c5030a7615725bed56716fa0ce451c5567866e0cf4535549ba26e409ca4d48259632221c3ef8825091a) (q (ReplayFast.packedGroup 6 0x7062f0829f058a1aa40e08baf163a28fc2978ba4963b0ec435492c5053a2ff42b88c250d9a18bc538833507621af43548a0117922c74aff824102ea4bec19787dd0eea4b342584baf98664b145de41c1853e0ec4308861b0c120ae40e08c6d177a0a741398af5140257fc97d9317294e2fbc5b690eb19ba05d423784772452331491880cd1a852e0e150820e83830a7c1d8861117060a7450094a7175e296415c83b12bfe4bec98b8b0d03822f8c23b853717a12ebe30d8609053e0ec414e8273007e0b145d78571150e0ae41d886bd0aea1aa48af95ff25f64c5c59581c118b611dcabd4baf8c36182414f83b1053a09cc01f82b918460b142b885730aee15d48e187dd1632428c43c8baf19f62b8429b8c9f017611ac8af8033197a57fc0a2886d19952ebeaee85e097070ae45b0c3530bc30a7c61182c507621af435f86a905ba178458182a1053a0a8c5b08bbd12462e0c5c98e210676057c71a90af21ca0f6c2544b618762178414e829f16c21aa414f86bf05ba30cc5fe833f1c71178630d86a9053e1afc16e85710c1209c42f08b61186630945fe8b1d21da05d45384b618ae22ebc636909116c12ebe2b89029068a21bc6f7903d03ce4aa462f45e1975e2ef45c18b73172618bc9e9429f876215c42bb8c27076218443048687053e0ec430885710aee57c411995f50bbf0f64a53429f98d60ec4354892f0086308c35886110ae218242bb86a90bbe1784af8829f0d16022c5c58b0298d7010c61183b10d523414635810302de203c4974d058d621aa438f4c6b876215c42bb86a9125e4cd434195f1185b0d341b442c58d5216bc49782c4975710341c749f58a9e391a4f6c5730aea13541d642c58b5e0ec430886090d0e15c44fa8d0513da0b142d78c6b076127d616285af076215cc4fa8c2d1756343c635cd072675309e1178bb1853a07f25d5c2c5185a2eac2d983b10d7e15c42b985770d520a8414e81fd17620d5c63582dd067e441c6134d079606059461186110c1242bc1eb868494031844304868693eb27d42d98a0097771c148464bb1977616cc5d84cef808a15c42ba83d1282a411a162c2c5185b16bc30483b10c221a1a162c30517560ec42b88573050e30b41898361053a309c1628baf068a38e2162ccef0b6629fc1628bb099df2eec63582c5868a0b12616c5af2c112eae35485af0ae2341c2b98d110b6624bc68c4b038ae615dc9d7922688bb375c6e543b18d520ec422e85af125e499222ece73185a0ae4b01845d076257fc99a8b0325f638825b0c3371bdd2c0e2b985710bc60cd41ac86b105724cd497d9317105615c487591d316062d840e08cef17c654dc5d54b61947e2b84a9b8a5896072c345b09537160543ae5b68af5038233da616d0eb2236580c35f86a9261e30b416f530f8d7e15c42bb86a9069a57c461682e0a237117430486a90e7230ca875c6a9125e54e2848cd0703ce2ef266bc2bf24e530b6aff85730ae2178c8d982ee976f00ec10e877c96b32d64293911a96b3335c2988c8888bb1174b01960b2bfe57ec35886a90e3e20ac2838ad718b62d649d881751b8d1176b06960b0b5e57ec3809603076218a42b885730a9242441ed8c2d1c5a179c84d8e09042208cc8ca8e1b009a37e46f28bb701da00ec0ec8159066a4234187912f08ba1f2c43b87af10865644105509187621524b0696032c16501498785af2bf61c0484886290ae6389c0ea8ddd02b214d457488e711c6288c32781c527ea19bc338845d21d558362b88ae12c1a14d4677560dabf6580c358882aac1757ecb04c6a9125d57eeafd83b0ac070ec418d95fba4ca54e2848c4ef212257ec27786b10d521c7cb015607944658162978b54ac0715cc2b885e309de4244739560181da437aaffd4b9244d42461d886a90b5e424493255fb863654e29fac8550fe21af435486cd27ea15f2ab9cdf91c36093469c54b9845a432aa02c5710ae6020c04085e6a4cb15cc932527789461042932d2650b7616c468752658ae215cca5c8d049a1719b470d4d018ae215dc13187c7845e07f2162c2a90da208fc0f390350f8e0b12667c6bd0d5233061e984ac98cf002c9324bb78ae615c42f186b10d520da45b4c71f07b6426a1d8c5731a161ac430886190d7e15c42ba86a9176e178c18d8beb18ce2da4616871f06060f6c2f380811a0249dc0a28ccf280a0ec46608445089615542a0527796d2184430c92772742112c66080cd1ab134065b480d522d2009c9d08ce702f637025dbcbb70ae234044fd85731a1655cc18d831315d616cc8af8aeea6f304649bc55738ae234042b98d0b0d621aa438e8aeb235b16cc7394bb786b22eda616c6b10ae215cc35485e3045a1c7c1ed85e6976f06fcab985711a021afc35495fb18ce2bacaff85af176e474c68b862f0d9a30b416e81e50afe1fc443a91ad225d30b6358861b0ae218242b9933504e2459c84d4bb78b5e15c46808577176e57c431986d9185a1b4471082a9066e049416355ff837e55ccafd8aeb0d621aa438e55fb98ce15c468085731a16182435487010b66178c71a8741235a345aab9c5711a0215cc685861b0c120c6c18985e315d64c6461685b31bee378c0f3836306ce09c45db43b18ae615d420e80cd072e0ec46a95353a6a6381aaa9c3d7091154de11e9536a17f0f64afa4c31892242fa613cc31184a) (ReplayFast.packedGroup 6 0x474c6374c739b56067c6914141830e390c6398140997339cc6858e5c8283032402285730282422c65c807507660f441e98ccf1002041c0888cc70a92182430c84170d521ce4661819f1a3e34bc69981bb0976367a663c6bd0d6213a43048619082e1aa439c8cc3033e324c68f8d2f1a6612ec6634cc39b7636f4637c42118dd32ee30886090d0932e665b86190ae218242ba838f082e040c65c855b03a932e630486190ae215d41c78417020632dc2b9814121161af402480c9008a1aa42568cb900e608444008111197636fc6908dbb1b0a0ee401b80df02a212ec983854903a932ee0cf8d3899731af435484ad0c1218642b88575071e105c0818cb70ae60504845804521f23704045933d197206840cf8d2d05a6308a65cc0491b7e34846dd8d85077200dc06f81b302a212ec6db89a905a60b5c2948db51b5e08749834cb7808a1af42b88575010e0214038807f02de330c1c741418192184430c85710aea050422283d102060e3c65b816f267532de30c861101920504222844b196b156487e41418c32011435885710c1215cc2ba8057079240bc400838f082e11a4236842d03aa05bc0a04c738192390c30886190ae215cc2ba80fb175631cc84583c9205e111c1c7853b26624cec0ea4c73830e35f472186191756184406484452c2618243548c730aae1ce465c8cb50a5e32ea639c6191756184406484452c2632dc639533b808a1af40428071198755ac6e04cb98a6a14a465c4cb78c322eac30880c9088a41f407d86bd0c3618243548389095a059c39c9109196e4cec9ad836306ce17cc01393d5063a04d265bccc30a5e32da83ec0fb008a1ac430885710c1215cc1ea95011b16059c0ea907d108220ac2f14dc18d7a1aa41c484ad02ce4f5c09a4c7381f6031c8e98c6f9b8231cc2978c6e9b8314b429b8cb89afb390c6e09415033635f2a0acdc11c962eac72b83b701ca1ac435e86190c22032422296130946138c730854b2c2e1dfc405845f07e65052b0bc0e527760bbc6ce54159cae39842a5855d2829584e5d596131cb958565d58e5cac2715cc20e908b08423942162c6110ae218242b985e3058a1a2a5d5c5710aea0f445d556119cae1084725560f82c24762b06c05302324992b05c5552c07040caffc16f03a957ee35e85710aea1aa4667838f095a577630c86090aae05bc20b959181f607526c5c1010d621aa411b82c51b1601c40ea83671055540635e86a9095953960b390fca917059c0ea541598e214b465a47778eee02c2a09c4bb223d5016420882aa7eb1ac435e805300ae13a28d4c05123510c3610b830ca69f479c9a753b182d64c8e1eb852099d715c42b98ceaa437044485d4c93a436324c9914a938ae215cc5494a8f8a9e06a45474c938a5214b46495323a4362b542928a98a62f04449d0530f85724bea664cac90a622a32643c5330a6a321a663ccc7155e14d466452cd8d7a1aa42544d1980a23462669c5730aea334a932c5770aea00fca4552078f421f3c88dc15528254466111924ca20f023c05850ed84721c6485f50eb81de072a859c04d04321d7a680c30d2b8a07a216fc6bf0d52340416f921c963b18443048b1d29721a1a850c22d217d42462d985b115d538e60dc8d429baf375c71ac1b5036e34fa704c671216657ca5b4c6b10ae215cc3548b690e39375e6c481bb1a8d346602085770aea028408980329a235404a728a229a1f1e740e44c6d9a1e0d1c19c8c6c9a1f2bd419d8a869a0f363c6d085991b2d309e6138a3e99f714548844cdd9bbe35f469a92691b39317e62f8e4698b7316c6ec4ccb883a422a662c2350c321af430486a9082e12b407e9078997b32f41e383c51ca932f69038e6298d70eec1dc8e6298bf39642cc8e0298b737342cc8de2986711746f14bbd84721ac42b885730d5221046c58bae9727309c5de8a3f06822e4a613cc2718da0d245434c27867e0cf457a41c18382309635486090e712ff68e6952f25512f8e9ea904c97a30f0c2324bc987b60b121d8c239217d0b1611b95f483830704162823907621844304831b217e0d6c34542c583820ec416286110c120d8434342c583820b141d885711c6a2f2498c8df717c62f448488c3297a32f4488c4be38c3618248504bd1868a0cfc5fe4bc9862607025b0c5710ae608e45b04baf8c2218243454b6187aa17a2168c1fd05a209d25acc22d041d28066e58dd10576374a2f0c22921950a7e1db93748527020c04095f4838307041af81c1053e0ec430886bd0d7e15c430485750d520d64345868705ba040caff92fb02c20754410957a838317840e0824905260ae41a94293876217841ab8a0116b20a4c611829f0d7e1aa461982e1076231b42f0835703822bd45b6817516c243ac6e58dcf1b5609349888d2296c3184435e85710c1215d435488210d160f648bb4b59853e1afc354829318660b841d88b6116b20bba5b0c6110c1257fc581868696b30a4c57a8c6d0a062db48758175030e36aa149c1c10492178414f8c23076219ac30886bf0c121aa45b095ed05c20d5c500868b2bfe0f6417e811105de42ec8d9808d2bea08445d784a30a06061c5ac92f91c3637946b08e091b8e06dc1494b598c32182420c8b58975f184430483b10d160924ab986110d7a182435493232a2d2e0e10e82211bd52d860e0824916c12c762b985771705))))) (q (q (q (ReplayFast.packedGroup 6 0x59c03280530222362c40040659c86128c2b8857507a20e3c1f98bab0ae6107484586b10d7a13a4032876f28521ea469a40659c86128c2b9841d21161af435884e90ae215d41e8838f1756113402286090d52243498a80650e7211dc6ff8cfb038219745598abb156e2ae431794e680cb040c20e84891c9634d40328e60921b128c2b9908b0d7a1ac427487a98ab214f22dac55929c9019606f8037221e059c08180490c3618241dc806528f635c46c9935b20c636346c781d90b6a35f411c8d9104e6022c126827b121916d66c787b31a0e082a032c167020615c42bb8211011601540328de917624d5a032c06504220ee42b885730bd21c0427e84bb1b4914fe2b9841d211615c42ba8dd90842376c6ef83d117560e3c69183f328521dbc3c2853f094637743d98d2301be00dc0248c731bc635f4a5c8dcf1b9a09ec10a82071ae207646e8935b1b9514fe35e86a91ad612b491f85550a7e3622069c1411c86034c2da8dd90f5215c42ba83c9071e0fcc2b9908b00ae032430886190d7a1aa46ed8447266237741e18aa5095a4c442a587271b552a9630c8609082d1ea66ec8573211610b46ef45b59c8615c430485730aea16d41e8810317560e3c3d48e0529b611dc6ff8aa5154633ec8488e4e8f5315c42ba83d1071e15cc8458469020638122dac0c91c86011430886190ae215cc2da83d50f52015c845902f088e14ec8ca85e9177a1c923d4c6190c22032422285711c8616d41ea80450d6215cc45987a90bd22ef45fa8e4307aa15c42b985e7116615d41c7861925d643923d4c237045a383c700827b148d16d606486110c3216d42228e4f0c2215c43048573154a1ea455145b58c22186430485732116111c99884618d0a44249aa40d38282032472186110c3215c42b9839108c2034c65b85b5088a39645528aa30b6232ec55345b58b6a0d7c70d45b5a58215c42ba83d1071e0fcca14876b220648343b7878519da037c01b8049019215cc2bb827b0b6a4d4c107822b044e08447158df71ae2518c73184a31afd16d608183910d7a1aa41dd82230ebe16d409284ad18df156c70245b59756011463785b500a62004088909a8b6b4cec25183d1267a15c42ba838f1756040c3048e0529b615642da4c6f829215c42ba83d1071e2eac081860921564cec2518e0529b61564637533b8ae615dc6b78d67041e08ac0a78d72a157362c84dc2fd1add362eb0781030d621af425184e30ab20752660c14b215532de1c883d51982037c0718cb7175635f46944cc18ae215d41ea838f07e60e44660876f2852426c65bc3d50192184430c84451a6232dc45993ad046e08b46c58e1104f6380a960cbab1a7133062ba857107aa0e3c1c880c91982362c84dc1031bfe381665b81d49bff1ac42b885730d5211dc2ad85e310821c7a6c5c6110c3211145234cc187aa0114a5c8cc11c0609ec6c58e10998352e41ea8bab1afa330401b8d2704f634a26bec5710ae635f2660ccc1020652e40248dfd06ba37fc1108d711c0a156caff4cc182061e142b8857507aa0e3c024827b198211dc341909b06ba383284dc2171ae257fc7094d71877251ba660c57107aa1ac42b986a90bce178c420909b046638346f594631ae2128c38f40d38ae215cc2ba8ddb07a22eac1c78d2307e600dc04780df01661dbc3b5910301a63304a5c8dcd04f6373c6bec683213533063c280491bc60eec6398ddd094635ac91f8d8905da37440aa822509fd31ce1dd80490d7a1aa42779433095a37449ad8dcb043e51ec1768d8898df1ac435e84e32c1e16d698a8a9c88c30e441db81411c8631cc2da846091631af42b885750d5233041c745b58c320e4430880c9089a111472185710c1215cc2ba8aa3154a16d420b838f15120f542008d370f5316c43428aa68b6b390c30c83910c2203242268445076e039402480fb0b6a2a7c66387a90a4e31ba3d4ccb711660e249d6821107e622c42b98aa50ae22a8c35e86a91542117c40284ff0f5235a425681550a2a36d45548b610b6637123d4c4a30f5236fa663ca89018e14ac8e98aaa8f5303ec02283f30712117c9d6880504221ea427f947b02ba36146da92fb26b6216c83182b905a636bc6d98db11b6e092c8fe45b581f618641c886110192111445986bd0d5250ecb0693112462474c55584ad0ae22a8c3668e43196e22cc2b98aa50d62184430c86bd09de57ec2768a9f153a149c3798aa10a2a566c55492c1154d118630c86110192113422280e5009215c42b985751b56331cb068d8915462a94459931124ca35ac083814b2a020f4c1c783f3247e4dd43c382110b6a1fe46f184610cd6179a663c0e5089a18642b886090aea105c691838f011e100405983d30ee63774405854b08bd31ce30c83910c220324226844518e6331c667c527153d14fe268853e998f18641c88611019211342228c6e98e718641c88611019211342228c7318de330e2958a9e98e718641c886110192113422283b701ca117c4019103277e29d40bd8a9e98df18243548739155505060648e430c2218640c381411b5631cc5d58ddb01ca066c6b584a31bba152c1e18c6f07e61c9c2228dd90842117c4019103277e05d40bb8c468e4f039406486110c3215cc845902f083a111c22f84df1006375c3934c6f9756376c06486110c3215c42ba838f01060f2406384451bb2) (ReplayFast.packedGroup 6 0x2bac6db866d05ae36cc6d780bf007602646a180490eca51aa3e1c0651a461ac405c86a90e42266c7218bab197a4cdc2b8857725f604d463a8e010f86384c100826d1caf06ac6db4e019c024d7263ac02717560114308861b0ae218242bb868918ea02fc8fd92f307124a82709c19500c9380699489ac98eb009c01086110c121a2497980fd0532022a4d6c0651c8615cc6d08c75223e12d4817499b9c862eac05c8cbd00ca4cdc02286bd0ae215dc2ba86a9010e0214038807f02920e3cab584ad025e0fcc97d915d269a07fc01980990f8620246e288419a0e3572404c6b10d521c8465e8065265219ac4018d071aaa355c6a8870510e5200e6df8dbd176221ca3e1c065037e390c022915f058e06546df8daf269e3612163c195176102e672186b107aa540405c808502d22fd4afa40f38da20b1a05cc5710aea390c1ea838f07e654040328bab266e15cc079815b0172015c845902f2622107425a82951b7a065488f8d9909be395a14ac3c308be43ec27d40b980ca03cc0ad85710aea390c1ea838f07e654045d593370172391c1e1829500e608441168233262238046f88dbb009a00ec0ca877c817303cc2b885751c860f541c783f32a0201945d59337037e1ac435e80b90f860a546de960d262213a46cc84bb0ace26b23e1c3b9009e056c039821104664c446d7803b260e12d425d82ef1b0902e607980651c8654045d59337032a02e214ac5710ae657d42f387010cd621ca05cc1730772013c032815b0ae215d472183d5071e0fcc5d580450ae615dc14a87c32bea179c380866b20fa014c08880b921c91f0e10882330f8637ca14ac3b9009e01940ad85710aea390c1ea838f07e615cc14a866b08ca21cc4028701221e17a4a0484fb042212d425d84ff05de00ec6c642958772013c0ad85710ae6179c2f1821104661c0428088131032443c88190e124d6426c01d8d4a81e715c42ba8e4307aa0e3ca80806517564cdc0df85731caa266c9888dbf032a0a54724804f076e03cc2f38841042208cc6918df50f8700ec3be429580ca06547218573205e12d488f8d9b09be3982079c66b1c86540403281bf17564cdc1ea85710aea0e3c4cd93111b7e39541f98619076e1194401880922061f0c84d8d5701e64be487294370492084414a8e12a13706dc9df499b9caa014402b931f12f6355c72484210ace266a83ec8731b7a391ca098d9899df0f542b88573108233bc5b050639a1634dc6998d2502b615348314cfb80ca03842b98e4307a24cf48178c6b1c0a4d0c5d58d0b19f634dc6998d1f1a5e34942a684bb20c7087c9834cfb9c862eac685806501c215c42ba83d1071e0fcca14876f19f613fa6ffc1b501a537062b98e4307a24cf48178c6b268615c42ba838f07e61af435484ad17560194022857726b6342c6e0805101f234640199079011a084411a8dff1c4f03b40738d289bff38146ff875f19da02cc2a68d3298d731ac72483c71c9d38160ad814d1b3537fe870875f0f4633b40e580b31a3e06d46904dc19a164d0c6ae8d571a96346c69f8d53078e056c2a6821f01ce364625d93069b1719b46a784211c1d35fe027804d1c0135ae20094289a47056c0ac8e269a1700ec01b8d249a0f01240328e430ae606dc0e5879d0f46440c907841d211633ec870803b1be64efc6f84cfb8422432c6f44ceb836e53c4a2e4cb781de4dea659cd3d1aee35e4658c42108fd32be01c803b1ad931d66e28e591b4253ac639ce6326fa393a637cda10776365a5d8cdbf1b8a1c146da4aa58a5e31d2069c10d1b3d019603280d31bc9070616b933481a7390c06981c10ae215d45d890d31c0a2a941c74bb19ac203d49b98bb0977b342c7394bb18c121aa430c86bd0ae215d420b8bb12af5070672186bd01a6070435484ad175635845d8cd191a72067c6e34aa58c32182408192e881a7390c06981c1838211862ad960284e710bc84541c1894622c430886190c1215cc20b81410aae140c81784410381050607d95fe81a7390c06981410aea15c4354846107aa0e3c6be8bab02061ac430d86090ae62a9438f85e3281211ac139957314592a962b8857507aa0e3c11c8b6106423702230c5710aea0f541c780450d6215cc35482c50e3e21045de897b1165050623081408a7f33ac3f04461a212390c06986bd0ae218242b985750d520f445d5838f095a1184a6d8559211651241779315195e32c48d68cb288c3390c1e8810308c212246b084331cd911861e886bd0d5212b40b380450c2218243438d6100a242ba069c0d31ac2040c20e80d881a7107430c860901a6128c4588417038348a46b040d38d6215c42b986a901a60504162871f10820d9c5d741418c22182423040d3a1a6184430480d307aa1182069c41d0c3215c430485730aea0e3c2ae841718de31cc2f1932924523572032ce430282034c29f8e430c3215c4304857500ca07040b38bb1071e105c07d81d5176207042518573083a422cb08857118de2a94639c6b10ae215cca028cfa98df182430c85710aea0e3c20b861120fa1a125d8c573083a422c1ea890d176232ec9944bb18d621eea0e0c6bd0d5212b42b9841d21160704b084aa58bc64ca4486ce590842393a0e0c5710aea0f4caee838e80cb390c03286bd0d52070425647a9829648b20e0c10318dd01967218bab0ae6107484580c9008a)) (q (ReplayFast.packedGroup 6 0x8ac19984e3a08e1c82115c03709fe1dbc059808d01a904be0c985731c86021c0ed827318d61af435483d1095a3464103806501da39940ad85710aea0e3c1f98047025e0ccc115804f118a232c46b85b31c9d08ae01b85711a9213fc124824d0ede41d49fc8dae83b71af43548e43010e0f442568193040e01940768e6502b615c42ba838f07e6011c0ed82c7025e0ccc0ee822a866734dc178c54d265211dc9b0412f8d621aa40978720858f15c42ba83d1071e15cc0278049118a232c6a98d5d0b62422c23588d0845700dc2b884ff1a921dbc124824d285241d46a542078446086c1108df726b638aa0eece430ae631ac1e3908b085a39a20edc06501da0a1c0c98e6502b615c42ba8e43010e0f441c783f3008e4d5c9ac81db006e07747038d4d078e53ea0eec065008e021c2b885751c860f441c78e650326076c01b9359050e4d5c076815b07e607746ae83c70a9a1df20eec0370ae650a413d876f0ed613fc8818c6b199648320edc5710ae634dc68d8d270a9a09ec5278a51149a16c423b8a5283270194732815b0d7a1aa4721808707a212b40238d7d1c4e064c0ee81db1a4e346c694827b0a9a33ac0c38d2083b74d6472183d11afa01942b88575071e0fcc2b9803703b637f46a7854d285208ac3b78cef1c1a085c6b88e0f1c2a10b484541dd83261af435484ad0d621afc2b9805104e633bc18182ef291e138a0c9c0550325076e032815b0ae215d472183d1071e0fcc0ed8d4d0a9a5184a1441db9c860f442d785710aea0e3c1f98065042a0b1ca14827b0ede1dac5278a4325061ecc881820728ba07640ed81dd066654bc2c042c78ae215d472183d1071e019435886bf0a9a08ac6778d5106064bec15c90de84574c7c23b88be832742846778d04825f15cc2bb822b041d021e0238065037e18643048417025e021c69984010ace2a3a043c065025e03bc72185710aea18240238619082e0e3c1e483d50766021c458933702b6064c27d910f0f420b1c0d48195035634bc6908d2d009e418416b9062858f03bc0e7419380ca04bc72185710aea18240238619082e0e3c1e483d50766022404388b1096a064c1778c728327182430c84170d621aa40c98225043e0b1c1788721035210045498a9685e34d6c6f48df109760bc46c642c79a4a4d6c69541938c12186420b82c7266e15c42bb8193006e342c9ad81ff1a560ae4382881a858f013c9a18d2f0f864bec0d4929911ad064e0ad80ef0c12186420b933721c21d7c40c8ced0a021d943e184bb1082064c16382d325f63692420d337037e159c6784809883a151a3e1cd2f0352100454947659a321f0c69787651aa51f0e25a84bb23b2347c69f8765835235aa097ce430ae215d430480470c32105c1c783c907aa0ecc4588065266e39546988e591c8e056c01b80e7009e1d9409793068ecb089410f8e2526b637ca097c4b509760bbc6cc404780ca390c02286bd0d522eac02380dd01de03b465b8e1100a2026485d80bf1c6606ac3b284ad175639640288045013242ec9ef8bab0d621aa4097838918ea331439093288ecb540411b812f21c9011e35e86a9008e12b22dcc1b7196108d60ca81a51ad102e60d28d78808f02e47218bab00ca184430c82351a325834988805727ea4d7c22283f30eca011c6ae8c73121a2662023c0572c1a381465e93370f862024023880b103a119472a8e471b3212ec27d4047808e15c442085b30b72223c0354841808e15c42b989e31122170403548098ae215cc2dd85b713c51f0e02b960d1c0a32f499b87c3101620742808e551aae3924210845e8f8718643088057088a0154023960d1c0a32f430485730f861a249ab806b111a224c4488d8b18bd1f0eb068e050ae215dc8fd95ad1bd201ac0d5803b1bdd1d969fa805700aa15c42b988cd118e22e49028c5f18e616cc2d88872846b266c7218bab017232f403293370eca4d6c11a8d7b25f604d463a88411c021c043e188091b891f0e7218bab197a01943e189ad221e14046cd8df5009600ec10f84fe935b1e840e581b51c6a36649ef83f324d521060328d7b197a4cdc0df8e43008a457c0ca88098ae636fc6d78d850076087c0259307096a12ec8178dba846b1d9403282d3046a200e0ca8e56846b18243b2935b0d7a18647218bab017232f40329337008a18444048689046a03f44d6884102b6381472a8053100641e4ab580990792355c2228e490842331c54f48418c2218247218bab0d1203f411a935b00ca341c2f08de9108201449ef838920f121066a588411a9926b66e28dbf1b5e056c10f88410bc236c2420c03b1359202605c8841101237124d6c04d0ef921063b2935b1c862eac05c8065266e1f0c404d2992651200e029921a8f87390c5d58cbd00ca01142bb85751cc626b40ad80530222341c01980991ab91d967218bab017232f40329337008a1ac42b885730aee15d435487211a461f0c3b288031c024ca402981111b8a00cc04c8d5d19d6341c8fd8e172a1e4d4a401c0651a46390c5d58cbd0c221afc2b886090aee1aa4335868923f60b7405f82690132531c1f98803101221023b2c7c30172390c5d580650c221afc2b886090aee1aa43b2866b0d1247ec16e8269298e0fcc0ca88028ecb01940ca87c300ca348c35880b90d521c847218bab197a4cdc6e28dbf1b7a36d45d881ab044a) (q (ReplayFast.packedGroup 6 0x4d5a178c0650456054c0438cc11b8a58346d042df85be18443048067058e1a2499442e3808e393c9988e6881730b7c02386110c12019c16386891c86128c03280b92652396216fce5d008e182428a861100ce0b1c3448bbd15a201940d2822a858f011c72182c70e322d82163c2731c86011c032822b07a615c42b982e30bc6179c2838211046640bc16381a500ca08ac0a981cf27861e7c1db878305bd0b1e1158e251be6481c16342e380ce2eba16fc22b00ca37c471181a528c50b1e13980650456054c7218047094602e40e7427380ce019407780ed1c21084e0238e430ae60b1c13982131b750b1e6a993311ab1084e2b982732286392a103cdc51aba450c73440679c86011c1e98609094622c430c8067082e35f403281bf008a15cc103805104e61784ad482df1bd2084c8a193791cd2392c1dd8cdc8427390c02383d30c12128c458861900ce105c6be82070bc256a416f8de90ae609cc6bf822b00ca054c721804707a6182425188b10c32019c20b8d7d1ce634e46e38e5101ce084a103c0650456019c7218047094622c41f98e6d26620b8c1038d1b1a8608d6073926323ca04ba103ce430c12011c25188b10c32019c20b820707a635f403282c70456054c08283f3008a038411a805302ca20040458107042204a49ba87870ee250a469b83bb1a5d0b8e1158e43008e0f4c30484a31162186403384171afa0414032804526624f1411a8d1b1aba354c69f83bb24d2089410c8d5127d2353211ac22b1c86011c25188b100ce081c1f9823505c650a43b78785247e3692171ce411a3d08d603280e102a600e4721804707a6182425188b10c32019c20b8d7d040e0fcc2b985770372347c6378da128524ebc67690b31b1d08ae721804709463602033c06700ca153cb0a8e4284270eec0434067845656b407e85770ae247ec7218bab008e128c1e98065008a1af435f806701de32dc6bc8df31b7a014404c85e12b52498c85d8e031c4a1e2409182bf02ca022c11b87ad1cb1019e11595ad1c862eac1038047094622c41f98065037e08d46bc8d69042634f40db82e30efe440c405879d0396019c22f8727084235da171c065036e390c02384a30ae6426c9078ccb1aed084e2bb857123f6390c02384a3046a35b45d58d79045656b465788b107e60f4c03280450d7a1afc02880990bc256a485d8d6f1ae6048c026821302b227b46bb83b729c108d607e9373045656b407e85770ae247ec7218bab040e011c1e98065008a08d487a82e305e211e46c285770ae247ec7218047094603f402283d321ea08acad69347175636f435f86a905c2184430c857302ca27b40458445046e08a46d88dbb1b8a10846074479821606dc9c142f180ca054c721804707a635446a18d551a9634fc10e89ed1aa6013c1db808685c7019409b82e2846b01940a9805300ae1c8411a82e382124e0c71a8e38846b390c02384a311620fcc0328d971a7e36141db85b8845703f42bb857123f6390c5d58207008e0f4c2518065008a184430c86bf0d520b8c11582f12b5243d465b805300ae111423c8721046a365c69f8d8d1b2a10841618944846b01940a98235247d1c860328cb71aaa36640dc938488f318643088057088a014c03281531c86011c25186a90d7e0b8c2b989f508f237cc7198d551b320b0c0dc922d129e0e5c4a244798a9e0192178c06505e2153c23c44e3876e438223cc0650456054c2bb857123f6390c02384a31c42081c09687890fa62eac71293911be50cce1dd90e085e3390c023822b040e01940a985770ae247ec2518e21025a1e243e98bab05e20184077830b1c490bc672180470456081c03281530aee15c48fd84a31c420b4609682358f064f8a115ce43008e128c2bb857123f632bc07e8bab040e0f4c03280451af2153c077822b00a605944f690f5011635dc6b98211009e0edc0ac877c8457390c02384a31ace2c0c032814d1c86011c2518bab1af2153c07e820711620fcc1e980452b5243d469e8057037235dc1db8cb2840f390c02384a300ca347410395ad045606ac6ba422b834a0192103ce43008e128c11a806483bb15c42bb935723f637a20edc61b0ae218242bb8deb05a24c620c9cc67016505163af8ced025f06449fc4087831e042c9ba4047810e01940d480471a71021e7328e43010e0f442b88575071e011c03280450ae615dc0c9812f045607740ed833301ce05149d782f11c2d07762b88573020a11ec23c8e170a9a4c4a0a2ce43008a021c1e885710aea0e3c0c984e304560194732815b008e15cc0ed8333006e081c13982c7028a0774822420780ca011c04385710aea390c1e8838f1cca064c022822b03b60ccc01b84e302b631ac6bf820709fe1dbc0a2422b83261af43548087095a014c0108c231b824d6c67d414583260194732815b0ae215d4721808707a20e3c1f98047008a15cc0ed8333045602cc817808d267a051485d44e38d7a1aa425685710aee08446f4935726b607fc5818053020a55aa115c037016650a40068d5d1a9a4ad46a9420783260194732815b0ae215d4721808707a20e3c1f986bd008e01142bb805101f2076c19980e7045608446f4956b03fd076e35886a909c504be0c980651cca056c2b885751c86021c1e8838f07e61af435484ad008e0114358857301da081c0ed805101f209cc635812f1afe) (ReplayFast.packedGroup 6 0x575c8078f271ffa400c0a980e70b8a4e6246bc04b229523461d385e89197544443748b18cde224ea8888509123223c021902b007e0114a858527139216ec4e0488fa5ea1f844fe8527139921ce03c8041008a01f443948419406223c4208996911f448c47789d290e712ac94a84b0908314ac4e948198086011437087fb8c7616523e1c52513bd1ede0dd8f328f6b3df41618f8a8f67010402286a50d6612c23d8c6c1095d1eb636a91888eff259c36d89748ecb15a486387b920691d2e8e683372a051c9e02080450a0612aa36dc6db2b311c8615783132bd91a2637282af2a29186e07b922a8bc308b41e785a30bcd16e61e4958687a702241d0820e85e300dc0249350858f0204042933f20990a66072942684e706d40a693488413127425286c283b70884b0040638a4e29e202fca7900be29ec36e85271509017e543805f0dae2a0a02fc6e514b61b1437086dd14fa2a140318a810b76194431786e900be42b2031c06314ee1b8453e86dd150a18bc37486e514b61b1450681db14ea1974104913483b7199423794a7145242a4521406380c61b8453e86dd150a18bc37486e514b61b1450681db14ea1974a90820991064f643ba8335068a28a48df8a43089a11dc0668a7307be1d2a0edc6dd150a1aa4353853b0cca29e4a27852b14e5018e36e8a850dc229f43728a5b282e2a0202fc88327b256ec3ba92ce80b33694023837d0d7a1aa402c805f00c6076a103c0210269076e02c82df01ba57fa05fc7052609018e2ad84a880bf11e402c805f017e182430c804706fa0374031802708220302031c1670d7e15c42bb86a900c604d40ed91fb06ca0b7205fc05900be02fc031836703b74da46a780e51c2102fe9ad805900be037430d802706c60d9c2f9405980be064c06e82730326017c14c81db1b56043402c86bd0d7e048c06e80270e660f4c0138dab008e0df42b8857723f602e405f8c331ba6068409893b680b3064c6d5805f007e03742b8857700c6351c07180971b9e47ec05c8dcb0bc2016402b8cd30796081c1634059808e064c6ec836d1bc60164030803d1b9a316c0ec80150e9e1ff43d893b5019608220edc05f0326011c1be85710ae615dc1788ddb03b64994031805500ae351c0718dcf23f602e46198c5b13c5076e023811303b511e602381db86fa1aa40ed42f18326037423c42998326037414c82f11bb611e607291691a8d0bc602f80dd053250e48e9804706fa1af435482f1022612c2178c1930ae64994031807500aa015c4f98d4718b6038c6be8dce8533017c0c9804706fa15c430485770d520bc414c80631a8e038c6e791fb017230cc39c8dab1bae15c45af42998d7a0bc401386bf0246064c06e80211b56011c1be86b10ae21aa4254813128460a649ad8e448533037402f904d03260a6413483d39b9e038c06a8d4685330f5c06e904d007e064c30d85f31ba602e487a82990342378c5008a6885e3064c02f80dd04e7376c07293731a8d018e01f85770aea46a202fcd3905e20f4c02f80e90326373c06e948b2a01017e2f08b0304e602e41e982c719a6064c02f806300c2011c23c83671bba373462d8dd906da12ec1ce94110ff600443db44799606064c1b38d88858f1ac435e82c709d109ce69c80e901d6064c6ed82731c210f4e17880dd2bfe064c6f242f19a72064c16f82f10ab615546ef42f181d63972171c6190c12106216fc04706fa4b32163c3cb267909ce1b38b028327064c07380e11a364d8ca478d3484571e9c109c7cd0615064e07081931ac1081e87a8b0283b71af425841938132037406a40b987b235f2033c36d073101963da8138808f390c0328067008e389c5d58272808f01947218047094602e468e88b10456019c1f98193058e34e411a82070422088c112821f03b638320c9c0b90456390c02384a311620fcc0328193046a34d49988d2e832701947218047094602e468e81930f1e18244588619082e08ac1f9857304260b7c084923f03721e1c9a28771096a50a48178d2e85bf390c02383d305be392c4f68d9c85bf4cc46cb93c51b750b1e0328e43008e128c05c8d1d032622c4115815300720fcc027875f077634e411a8207840e1dbc3c2923f1cda36949e28dc6840f01947218047094622c41f9822b0c12186420b8d39046a347403385710aee50a49338249040e57c4ab940b99c862eac05c80650a9e39720c9ce43008e08ac032878324c602e425188b107e6064c91f82c717560b7cb06854f1b310b7e05c80650a9e36f2163c0471a42347c9e28d348173019411581530072019c7218047094622c41f980b91756389c68e82c705be0b8c3cf87a1032634a488c8d2e85c701947218047094602e45d58d1d00ce389c1158153039d0b7e16380b91c86011c25188b10ae6422c817846b08d2141c29f42c780ca390c02384a301722eac68e80671c4e08ac0a982df058e4f8c0328e43008e128c68e80671c4e08ac0a988b107e61e0c0c9812d1a560ae415f93351a490b1e0328e43008e128c05c8bab1a3a019c713822b02a622c41f982c685bf01947218047094602e45d58d1d00ce389c115815311620fcc87682c79a6e4f8c0c9cced0f06064a05cc609058e09cc7218047094622c430c841700ca08ac05c847905c6069416f42e38456019417181a5009e0edc178447980ce15cc2bb8211041e)))) (q (q (ReplayFast.packedGroup 6 0x10c02289fd0dd2165478c825100da247c39089550d960afc0f392bf13d216bca41406d803a01b44fe4595803a005c4fb8595251627a22cac077002e01ec15286e9003a27dc2de8043008a191c37185950b22255436285af12ea188415d92168f670a2c48f94df069a0cd44aa859392ea1c9c31089fd0de24e2c4dd4251803a005c4fb862d123e01b63d994de8037010c02295070b261894a5140198e42255200bc01d00da005c39089550032005c00e818b11b900660f387b8802f006c0368041007e46dc3448251049a3a9c7408017057e0d547524017807e006400b88a1128223ac0c181751d190946036801b0d1246dc2de823d007e010c74d8fb104a21f04450835912c51f0636d85bd0cbe062c46188a70f820aa43a286210da61b9c6f0418b807e010c74d80411e2a006400b819703163d723e0c5bd114e54d446a4689807e010c89943dd8082010c7d782c31e35006e00d833525b6006c19a801d07ba1a244aa43dd803a006c894806c8037007400d83dd0f7320644f446218552488a1eec01d00361c844aa806d0086079c1ee83571f590f760218fb0803716f432f806d047a1c8436d801d0036252c3bf92a905521f7491190970dd21bbc14089e7129a278200dc72b0b7a197c036823d0e4200fc02180450c66006c3dc83dd03ce1d9474d83f91f650f762de823d0cbe22844a0862104ad006e00d801700da092439585bd0cbe08f4390863d048e1cc41ee88a11282427c4a343dd8c6600fc021804503ce1d947d68df907ba4b9420a47b98b7a08f432f894312b640d4310c7450f7101b600e806d25b600fc02187c1123d01b600e8621123e1904439806d13f921ce00e87b392ea1c9e37483350b7a007491182a9069a2552310c351236e18f419a85bd0cbe243c48882410552218491187dd0dd21bbc84b891d21a224622dec5bd003a24ec1a786890b7b249400e893b0db624dc2de81e712160d4403b807d00f601e444f8931216e14b449445ef86a2537a2dec93100f201dc00c8017008601ec03e8927113e062c0bc8f5c89131b4c8ea4035867629a200ec035003a14ac29889be806b007401a89830a4e25fa01ac07700fa17bc335801d008a00fc2098489083a010c8158041095613bc03c807b006a1b5c29085ed096a16f48078fff20b64eac80245bd808640ac00e85ef00f201dc03d807d111e2244ae69104806b011401f8413089a00742f78629008221cc9c585bd2b0216bc01a45bd8bde2144809953b1356149c4d34035808a010400e8873271601dc2f7866b00f600fc03e841309120fa420c864d054a181c021902b0f6601e400c8621006a16f42d885bf0e4e169c82d842f1d323eac7888ed9035e03a40248cc1028e3cda310c5ef0cd601dc01a85b10af61c9c2d3905b0c411c9e4ed8527138918860228ffc806b275c29389c0803b17bc3358041007e00d400e8043008a01ec03e889d0c42253c255884b0e4e40ac20985ed089a11a42aa95d70752403c7dd8eb11e4e3ff40a99003043e039c9cc47278082011425584ef113a212c2f786510086263c363890d2b9a16bca4189848c431b5c37286c5113a17bc020803f00860114255872709de22ecaf9833511de263c4a9862120524bbc48e48ef8dc21b5cae688ef130922ee2f7886f20264c2c2f78651217226da44ec52b117517be44e85ef0a56272244ec8190bde227448985ef128a1c8448a85ef0c6a0104022892b17560d1449a86e90de2279c9c589ae926b197c8c0492b80f201dc03d807d12be08f432f85ef0e5601e403b807b00fa44bc86288770eea24ac05783f9203e4cba495d12f10ee1ef42f7823d0cbe1cac86283e10c6a09640f3894692271c8432085ef0c6a244c48a892b126a4822495c03f008624ac19a87c092572454489865f0c8217bc31a873323021ba4378892b00da26da495c041008a4e2c4b849158d9a1b3c5d549138bde227629b889c919314b449845ef91921c8448a85ef128620644c2862f12524f4c4ad45ef8bde448c48945ef925617bc3178bab103224dc3a4887f204a470c4b3492b9256448c4a4492b807e010c367892b16c221fc3ac8737066a09dc8fc492b807e0114a8580410dd21bc4377892b2716007403e83a9136624e633194f6922b1c84464898d12a2246c021902b13ca18bc2b489389227244c293891494d3090461448c98e42232243dc33f10f524ae4c79123111d23264648a6916062ebc1a286371256448c5d8492b868a18dc4958bb1931e549c494492ba05221bc809803f008a542c4478969068a18dca93892a975f18dc03c807700f601f449289530cbe257c9ec4a698d8e1b3c4a948c991921b343678a69175720644a548c996061ccc036863f125223244ad4b61807e01148f4874312521974a85892a927324e432f872b007e0114326896d0482470c3ee884907ba1062581c939119225b2549c31b0e4529a64f2898d0daa27b2528d03d2026484a500c883108656024fac91f0db6245a4f6c043008a19142ca49df8ca219c24d6c63d2b551eb602180450f59266e2d7892e929325242938946929b08144a6497d8096330245dc5371175253e02080450922140c25749458a56244a486c6e900820114255872709de25f4ad8870691df010401f8035003a010c022807b00fa40ac255841322461c9c226855508d217b44f283a91d62) (ReplayFast.packedGroup 6 0x197c5f647bb8dea175c3dd4951869e29aa4a7d5590e9125360ae939c844f089ca7940c3813a030a4a5c9170d15110622083d9240525261ec848a928f0a2ca604945826a00b40fd437b89d60dea4a1ce851d5e12ec755494190da42f489a491b81fa0a92192c3250646246c2398566927f1c641b4493b8a2a46ba49bc2bd24e5203e64988cf19a9005e00b880e926b005c67e468f802e1a3a498c0172ad50e9600b83a4856b005c15a4473802e11ca495c017222124a600b90f8924f005ca2a4925802e43d2491c0172081247e00b92de923b005c9474499802e126248dc01722c1200600b88009233005c84a485b802e216a48bc017215d0fae00b83ea89d7005c2754915802e4162019c0170065022e00b808a9227005c823491182a23642487c275048a060a3a0cea7049a3ec20d3c1a70e81243600b83d72169242e0a7813891df054425d8421052923ae248922491cb18ccaa344e3809e138a371c16f0dc509ce0868272803308fc00c48dd809e35c246ac401151d223e37891ca81e718cc07942998cca223a024c04905311d2e11f874a919f14a464348c982c2075241dc6cf29591a6632f86988cb3196441d47c5866e1f12007c14b001d1d96085876480cf0ed4033448f81ee03521f2c48f07c9125e24b8ce29187037cad748bb8dca4b1216ec6e505b91ece24887b2914f012c7a748a18dca48e244fc6e525b92276372916a9133189ca52489184364e7a447c3e92a0920fe368883e8f8b1b443e248738e5a53d2430c6c9252d1c561ec871490a700f49cc449b8d56126a093c01707b608dc668400f8212049a001c3fd28d21dbc0598003001e01122c4c6e50b112146132946689c703bc271484b8eb2409415492890bee0caa423c017071a125427583eb01761062420d221110520660ba95f68fef41fc10447c38a6a23323b1d30b0ec64a4a3e0c4910a0e0fe23dcc6070c1a11123d9c05700a6141c37b84e88f5b152c7cc47a59de641a47a7477f85f21b0a21cc43f0872188a3b2c19926ed0b8637282e085d3058c9c982e88dcf0abc37347278baa3e92390c01718991c6e6498abe816f039c0d480b68dcf1bfc8eb46e3a1a614820a2c03702891b6e0da813a8d13273c46c852f13fd0e663bd87f701a2003c1cc438386da0ed41c14675877a00f407781590ebd17bea0d84aa8b7b039c0778eac8b2b124437b87a48b270e5c90a4591810602042f543f98dae12b2097c0e7025d0f7637684f325a10d861b08cf70a662bd21b0c5310a6e2b5a13bc6f70dae1c6a129cf1d03463a9a128c0f92485062e325807d84de09d40f081fe80f7005c04590f5046e1c7203bc01700a6361a036c5d30d09011601e83fd077a45ca00bc721002d010674181b91ced005e00b893f12f209040208a0300ee0cec154806d13f618a44728045251101e631493d280ef005c4ac406d8082005c420404590de40f4198817913a5010e7e88ea104a63eb2020c01713a64bd44cb87c310961b6c02089c111864bd42968984808301e403b807b00fa010444f88c925ea24a2020d2bd0082005c2b48d150c4e19544e6872d11aa4bd45fc92a3131e192c19a83e1256e2472020c017257a27ec36e92a30dbe16ec8ea833512b254dc491403f8c7a1a2a00ec6330ec9006619e81e72b2a4aa200bc019007e122400e872112a625c400b833911a9005e2de8019007e122400e83510c964dbc4b886db13ce005c57586270c2e08eca6f82870e42254c32f862110c21b9c37787dd233e27ba01fc721002e16f401f80410086246c02283dd12210116022801d008624742de80170e4200fc02082bb04a10116021818b1131010e2de80170e4200fc0208019008a08f431981e70d121f02020c9510516243a01fc0170e4201dc03d82a5008200fc0218f191d4206bc450404380ee005c03d82a5003a0104021806d123a3eb478c82bf06363f3a036c5bd002e0064390804500ee01ec15280431dad011603b807b054a1b6c020803f0086279448b894b05163eb478c8ea1008a0afc7e88fcf06c6230c0d18f88808b010401f8253058639f200ec07b002e01f400c86db0e0217b437487210b7a0074020804300da0114143828b0bde27d4488890f0d9216ec310921705760af4789406d8dd2005c2de896d12a2188419c88ce808b006436d86e90e4216f400e928b0efe252c310833911850066390801d12aa01b400c801700ee010c03d8045054a3eb2022c01d06c227f4036801713ee16f432f803f00860114945930b13d2220c32388430b2216bc33886750c5611344c98975082a1c9c13b43618032010402183f906c23c521fcc5bd002e00744fb897507bb218458c88872b850d8615e825186360f72036c01d002e27dc2de8041008a0a1c145891f29be0cd42c94019803a005c4fb85bd0082011400c82870f65006e0cb8f648033007400c801d0b7a006c12089748037007400b89f700da006c48f87ad13d2189c020804504a20fe442889df0af63c7c16182bf1fde0d847f043f98b7a197c00e831b12ea1d1415d83dc84a3007400b89f700da006c48f87ad13d2189c2de865f0082010c0228f192bbe0b0c33889750e8a214200dc06d003a005c4fb85bd0cbe1cac03b803f008a01ec124823d0c5a079c15289e91fa63a8470c86d5003627b4429899307f2211a036c01d002e27dc2de865f0082)) (q (ReplayFast.packedGroup 6 0x3e6c0da8f4a975f10349e043c980ae0f240454bad8a9e40225d5c15303911dde3bb93ee973f042409e4911809624425cccf5103723bd25cbc0d12206343a199cf2916063d42188c04f0665002601e83110f9a1f443f4800921c12e161e393648dab06e436a4b6181fe122a595c15524e204b2592c5270a6a2b2a591c63f2b452c5e0da8e409607148425a8afd90be2b4e8f8923e89ab0f3426a81650a412a3e01e9172946b1e348254a0386ce0b748fd826500524ff24fec3bd06da219a4fdc26529a927de7e082151f9d033e0e4910b019d0e0e929838293eb531c8268645013927c60ac8bb693df0894a7c49ed8df613a24f4c5bb17f9019613d80648eff132c3bf49e78322063c740449b93ce126c0da8eba93cf3d6424d8ed293cb05443cc49e193c210041fd8ea893c33fec2018eac93b73b7c2108fd493a708741108fac8e830ef40014043808644cc3a0401b80363a824e7c321105527360d98e969393066c786432b867e08fc31b8c91065527160b681030e4127062b886470c4521ee11f887a935718dc653498f822620ba4bfc14f02120af4095400d801a02c24bcc1e103f5247e35686c1095123ae1b693e0907f162ca2993c08f6f03d49c7843d296d1b4e47582ee8bc3103407f83d102ce506ca42935f011600ac0fa932c8b53056c880437383be168402a83d50b1641d4aad83eb06e5126e0db87b689130214aa243239d863d4c0dc8f2a81e74a8c1a792f5064644ec28a89cf01e6126c39183f906c645742b3802f2659114e0bc8b248883344459543238df21224951834f25ea0c6c369892f01e644ec19181870b5e46f428c851b2b6a4af439887390c0e182430693cf135612c478786c106060d5c1ac85e10a8211049018f470b52114c4c789f123d6247c41f81951eda0fec7b9491f8a5a4a8c19a92bd0912273448f89c5142d114eada92a3069e12242298a0b107e296c0bd89c888a74a8c0c385a92b6a1504369834f066a4af4244898d1df647ac4bc8453178a14945e1497995f22ddc48f8b7488a7274c11e828b12f22c5c6098c1f08a6306a2d4d2a3069e4af44e085a912fe3bec5e0828b1809275e2a88f7493a7296c2968bf0939f1b4c28a928481e74bd4951834f257a1b4c89d92b3093600bc18d80f30a2a20ac25686f5261a04d24e6ca43150228a4a9b8a7c93930cd452d8a7120762902079d2a325ea44ec95990c1091200ac06283d506e616e41a789972b6a4af436991bd09461ce43038541131a110490180f3107e271629289c1a5460d3c2d48a5c81e74a8c1a780f3131e29924d9c9b31ef103ce951834f180603cc61c49bf878614024ddc5511e4526de07b808a936726bc50b954d164526be4d78a7b02ee31224d7c17502f62afa4d5c51b0e22051a2d6c6070b59269e7c78fe90aa23f9a4cbc58b2345263e4c78997134e0afc2008f20934f10047f2499788023ed24c7ce7f1d460afc74c498d931a39fc0cd8e8a931b067c0d78efe930b0fa4333844486474a8c1a784890406468c19190a693070154116808a88971834303805100ae112a41fcacb155e298c5188a9f15a629e241cd261200d1efe7bc8ff7033a3ac2079c2a901e51d2e04180890549062637b81888b972bec5c3817714510cc67b28f75051f19b47bd40f392fe4af436986f9125e16bc89d80f30c6618b464c40f381e6323c4c28c8281e703cc6408c8b0a522a42079c23f066e1c040f3874b1bc24734079883f051e40f441c815506621efc18782590f9a1e0c91a45a9891216a443f90250b964aa457e918f1455172e2448b850b52220c3ba86d3125e16bc8e6913b187516a64bf85cb1306263c62284890572199c2d486f50da60aa419b92a9207a263464f498f930631144c18ca513064af4655897f1306263c4c9d13b193d263e2d88bfc9307172c4bf92bd0912260c1548337255240f44c78c8f0c5a264c8678c8c93270ae436986f50cce455c2d48c8a931f4aa481e833705520ae495e84890da6570c8678ce10dea199c2d48c99131b18cc8ab45a98dea16a22e5c5cb1872172c638897f192a44d463b86f7257a323c31686d305520cdc954903d22ae44ec64545cba57a172cae18c83257a26162948a948b972a6c2948c888b53172c2d44983a57a570c61f497f89122e5c2448b95091214a4515497994be3034605817907c2523248fc17b1eb23cb40dc8ec6864f0c9c42e483d88ee159a347c3390c41147651a868f0a390ac615881fc8d1f28d441e8b9e8a3b2e7c2978bac802f074c0e8891f002e14742ad868e923f074c0e8891f002e11f49704975a5fa3b6a4b8c2210ef920f697a852d1731166e19a92a285c30abc18b82e0896f1bb441e88352376166c25b870692db1b243f888350afe1c240f2830505b9259ea65888292c708cc11c82e092bf042c66b495b82124dda4acc03701d24382407c0f527191c6e6498c7f07e61c6c29b880e92ab03aca03484b8676212a4a7c6512172230ea4f888290cf4fec1fe925e8fbf0abc16e4065842a495c3bc80cf0016003403246d581be53c446145fd910a1d1c44285fd0e911a6e37a85cb0daa1c722fec8852b86149c4a7865f0bfa1a6c3ef8b0710ce2f2a4a9c4cd0a79253e4a992bd110a253a4a9c95512a64af444291db17ad254e4a992bd110a433c7c68be712ab22148e04953a57a22148f085270e92) (q (ReplayFast.packedGroup 6 0x8d664983f3227e08d45e291d10a850c8e26784910a0a19ac81c92f50dba35eca288d8519d232dc191828b1aa10bee398913b0dba1ce493e82fb0b5a178a6a5d1451a95363608c882e9b1727346c58a1692bb4bd436e848112ba33aa5b1d23f11ab1e041d2c78d173d08b689d866b0a0a124436e87390962181c325838f0b7200ac0178031018a2d8c874822d19ae33c46858bfd19f223540258109104e3f5c1119008845b473c2f1822d0749352e8e78d8d0bc5334e6a5898321990cce50c8cd30665363e2f191cf249e363611690cc92bb1ce407c895c9b172ec46c3c4d11ad10b3625182cd0df6352a6c2c4b1264a43a265bca15142e32dc29392f514411d0607587409b033b8c7c842b5855e0ad25dbc62f176d251e31689468db7053436d4d7f829649d25cfc14b173d35f60b39590907f08cc41f4d778cca4aba44fc655233d1da636487688dd71bac44f404581d601120a2c0e70289340610e8d00874b1bec1d24d6d9d6209347dd4ca39f0a3cec0dc8edc84c302741304bad9f2e4eac7ca44ed8a9e2f0c5d6900101da088c6bb4435a27610be6518c9288134f7c04c840924b210d42178d6d09d935ee3988c25059935e697a8351018d35de02790e29aeb182c30e84189ae703e4aa94d718dae1c726b7c54f21d5300e0758c029adb1ac4357826184c241326b5c3e9285d35a680392511fb5201e403857e99471b8494042b5856a45fa572cae51945359e85690b113bd35862dc85cf205d35769ef902125f132460a9812883eb07d46484d159a2a06540d48e8a9a2b3d640cf8e9499ab357468a8cd503423be26aecd1519aa3c226adcd5b1eb2066c7854d5b832a069477f4d59998a0b34305861d0821355e0d581951b7135561f487b90821080e11782029aa7519c64b4d51948a4ab452647d780721f5a339d2870ce50ac61a0833d1601080e15882029a9f3b2413d8f5e9a9b3e847bc81b51e9d328e6518c9a9a970f6ca5a85e29a8f33e40cf83309a870c841b44d3f82163cba690c6ad0605347e68f8d211e19347e0d28d1e9a7b316419c8c1c9a7303940788ede92cb184492289649a1f03a40758fd684a7094c7c949e7a132279c6878f009a6718a43158a989a63087410b8fa68083068c0204d2b82a6056478d449b89363de2694d5ef1f2534964bc862297332e647d14d239d2e10047cd4d2183563c7268fc1b11f25347607080e71cf1346e0d18ea097af2f5c7cd4d1996ba3dec0ca8fa29a2b06c466a819b1ea9272668a89c9032a3c02671c66d1de9098632682610c45337666b833119ba063c6714d15834a27264e48f5a8333065c0cc8ea69a1f068c74642359d663ca47d182351ef534360a681591e7d342e7a88f3d0cda3d2a032c0e300c9341e19082dc9a0b06ec7b54d039dda3dd40dd8f4a99fb2a642288aaa998f331c29b8cc70a5a2d4a4e6ccd7032a0cc2467c8cf139a3e4a03dc0fd00f52ec666b8331036a2ec4606866d1ea133ee25282cc99f33a84759866d1d5933de03a80710a4133c66788f18996f285c65b8a1499e33ca43368f2285a71b94169871c99df1824ad58c9298df09a4a634be797ce31bc76581b91e5d33ae1eb848a98df06dc0da8ebc86470c8c67581b7036a3ae2635cc6f18d62cdc2938b2c99d73b340dd8f3099d328c451985251455338e78c866d1e5130366068f6499c33e6c791818f1ee933761988cd7031e3c8a66bd0571f11324e38d8c9299ab06940d581951df9334e2dd8a1e85970b2c8bf4cd1942e28542938a20999704d49e78027209a0b8a664c5a3060501960a78064919f06ac4674cc7966e14bc5964cc58c12186420842b1a0e60ac416d4c939926332455f4927924e41ca660c15910a5233e0d481951d110b3610482cd19291c6e467871a997b299456a833b14f532de2928a0e978b31fc5e2853515b132ce12e826b0c4532c60b5908324760822657d42f0181329e306919a994b181ca944c97994a325c0d881b31cf532960d58252992f3a440d78f0895cb16ec2db8c9695b319ac56c8ae49917063c6454c9582d6454a387c3fb10a51c3632684168d231c34348870e90cb189c364886525a13246370926c991f2bec19d8b0096570af4595437b86f600ca646d40328011ed63da8f031e0e0aec7844c8b975642249314c8782aa4dd263fcd031a1a33e2043c153010d31de36795f298eb05649f54c73a43a08bc131917f0d852fb60a6885296c72d8c0768bec96c72fb407880e91d252d765b18b5d0b6e2d6a638c3cd21e131be5978c6f16912d8e2dd8b6298df14ac5ab4c6b8a4a14c45a94c678c1e5782172d2f725fe0b92626c03d01de313215ac0730569317e0a690f7039131361de877c8af700ec2bd83c1264d30ce02a822901151ed63da82bd057e3dfa614cedf1eca06ec79e4c1fa3b23d92607cf891dbe06e479e4c0d9f1206d479e45bf83723902001c3fd27f6000c3b785bf0fd60e12605c0eb01be3bb25c2c2251709301607580ef1d2d2f165e287e0979703bc5e54867877a219a601c7870ee2501a4dbc051136d2ff65fe9009077640025fec3c5076e40125f6cbed01ce03bc74f4bed9d1e03ac7c34be79eb63b540dd8f3497af3bb40dc8f4a8dab053436a4bcb81c23bb25e2c5b719d10b460a982d09787153c7eb4bc18c521b1c7044bbd8c16187420b4bb7a25e1b346ad4bb19eea) (ReplayFast.packedGroup 6 0xdf494648658b7621925c0cc7f2999175e19c833d17010e861d085d727fd211e363870683df40ac8c181ef108d373e37491e89b9b022c48b87269b9741ac1d747f78df247743fb914c939f1bd44e748478c9a211a6e3c52f19cd37161a08bf08a471b2c15485229b831b8481b4db98c8a36e26dfc131024536f633394be8c031ad438f45238c02148a249c493232136e61c686e1296136de0729019241d36d62dd91cc9b670aa444746018e5e180267ac17919e936c62db8bc09b5f0df45db4daba2de220242fc85f0d1531c60b58c709b4b54f428e4d9da3d2366e813906e9b333dac0ca8f929b2b184c30e84469b231ad438e4d8f8d561acc38e4cf1aa5a56120cbccf1032e33e26c5c027069a04d23ccc0df0f31361e01c918d0ec9361610b82211f7d35ee68e80df1da935e614e954893af0f3c9d2898283eb16e40fa83c88bbb275c7ad45db8bba176c0454d758122025c73c4d4981e208846a44d518df22f32690c6f91a421c7a4a4c3d513050946128802b283d1c5e082868312911c4e38b87130d8527ee4fd82650052521a061c67b0185323e6478337068a2ca23bbc08f0eed3166275919100652d5e5ab852f1691307660e8c591aa1346668c8d73830e15044d945ef813617ba5e8c7f917a13566440883511061dd42dd889d0d8255b269ec5bb113921062dd884098b330741a3834916f12ea66ac8ba906920d045c44ba997520cf462c4cbd997a34f465e8341068e2fca0f6c31303da1f7a6accad5287e28ca6a8ca65068a28ca60ecba915aa0d0c60e4d4b84ca080a68dc22524990dd61ba932c9a3315043bf4d0b947a149c51840c38d020a740614ce98d6612a266bca8514de0cdc51e4bf795022bb419f8a3889db16bc276446788da119c4894b7d96fa2e341a18bf699a718a43168a3c99a326ac5174ccfa32e29ac576833b1501280650095c2997303fc9184cb78106567a5e6c6e524792e5e0708b96970b05745c24bc78e96497251aca350f392f168d286b5206110d631b843497631a0c1b44b7586922dd25d6c33f068a296a5b0c6e925621c22581c6c90e11295e52b8bc71799273632884870a451516216854492cb18bc8c0447ba04a1d64195447588f611d404541e183c208bc8d54839848600ca3d6c8390f5a3e72061c0ff0185207e1f1881f2a411dfe7d0854d201518563bf8a808c1b183430a868a88370e6420d94d6912b29742928a628c7b18f439c403f8cca00fa42fc66309aa5722162c6110c120b14342477fa552409c8f046db9e923d442cc8f3a8b5b3af413d8f3a89ab0f6c1eb868c89a72c64a2144c980a2015c22144a18c7e544a240d02723d110d6317851c87470e8c019442f8946278220ac5050a124f52207c0e104e51026803854f1f4105061ab81408037006c78c43998c16187420a433386da0ed41ce43239a363c62165c23304da0b2a17dc3e921dd01060c78040859b37240da8da8832f065c198426190be0e643c9422d829a07220e1c10d0db50506335822d0ae615c40a08cb90a0e178a0a0c22d008e0df433583d70a0e070c0a082e328ad08d6023837d24b20b8c24041c3984a011c2b885730cd6386c6f295390446064c29f8b5d18fe070c2988e6d10a61334728422d8cd6141c11a822d2c060f6c130840f0cd608d4283822d232a473c1ed8261092210ba130d13b232a17b2116c1870a0e08d411682610a121244204866b0646135c26a82fb1926352c16692291392406c5508ccf15550c8e2838235045a0984284840907b619ac1918333081f324c166c4a50946356435786fb059a19142f14333a27640e41a782c70bd90c8e6a689c906650986204823507b6141c33580ff264a49645b0840f1b1e0f6c28486e119a508b6335823507b6102413084cf09a2141c116843484c3134425a80ff24b22d842078323083a0fa4218818704c237246f38da924323592204c2350a0e19ac20484910a12132426b84d505f6324c26b8413177a12843bf44c98992061ca3b8d4d196d1326283840909a2133c1168235086b19ac6498d4b0a8508b697a86dd1af608b2204c2350a0e19ac6c78491081210d436992fb0946182c16b906c881319ac28382350812363c89d818728ee353466844b1942e149c50a44098cd6141c11a8d8f2276132426785ad086908d611a81410a0e102411a8d8709aa1344282866b096a12c4992925916c210748e883f3227e2eb46c6896524f62f14896440989a635a4269823509221414283866b01fe49645b0840923a244fc0c3849b1a3232da269c2350a0a141c2668b03030e27345d8889509a52c0e33580ff24b22d842078d7907d24744218913f04c22f1473a496596ba403a11ac509046a257487e81871a8d25760c39476846b08d4268850912ba43f46b4495d846a13446b48507046a13444ae85050cd635cc07c91d1091644fc56c900e92bb08d428381870cd6134426a895d09ae32dc73795fd0efe324c35686e112ca13b62d38ad8846b0d6411a8d69046a33e42668cd7035200dc0c384d399ae342c0a68bfd176213b46c543339e4e2c0c7a74235830e19ac11a84b10a0e0ccc2518507192644fc6ba8cfb0df62f1480743338a1214144e48d4d192644fc19944b1892244ec97a86dd12ba16e42698d7b096108d60c38234864710cc6b942358646133c28382350b5b128c67d8d751925)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x214c72846bd817206ac0d48d2d031e34d235bc269184a324a358c0b9031e200a354c0b90ae215cc4c8898b0b66261a134c2df04d21554736468781721a1ca9c44498326011c7258cc11c5109a616f85730aea1aa4134804706fa331430886090892378c6ed83fb0d0a1a1e05c85730ae22b9464c9091194111260c98269008e08d42a486110c121a14023837d1c7e331405c85710ae639cc72e8ae50172011c2b8857307f61a1c64c8ca1100a42443f584491c9d09a605c826905bd1aa628195b884d318442b886090ae62f24134468787f61192233c0b91002015c02986b10d7a15c42b9942119ee4c544dc89b1136a16cc734429381720a4a169c10507ae2492134c68b0bc508d61fd8e5c817333bc05c846105bd081e110894c838301c410340b98636308c646851b01721ac4354831b0e3a32341ed8b688173582405c893f191902e6646804706fa1ac430c86b70c12070423c816b19ba331417192ed017209a41698cca8383323467783d7194a1ac430886090d5256ac0e086870e3a08d423c8c932792008423341c1991a141c38c847919ba0fcc2b985752b7207045c18e511bca011c01e8193273205647164cef808e0df46628cdd994a33ba5c1ccdd1706086c6f64cf984660b7266ecb831c192da648b8b68994b1454646c6b10d52410a5bec187031e00fc2a086e71aae36b40d08dd496af0cf41a48b28963b0c4c3ef49d9878e51ea4b1c7e113b216cc4ee43b18c2218241d88686900301d403995f48d7f1afc6e8814f1b111afe0a681591b25063e35f803f069e063c2b885732a7214fe29f853517010ec61d8868a8d7f00fc0c786090c220d5c343868b217e1afc0398b1d06aa0d342a186090c221a2c219896b030e545c98e88008d7f063c58e83550d7e182430883570d0e00fc34590bf12c60bbc913418f86b2063a593c9d327392c26a4892532925063e0c389f71612257497c8187007e063c1a786d31c112c360a781591e69063e01f8187031e2c32587ccb719b92c36373854096130d3401f4af789d612b24fbcdc9032a379a4f3cd8513ed234677b81b91d6d1c6e081905a8bbb17747bb464782f22c9a26ec8531c61090e97a824289b33fd42a58ff2895f2c2c57b8b0d2a462c2224cc1b319f1122e1a38341161d11c601481fa888b1e0c4bf42438dba44ec8bb4197810202149a0418b9c262c9a08ac101291500fe01f818706be0d5c66a803f06ae0d7c0c388cf25f600fc1af8187022a4be46f08e08822b00fc1ab835f04d649ec97d81870e7e382201fc03f022a0d8c0c54115807e0d74707807d830e233a01fc07d1c1e00fc08a8243032e0d64707811521d1065e0c383690206065c65b90491bdd065e0cb8b7d0c65045601f807f00fa11141a98135022a125401692fb0a8615046f98b570102083c236c6ff06051116121803f00fe04d408a807d1c1e0da408180f5088a150c2a0871b0e621cfc36e860909b21ee2222c10300fe02044a2902b25ea32dc1a18fd1030e3fe40218ff31ed619b4ab085ca848701f4701803f06d2040c346860d01ea020404185430a8211c4ac2863b11a100fe26e807d1c1e150c2a08243232a434c46495ff007e11142458359030e38142f5819715d62df4a8c44459c1e01f497a8444807f383c03e84dd0a86090caff84451192150401f842d09225102222c18706a637ba121c4dd1c1e43a20c5ce0f12b901f6707818b0e3611142a18e0f030e193403e808108da279ca8483591c0d062e1a8818b232a0da203ec4450a82383c0c389e72bfe0754038835913ce4654326827500fa09141218499095d11162a085431c1e061c222835928ed187e326846d29b11376707948b12b911161b48ca504de329c8ca816703aa43f409a80f5088a00b426e81ff191a191c30f8274875741ac1d54e1382f22d42708c0fb2a81383e70783591c1e35f40c38df69c1f383c70883531bc2061c4e44e0f830e272470883511c1d38460c38e112072378466a4e11830e3354707d27b25f6061c704cbe70b29381e1c6807c991b0454016936704de51fc16c8c8c9c0b12445abc3a713d916565ab85290a6a2d4a03bc18904ee16541e780768e171ba4958870a9c074af41a94e0184320c420c5d049031537f610e82251f7937e67c781ab1fbd06c66fc81b303623a026fbcdf7034206c47804df99d4e06bc78e4df79ed6066c78e4df58cc6516ca6294090d19070e0e18f6a9a3b34746bd8e9691af085c46b44af871a1b8425748d7829e235a6f9c731094a309464a4df19e3206947c4418f9b0637240c78de69bdf0d0c3194deb8c1e444a6f4c66512de1a2a6f0d2f51bb913a627485b909512d662d18b588af7087c2bd4c95899e32526efc6ab2325349697d818899931c149f944c9999256ca1d1c4c90746110a5bac413298a3574a6746ab8d4a1aac27349d781e22fea2ebc029209916464eb85a30b210d0e2eb834316e919a62cf866897f70f0c98346338c663daa03ec64d00f92efe8d182330c8a3492319c1991e3909660f3863304b1134e269958a908321049854b7586822dd239dc6dd0e752e4689f92d32289295e52b834706822efa2ebc3430bae2fea1a1c34306720d1c5c84c8999122e92403c627100d273624689cc9bbb0314ad080c69b7300a46dc4c89815e32226ecc0310759375e31b904e9ba711dc31f841698ff) (ReplayFast.packedGroup 6 0x1bc485c848d20a9148e32990c6885f148c36e87390c961cf419a92f522764af428a850309de0d3c52b8769085e30dc5ca8c81190a27a4600442f89de140c28a913b25ea1b7439e83350e72192c291834f257a295c0c38afb0ed22c14644842e960b13bc281851522764bd436e873d066a1ce43258523069e4af452b818715f61da458280af085f3a34a3b819b0ab610bc7404b059746573428e47698ed214b461d8c452b9a310257dd48518de377406391f7161d1da6296876929362cd4ae68b308ed31cb46048c7d195a327c154848d0dda1da252bca5715f614b461f4afb95f614b45994afba93614b46554a57989e320c5d08c1300323362291c5030a2a20e436e873d066a4af42918a5715d6287c3288a8322b62b1a52bc5230dba1cf419a913b257a13bc52b888f911e2b1252bd5cd14ab2b0450c949b14f9148e281851510721b7439e833525ea2bcc54d834f14e22a1c55e8acb091a0f842918d11150d223e5778a1d29362a0241cc45d157a1bb4579473382ce05846ef46a78d4e1ae425644af883a12bc399857525ea2f745858be917de05ec328955d226e456c41286ef17a515d61f485751ba51cce257846907d24bd45ee8b0b16e224f4810870d0176061c3e48bef29360cd452b8df70dca07b4251813118b115d61f4863f0cca25ec80a92d901fa50dc28b81d1107912be2ba914708d20fa425788390cca374c591927b06fa2decac2853b205e1ccc52a888f29360d04a538a2494ab0cfca4d888f8a5e2822399cbe50e662dcc19f95db176d1cce3328469294d12be2ba84af0a5e2962257c5750e6619444478249067e526c49d84ae911f15d44478a4f82f205ec504488fa28e570ca698883144a293c3ba893b20423c1452a483997d62c1c0bd94d314a515d65ef8b05228e2f64366862f10722f6c33283e91ba649eca67853b17aa1bc4591837d0e8e220c43f8775204a1d642c1832b03ca15d45b748398ca245ec52545758aea2f7c58295f9149515d62978a59141229240bd888f055222ec520450f848a20e2205c57519ad101e20584070c45142e285850f122d2b960c38f7908833444543844118a9280e9f28ff093bb27746a649f5844e0c0a436cb3b168221b45a6456f8ade1d424f1c62b0c7228e2229c17708a5191e0bb864693bb45a43d249b9853a30b24dac6d31ab501de13b8725047201da33ec17702f22ca2023c0470cf926c60238b7c9323011c5df498b808e32524c3c04722a51fde02387f692c7011c6a840c3808e030a4afc0471965106e023841a927f011c5e64925808e33ea488c04727d9242602394c891df011c65848cd808e27d21b9c04706e51b4e02386d285d3011c17446e7808e1b9a21cc047087121f6023955a8413011c104487b808e344a401c0471211200602394d6814f011c05347fb808e51323e1c04728fd0276023809c8857011c215411f808e047a173c04705cd1dde02392e48e27011c8eb4711808e49f2361c04720e11afe02387108d7b011c83242d9808e0b62052c04701491ade023887c8d63011c83d46a9808e54ca311c0470c451a1e02386c28d0b18a4ac0431f863a0c7c495446d855e11b230fc6e503e21fea30cc6290c6a2a52308c34106922e3a304d5c5223518060bb94dd18a515c61a485708bcb090411e8afa8aef18dc31a8a2a8aeb2eb4514833b144d15ce53b833b14c115c61a08afa8a7f31a419e8bb889bb0abc18144d396420d049ec4479822647b2220c1770881119e023816922ea1c4a22ec6e92b8d112637486f116890ec602393e68757194432e8aa686cb1ab4300407780ee1c92186c46916e90b8e32f84d285bf33c422142d38bca372a162c0bd0c3d02b60568d7a8527037c3bb4269829e0c320f6c34d03d9000e1de8002846b0d9450140cf81c2033a0eec0e511dd071e1dc89108327354c66a40b98c6e21ea02cc21d12bd011e16f80b900b205bc02390fc817302e40c98cba817330940c98047017215c42b98e730a7e4ca20c9c04705be016414995fe808f064c02c804706fa33142ad82de8327016402386110c120b7c2ad81930d0a08d43434193817215cc2b885e300b2156c1ed82c480b302e4023837d0ae215cc2bb8269032601cc02a80571002016462d8de313ba278c22e81fd23a61f0c4f94059832602e42b8857305a6016446388d90b66233202cc19300aa02e4400804706fa09a416985730ae2258c1d582e303ba0fcc029805908ce015c0d581c7031e13721d5c06f00ae015400f80470ae61aa406085330806349c697859911990b4e0c9805300b202e4400805700aa011c1be8da11c9e053416983f305c6077442942d3832602e4134880100de007c02380c11a6e1af420188ae83273794023837d0d6e331417180ff05be0f5c1f982690172186430485730aea200c23c816b27624c4404582110d624ca459183ab0326134497d831d0891064e2b986b70c1218642ba804706fa02e4401826905c611e498882df198a0f5c0b580ff01160844358932916460eac1e0819307e600f416986bf10a6365c9e68dba85a702e499482d307611ac635893389007064c023837d0d6e331417180ff05be0f5c1f98269017211e40b593b1011608444018e69266213447278bed1b41200e0c9804706fa1adc66283f305be02e430c85710c1215cc2ba85e321da2c8c71683ab02b2)) (q (ReplayFast.packedGroup 6 0xe6e25d8fd5097a12d41e1815102ce012c6db841d22fa3f4c04489151fba15ec7d6839b044a08647e78fbf05cb0b54172439b809605442bd803d078651ec03590ff100a1f94382846510c20e12196c02b06ee32ba044c08904220ea41b58a8e8647061c7b2819b029604342c88fd70a9204a43c0878722061dc41008fd90aba0f0c9ca84b509763f541748fd307f6255475080fb283a34e423887ec85d34e048be8edf1a720b9e20e93ba8403155c7ed41f5879235840fa4171835e48dca154043906e3a82007c1711f1202542a480431dbe038400793971ec9010e10085551fb23e248a184331eca010c9148ea0840315840d4856282e33e2405b8f89012a3f5c0778549272d02de0078f648087056c049854d012a039c0e5879f00863f4c3c1879d0f1a51cc78c80b71e7a043488f93a9096a3f5406bc42d22f902de049811d05de12d42d440a18a9a02540498a1680870efc9de400f80863f6c9e28f3d01ae010c0078fdb278a3cf40a68bc322863b7c1eb80a102e20254049889701c22f0c18e86df0392022c510879f01fe14c467694291d41003e0508043016e02540498e1f14161b940078f19093a0b9a007c0a1012a02dc02182ed1e7a024c50b8a8b001e1e0c3cf8d6f1fae06a62aa8fda808706a479e8fd90a9a056c05b80a1012a024c0df8897142e15842b391431dbe03840e5879f0f4633b43c1800f1e3205a49e3884d1f5a479c7ee872101fe3a84021910683533f642a680b70142025404981bf1c3e282c3728a1705d215820b9c0e701c226fc75040b781420bb479e80a1057202da06bc0a1016f417478c809320963c6404a8ad2814306fc04a809301420da419a8173141a525c154832d163221e444380b7144244bc63b8a19143a54ac50d90cf144502de15c913b2072080450c8ed7140d028604a8093037e0da45058a0d1412288c1a6834f0cbe281c05c8a20812b06fc6f8819503523d944c78ea0812706fc06b8c0d181e024c93d84790645024e0df80d7181a303c5838f3d1fb6450c7eb8b0501422a940258a8b1c3a38641cd8bc30efa25fc0e78b0f1d421e7c3d1840119da1fe405b80b308be11943168095012646c432994a8961f08641758fbe8737035c0df8c0f160e0e6c0df80d7181a303c7ed914317852c1e01b89f1a4f63a821cdc0d71e7a3f6c0df8c0f181a02845528a8b039e1e743f98fcf22863f5c582804b13e23eb43d080511c3e1df44f7821113ce3f740ef91550b12083c5ac841d05fe165c7ea811f07360dac0194b0587860edc1de8fd91faa3f4c57dc43d01b713348be40d79fb606fc70f80db01ae1b4c77d882f0645035e06b8144838b03bc07380e11fae3a849998ede8223387c36940d781ae3f6408884df1faa0ee402784db096a2a2c70f81b71dbe0bb40b181c51e320ec42538fd30a9a00f498380e7154a026475041c59fb20ee40278afb038a021a57dcfd90772042c9ca416385fa279a088c1111fae523c76f81b7028b061c7b2411d877e0ee47e98fd506e248ca088c0d71fb20f0c2a880db028e058c1778a8b05fa3efc4f3804d12fe03bc78c803906461df206dc0d71fb22a2c0df80270222046477d8f65036e3b7c55280db086610f47eb8fd50786013c17683011f9e044478c811d020e00b470f8711127e1b849ba821103fe274a06dc1191eca06dc76f802701b5035e54581bf05da3f6c7e793c5274213447b2802f004e041c08882fd036e3c6477d8fbf13ce3b7c0268aa515f648a406b93e51d4203e47ea8fd7076e10040a24afb886610f47eb8fd5076e321a552c0dd01de035c2198fd69517387c0ad8159029a054c7ec8fcf1e7a200c78c497f92fe26fe93d8ede92ff06fc06481b7181e36347b2447188e23f5c2c8c5591fb511c6042854902c23cf40b78fd902ce3c640b6814901f63b7c69c83c308e23f544ed84bb04c230a441b83f303b911c67ec8f19078634e401c8fcf1e7a462c4be8fad08e21e042c8878d07e648c4614904a88e335fc4bf82b91fa2414c13684708b230f0c7e787870f161fe4870881d08ca279c11289bf0cd63f74380859092fb042492482bf28bd1fb60a5810912fa04a410887870f1624541e487ed103a3f747e983850b82445a52cc2391229295e7738eed11d70ef447549bb93763c92529c21704323fb2528c8831102210c41a866f2ba61c1a4afc1d303a2022a04ec63f07d219944b5809d12be4bca00bc0170a2a0c6c02980551a41293e200934a88171d2cadf43438686102a526c5170a26245a3cdc17b07c61e6a525c42d288d29265fa9167122d291e5c58910948b1ca46eb42558c6e1cdca3e82549487014c7c046f3866e18822f8c6f30be1290631594e8944b038407784248c9f193c6d8494b979e28945ff894b18f603cc63c8c3518fa1ba43478a8a944b252c36f8c7a92972a94545492b8dd234f49854859855208fcaf1484586762944425886f10fe4072351c92b129517c62b5872f091a0f8c2f886a2904b15a42dd8844895f12bc96b47c9949612bc5268525148a4bd496a44af949612bc5298a59030e29045248a43149e1f244128859144a0a7432090150a8e3de2257ca59148629043e48a49149e14ac4e68a45095e0f8c5234a4194b2290c5258a092936290c5258a4f030e1f2419d8a410c233724373453f8c2214fa3b4c32113711cde31b87368e7b) (q (ReplayFast.packedGroup 6 0x15c774836d007a0edc36086ad00aa3b7410b80531d7a053c0398d6523163b9404f8edb03c631cc16585791a7239e43af83fd0701027e03880212605011e0298ebd00ae3ba425d8ef1060a015437c83030b561ab438e82af054e3bcc25f84c1029e3b74037801f004635946af8d630aaa027c4278ceb0e2e011c33b85d90476267476d81d9048e092468082c105761f6a04fc0571dd2014c75e84bb1de201c425a8ef30aaa4c8c38080551dba0fcc04f8ee1029e085c06d8ee7076a0db41bf87ef0fa60c3a06dc07126461c0402a8edd00a63af420684a3071a39e475b81af247e1e243e9826905720afc4ce8eda813f12d425d8ef10e324c8a049c3c302ba1d8200dd3250cca4c6a002cd650da63af40b380fb03aa152400d93fd003e009c04f81350572036c77680931de200140a883c3093e0e244988211063a3b8440d87051dea260c11b82331dba000c69c88911db5024e0b380fb01260752002c0fb03aa10443728ebd0a923bc42ae917902a2151c00287b88037059c07d81d500363bb406dc5591de5006e0b380fb03aa006c77880938aae3bca00dc16701f60754226801b298a319c05d8d6b25ea13bc2ae809322f2151a049c35f02ce1b9409a86a5089a03eca5383590006359477285f3199e0b64671401b82ce03ec0ea8d650da63af42a484a3094e3bc40a883c3012604d400d81070143478c27d4093931e0d3477281310572128c77883c3070e193405d918b1d9606841af80031a72461c1ae80331dc222241034005a28a0fcc20e8ef11dda0f0c07d918b1dce247c6b595d1007a08d40148d39297a084400281fd1db5006e6b286d31d7a03ec0b386b7026a1acc0178021004e4ff40608ef307e619342a484b501f635948c585570ab23bc42548eed02a212ec1c483c31dd2022c48c83a90d86084469c841d04be52f401d8eda800b084410f89151de9000e00d80931f12001479e80030142061c6148f6506ba3f3c0a78fdb01ea012c1ac948b2bfe49eca478fd11e323f647508fd71a1e0af44ad8039170a02441e187871fba361c3b889d326d64fec1248fd3016f47144cb401b81263e2400280a1030e30a407a8003291649ec00d40a181263e240028f3d016e3f640a8804b0006028478c81671afa522c87e8ea101ba03d47eb80371dbe0f0c06d8fd106c63f3c09d95a7026a3d9401781070f32242c664841d13b61e4c7ee947913ce0bc209dc2b905ae2c9a06dc00301263e240508f191afa3a8406d819d0289036e00180931f12028478c80b71fb2059c87e8fd70a96285a050c0931f12000c05b8fd9000a3cf40508fd101b63a840d68a1702760af41ae8fce8277049450587a9178a13cc50f40db81423f440498f890006001479e8e111f9e042448584450f1d02de0498f8902de000c0508fd121fa07547eb80f501f63b7c7508fdb036610049178a0f083a276c06d84128143024c1ac8f888127024c05b409585f20822049c1730126000c04a8a17000602842a08fda81433f6c0508fd90352128c7e98095038a3b7c04b8a8b012612d426884cd1e7a3f54086813b03020db41da878f0a4a453a0e2c1a9038a3f5c0508fd91516024c04a8bc3149e3a8425192291fa610741de83fb08fd0716a478fda83533c640498c8a8143000c05041638b3e10ec92a41538a9a13ea09bca35175504b6987830a823b05349084111879e2d642d18dd8800b0d640c38f6502223c640df8fd110663f3c3b287890fa6055418282bd02c60c2a001c0031e7a001408e8fd902ba0bb47e7411d800a08047c481591f9e000c79e81531e32387c4014005823a3e2405b80051fb206a408e8f89012600147ec80031e7a15247eb8563149e1344750812d083a05940a39229005e4f944ed412d823a3e2404a80931fae35bc3ce91030a92293c75080ef241e26fa08ec00504023f62002c0031e7a00140888f1880870f644c1400580063cf417680031e7a04dca398f65000a583c7ed85590a76010c7eb943d1a71010e0018f3d2c1e12d40b081190a92156415b853b1fae50f44ed829507e610040214005826e3f3c092803909de000c79e85491f1215842b38df1012632440e2811d025a0014191941903d71e841838816826f049427785490f061e7c09b8f890ac237c40e28322826f3f3c09b8ea10a921e2c40e946b1fba1e1c3d580031e7a058407d82e907360f644948983042208cc7df8fad009a0afc0f5937f23fa15e47e98249081a52221cdc2e900063cf47e781371d421e1c01c8fd7078649ec8c5816321c10ba67e781371d4216447eb927b1a7104de2a4878b103a51ac3c1879f0f121f4c09b82e901ce16447c442e99fba06bc0018f3d0a920c8c1748f888647024c0e542e987b224a4119911b1f5904de3c5881d0f0e1dc427780031e7a15247eb8567078610040b084fb12aa12d460f400f844a0c42001c003001d023651a81ca800716447eb80031a72343c4f840038a9216440c382011fb215741918f1900063f5c1e181511eca043409b8d9f1852023420089f0811b0f0c27d881519da0a5420e92292a363a8404681f5833e02ca001cfd7078605447b284b509763f540fa8ea11a1e067c048840101661dac3b9910310160ba422f84651fa61074433800306d652647ee41f589763f5425a81671eca04dc07d941d1dbe34e4614839b07e60fec06381f51fa5) (ReplayFast.packedGroup 6 0x14402b87b917f2093400282b500e201bc039807504ae272c4ea89d10a6e54ec4c08883253e451c4c2877506fa270c4e386cd2519095e020855900a2015c3dc8bf90aae0ad4002807300ea14b429789f9132a281494f9147130a0df42f389eb15261d8c344424d856a26a429789bc8083007c01082c0800b0d4c49d8257056a09341af805506ba279c001805100ae0d4c19185590c1a56142ab8549008214bc4998051000a038c02b805500a603342d6827b111a3f1c0e38fca8647095c1af83530646156c34685af09de015c02890d90082406c4d289a1125a1ba442391ff1b9d0c8e12b806f056a0d641a9804100ae007c02984e5064611dc0608ff70682258415a805700a60e060d989428647015c1a9805121b2015c02984e500a2406c191899886a7095c161c07100de0752136c20920e5095e4c4805100a62f9c126c04103070ad429788f880830104079893d00ae24e44f9865b140a1bbc4828a0512ee0ad416189570672456c4e84041856a0154010801f00a201cc03a92bd12ee27fc49e804112420a740c1890502ea09b44f9824d12ae4b1c4f585e90b66353c7b1424d93fe2814374868f0569010695e893d06a60ad4037801f049241344bb833d048200840288053030624140ba88190fba1ef484b8257132a25ec4d180cd233a3b1473b824d06b23b0475f82d700823ad212bc2b500de007c124904d00aa014405782571cee09ec7434353856a01bc00f8249209a25dc19e8071004204d41a981830c650d5632886728647015c029831da016405c801431192ce4c2a174c6e925710b8603780750896192424242cf8c5e45c2165c4bb1ddd0b0e02a80530df20c5c26e42b5856a2384038806f00e601d407988e911b21ba4161834f06a24cbc44d88ab25522c64443874685870ad495188e0856b225c010801f056a0b060c1805100a600147a781bb1ef10ad61608021003e060c44b805100a62f9c47482b511a61944455874910fe212c4518021003e060c44b805100a615642ab835f06ba340c001866d058622e437888e9056a234c32880b911361d2443f884b11460d34314805500a6348415792c711b2227446342c380aa014c23642c1917e149c45e42bf803e060a15ac8bd056a22cc4bd852b115d0ad60288897000a03342574295931201440298be684db015c02a82698cc6482a131c637048f29a4257423b8ca6560a11ac6e925964c2a100d5bd16cd07f65a78b510b762d2a0fdc2410be1078e84e8c2f14da2fe20e2c7dd1106484a0e0c4e50d561244ab29178812b0c0404a41ad82b203b44b841a78442089433841a38dba44c40d386dd085e30c4398913b0da61bfc0d141a9958a149454a41a78dba18f424886dd0e6206a48bc919317f2192432181a68147028c21c41a9a546141c0a0818f15d640e44a88aef0c2a28e20d3c5b90da651020d2c0f52915068e24884e882e705cc6b94181830e26ca0b9c73101e62b5c3738a650dba47545198a7b0fc24cac31e8ad0828b1b6417091a508c6249209dca170b2a4bd45978a170a5a2d2206dc3e1139902b616787c2813f065488f40478d4a33a2012c3830251001602380051dca00940d58ed4808f011c0028ee4808f01c403a807300de02b45f1801f018219340108023066a011c09a88a31d6e0b0c76d81a7013d02b60128ed51cf201c40108047026a3adc0d188a3000a3b941618edb133a412404fc8e1067622aa002c00506aa3b82023c00506263b82012c00506ba3b82002c0551dba014c75e814f042e009402380051d6e57645cf4005815a009402a80531dba085c75e814f00ae3ba4037801f2316030404f83f301b61e543f7813d0002004c3b0837f000a3b9c76a941b1795036e023805500a63b7410b8ebd029e4e6a056c04700aa014c76e82171d7a015c774918b1cf200dc04f80ad01b603a41af800281b7053c9ce40ad806e011c02a80531dba085c75e814f231602b49ce409f876a0ee477384a31de1011e0388021004601cc15c809f1db607ec023826d1dca0af4980404780e60ae4011809f1db607ec012805500a63b7410b8ebd029e015c774918b1cf200dc0238eb7173e0af43c98ee504c6000c074895906220ed477a94751dcd027e15c809e808f0ae40e0402580a63af402b8ee91de612ec77880551dba085c0a7918b008e3bb41db80250aae3b545e580db1d6e128c3878ee681b704240d28826804b011c06d82b900a63af402b8ee909763bc425a8305004633dc38086f91ae2009477384a328ea25d2023c0531d7a015c7748ef309763bc425a8071008d036e0298ebd00ae3ba477984bb1de212d4038804702763b9c0298ebd00ae3ba477984bb1de212d402a8edd042e01c403a918b1dda036c290855714ae3b543f486748277014c75e80571dd23bcc25d8ef1096a01c409d80478aaa4c8c38080468277014c75e80571dd23bcc25d8ef1096a015476e821700e201d48c58eed076e036c29084a30aae3adc76a8109034a2f2c41340db80ae3ba41db805300aa0c1475e8edd042e053c8c587010df209a418187d1055e222c06d90e0804b3bb402980551d7a015c7748edd042e053c8c5803d004a09a43e8942701b7138c69c835f1da9009601e80571dd23bb41db80531d7a0c1402a8303055e3b7410b814f003e00948c580db05763b6c84682b5181634e41328e7881b7)))) (q (q (ReplayFast.packedGroup 6 0x124409882c5006610540c2432b94f6121415a8ad10c5205cc65e87c914d22b5a15acad714f6127c3f091e1093e12143f086c70dd212c41578173110621fc3ba90250eb20cac519829d069a22ec9638315238e0794566813329421bac2d78acf0cc6324c15a946c896305cc2428a65197a527224fc4630e02121424f8ab10de21d1c43f90250eb2212c1958a6514660d348d7851b0fed127e8d987e088a320d43f886e52ada1b044b643118a562b2a0e2d2a3066a03cc18883df0ca611441a8834f227600740e28a2914b6127c53e41c587be194c31584b10ca64a942fc8da5038912c63978a3f14e22b8411f85690ece36d200eca831476078c56e872f047e007414587c88623330c55584bd19862aac2288aad062228b495290a515450c4655684b108a218ac3e4828b062112c63288aac88a312c42288cc2897b03cc55444b188a22aac54f84b114be12f453a9039145a0cdc25fd49b00ed12f62288aac8963114436f8aaa8953215c3e4448582e62b5223cc4d70df24c8a22ece851cf206e474b43f78e3a1c7c119851f06f601c41b44035957a007e00f8ab7257a00d449d8484806b0fdc00f8ab7006a2aec53b8ab908ba1f246e7888110fe212c53092c7069a0abc559862f0dd625b455a85af2baa11e21fbca2f14ee2aec131c33f04c500d655d894b0f9218d400f8ab714ee26ac01a8a2f14c20fdc55c8769002e14c455843f78c6a29dc01a8a61135628bc2548ab30d9a373c45d888303ca1dd431883f70b0512be32f87c8895318d400f8ab714ee1f244d58035145e565c53044a7867e4f6200fc01f14c229dc3e484a71576166c31080f308b9129e00f87c914ee18a42b98a68803f1f2453b86df003e334455d449f8d9616ec0f3880688f3121423c92f5129512165578ab10a4e2aea23ccaaf0a4a2ac211dc3e302f6424c34e86930d2e1a7ca71401f84762ae441c834d055e4b1c559862708f216ec00f423b847624ec55844798dbe2aec31482b90ca222d445b8ab9107216ec45d86850ce20794078886510c20f0c103423b8f9211e4ae188831086425c0798ab9090a28bc316828b10ae251c11d94d1040a16bc54e924115691216631894b0a4a2aba23ccabb0a4e2aba23ac72d07c6148a239c5bb178111c602383028047008c775854f1da1115e22b86ef24fd11b61be876288bf0ce48ac444b85524c8203ac0bb00e911166cd91c088730bac3ef43238bbe35e218ac31503e61f7a040c6ff127d01b6036866305820204191406d8cc611f40364255867e08fc12a44338b761ba4157889d26150fae964908e87932a6c5398a2b13562a621d1c4df0a8903e630b860f01f202921c3c165049901de1c38a2100ee21bc8098a2323821f221c3c0f3070e4af450e4387943e0e1c89d8a18870f288c36f8a0b20722104503407789620e1c5118077143a28542958a0f127611dc50f87c90dd215d450883e32a4239ac4418a452aa2157450391f30a06529c80d917d298901de1c383c9143244bc19a8a23142a14ac5078433143616c41d18a1f0a2a15842ae81d308d201dc1f54433942a14ac50782570746287a12bc5150dea1eec12b882a879324ec5118a1f0792286c2db8a150a56283c8a4914707d7284c4a08a108793287c1c38a15079214ac5089147141d0f2650a8a230dd21b1c32886290a5654845078883110244fc42188350b5e17342e7837b0abd0e1e1c383c909620fac8a3854687d728542959149141d0f261e484b087130e2413b43c9927628641e48a1d225e0fac1c3c387141d0fae19a847707d6281c14e8df5294d0fae19f8a0c879344bc1e48a0b067628321e4ca230ca243cc366912f066a0e8c50f83210dae1dd425889cf0a2a512c50d8c7f09510e8e511862f0dd2505c9858a0b07371b946ac438989221b5c39284670f810e1e2958a14800b00145244383800a29320f7c00503dd0dee002895e86a70014287431f800a0c7a192c0050a150c8e00286a285c300144e242c3800a2bda160c0051b990afe00285da856b001423a4295800a52ca13dc005124d01ee002807a84f300141bd4257800a0c92126c0051219068e002940a824f0014093418f800a1c820c2c0051261060e0028472828300149d640bf800a09e2045c005124501d6002891c80e700148724071800a2462037c00510b5015e002891680ab00141f54053800a13aa019c00500650146002808a8083001448940238a9a152c76740219e9a3cd42a88f4a803f25b442a400580a2015c02a800508860104479800500aa015c028901a800b001400f8540800b0104038806f00e601d4483801f00aa010400282b500ae014447f88f50ca21bc401088f311f21d0c296888311e21dd45d994c5130a451c1be88fd11f64a3436686d1120a1b7c47640219012007e02b8053003e13940d180be803f140c3d98055000a0ad402b8021003e008c0288183031e0e8c52181412036267a0c1d2a300820ad409d85351209015601082bf000a015405f81830ab20b841ac873e83070b0c02ac055207202fe02081831209015615a806f003e4134a3b404180e201bc02081d50529010614a8257049a0ad402085590aae001402b80550042007c029807300ea06142a384910f66068c4f685eb17fa0d741af83590d12279ca8c81a11ef63ddc05f8f6684af093402084b50a8d0936020853b0ab2) (ReplayFast.packedGroup 6 0xc42778d188217026c02c927b1a5103b62778f931fee12c404d80591e8605341be83bf01da3f4407e811702163f7c0b4811b14b2063c7f8901109760db46ff90811ed60fcc918411b9ff2087c10c8fb105ca3f0a085c09b01fa38f4112821d042e3fe47d88fc304ca077c2d088cd20e903b67c980ed022e08840858fde822f026c0188ff71f26153402c8f43007a071c09d8ff1283a34a2085c223043608547d88fc305aa045c8ae409f844608547fc85a31f85026e7c9803100fa042c0188ff71f2601642518fef0136153c7f9809f291e34a204fcf930a9e3fcc753840300fa027c7b5812f0ede1faca128ff1085a254a04fcf9301ce01647a1814d22863b947269428813701f40b980319fee01647a18f93029a152404380311d4e01f404d84a30aaa3fbc7f983bd277a4f8a04dcf93010e152402c8f43029a3fd42b3844d0136450c7b581b5013e4d2c25a84bb08063fc406bc0d71fdd026e02c8f431f26053471d8e371dca34a436a808f03961e743cf910319da0344a1480b107be1984202823d0c0a2dfc21183b9097616a2018cf93010e152402c8f43029a00c47f985670946140c7f783bd07f6263c7b58d99036a11fc042841d06d60db45014085877a0dfc3f4879f039900c67c980870a923fdc02c8f43029a15547fa8031013e3dac93d809b197234a4a0d83f31fde42041df80131b3d00c67fb85551fea3e4c04380591e86053402584b509763fc406b842d07963fbc1d483bf00620dac60a86e50dae1b8408d8f6b1972417483083f308ee3f7c0428a8f0bda07fc6fe411b9f26021c2a480591e8606549cb410b9fea15340b9408781de021c7f940b581ce0e14753408781da039c07080871fa23a9c772846904d5021e07380e11d4e48a4772405980b23fda02dc1991ed5016671e805902c24e4c1768fdf030e021c02d8557262e4e8478e802f020e046c0aa911d1fe2013c0858ff3076e02d40d68ea701f6232205acfdf042e0884112821d024e3f0c7e88ff91f6202d47f741ad81d64dd2085c4d1264611e435f8d7080b7016402d810b1d4e03a41af8fd08217016c0c3808700b205840d6927b0ab23b940728ff280b73fd471e805b1d4e1b4c0c38f6b1e3a042c1768fdf02ba021c0ed8ff1009e0ee49ba8221043a049c7e88fb11fde352c2bc802483b7061c7b5810b00b203ec1768fdf02ba021c0b0941d06e6462c9ba8211044a24547fc405b85da3f7c7fa815d030e021c7b5805902c2016c7f884df06e60adc177802f020e3c749198ff308320ff47f782d9024e4dd202dc2ed1fbe3fd40ae83b9006e013c02d90e10f0e061c7b58e3d246a1b4c78e405b830e3dac048808705da3f7c02c8161044208940938fd11ff2016c0458ff2835b05cc0a3d0fd09b1021e71e86d31bed016e4fe8fee80b33e4c02d80590a9a3fd202cc4bd1f2612c424f8e3d02ca4f147b58147262e09b478e93a127263fc40168027009e0bb47ef80591f620bf41d8848f1142279c7fc83bb010d051e7c993c51ed63b940db849f00ed016e17681ad1fe212f47c984b1093e3f7c0ac81471fea0dcc0ed843d2702094491482ef1fde3fcc75381eb00b61d020edc1ad1fe2051c7fa83731f2612f4258849f23160bbc0f541479f263f7c0ac81ad1fe212f4258849f02ca4f147b581db03961e74881826d1dca483c20e93e5005e051a136c3cd271e00bc9d041dba78a3dac1e684bd1f2606dc9d0826d1dc906b624f8f931c7a013c1688165278a3dac2608f1d00720bb47ef84d7036e4e849c98ee5005a009c08d83010d0e123c00181ad03b60eec89588a11ff1135e16893c51ed6130478e810b1f2612c424f9382898312f417742d1897a0bbc7fa83b91f26013c258849f05da07ae78e81eb1fe9049e7ef821d024d07ae7c9803902b61df47ef8f9302b6073c0f582d0824f049c7d844bd893e3e4c25884b509a2137c7f8804f1fea0ee425e8f1d00723e4c7fa815b0a9a421c98344bd9c7a1b4a258c0ef01ce03847f98ea726663b9224fce3d0da633546c68c96890b1c0415c803e86e70f0c08f92331fe50c660a4814f00a20c647ef426ba3d638f412ec25d04d60dca1c2ce3d01de03b40708ff31fa23b949ef92f90c9a09741b9c42b24510bce02a94fe824f3f7c71e8217044208947e18fd1024e3fe216cc04f23164e047f8427ba91e3b92093d57906e60acc09890728243099c2c395f0823f0ee41df8ff106e23fba08bcff905e6162471e811f05b21c4424a8120816b045c05a83671fbd045e2c4822f1c7a045c95340b5824e3fd40ae8305077e009c01781df0b4208bc71e827b25ee07fc124826510fa15e475384851fe6100c1c287eb0ede02d48928ee4890b3a9c78e83fd0832061c7b54419980648d203fc07f026636e482643d58c8a1b841c692f1227e0fa420c90e7164603fc82683d917c600a42f5851b29fa04cc255433387e620fa00dc0ff07a2103400d93250d4e21ea195d3a90f2e12ec19942b58132123a056c3d50fbe02b4119858b0df2503a136c02f271d05ce3e4813b135e2b5c15a8ad10ca229ec24f8ab12172220c3ba86f1090a18a40b98a6917520cd41958445054e2c74963831303ca2b3469e94a10fc216bc37c929904da061c2a08dc2893f04ec53d8485056a2b443148ad702e629a45d483350656471c0f68315157e08ec5508c93092e)) (q (ReplayFast.packedGroup 6 0x3c740a580310a92010c7c98087008a0234021809b8012347a022c03100863e4c043854900b23d0c0048f1d029600e40258d29036a034c7b59465000603b43be80431f2601647a181b51ed601147f98ff71a520edc1de8ff115f63fba021c0310aae3fda018cff700863fcc02c8f4300123c74084814b013600c40b792e72b22042e77281711d4d00c604d80431fe601647a180091e3a04240a580391f2600c4694946522aa034c001843d02523fc43c384e301db08541108fc305d63f7a018c0091a3e00c204dc0591e86002478e8f6b01da026c7c940ed9ed6010c7f980091e3a05bc07680312b220662076c0591e86002478e81090296012c0dd8ee524f647cc1af835d1d4e066421e80031fbe03ac7f88221053d034e004809fa4f6094a04dccd5162d021601c937521c200fc3c3940c8087010cb018f928087010c7b5808500b23d0c05a8272810b00246fb406f80b23d0c0048b631e39011602c8d2922863fda021c0090086580c68f40439fee450c02c960b1a5200c60048f1d00b239047a14009806200247f985b51fed01060048ff300b23d0c02081bb04f63fda020c0591e86043401880091fe6040c020804307ae0c6409c4043806200247f98103008a059c02c8f431fea4ea47fb8ff10ab20f2ca40842d0e36120c31f82c080831e543e980431fea00c40048ff30206059c1eb8051042201647a18319008a4f6c3808041061e3f7a021c0431dca002402ecff3291e3fda021c0591e86043401880091fe6040c0b380970086017406f80e31d4e3f44045806f1fde0f44206941b00a247dc0cb802b23420e3a037c0091fe600c40b3808b1ff21e543e9878f00b23d0c0428fc301363fc41e5806f28e23f7a04dc5990655021601880091fe6040c0b380591e86012c619822907963fc41b6832b0e9e165c0424043812e01647a181510f261e3c086803100123fcc08181670096010c7e8808b1ff2479c7d8822f00a20f441e58fef1fe200f41b6832b1c021d3c2cb8fc3010b075c107404380b23d0c0a8877b006200247f9810302ce012c93c8fc300863fe41e3822323ce4dfc1788fb11fde17847534009808a00c402c8f4300123dac04280dd020203d407d80031dca3a9c0dd809f1fea05441e180d3083a10847f8917d1fde026c3c7879319da1dec17893b305124dc204dc0091ed6021401880f51dca027c7fa80591e86054404d40d380b227947a1409f80123dac018808501ea03ec6ba8ea71dca113402280591e86128c7f789e123de067c20e842110ce3fc41b593e4810b021401881671fee155c0ea409b821a06ec09c40859fea0f0c02c8f4302a200247b5844d0062059c02584d9010a3a9c01b819f080203ac9fc876f0ee6443c27f880b0422119402884fb0a0212ec2e28ff1079e3fe2042c045006235f400492a3089a13647fa83c31ed601647a1927b1dca06ec03b8cc7089a15741f988091b6d0026004898f1d4d0026004811300623fdcad391ed1dca0394a4585571fea0f0c02c8f4302a2152437282b9008a059c0258037080207747f88c15010a0f3c7fc8b8523e9021602883a904221074a5e400980623fdcad386e50572011402c8f430106037408080f501f6000c7728ea7006e100404284a30aae3fbc37183bd0e020c847ef814f04420022042c44d00b23d0c0258ff509b205441e181dd1fe230541d683a9083a027ca5e404580620214022809b2b4e1b948bc409b9fee3dac0428fef008a3fd41df80591e86054425a803101da152427d809b102a3a9c67680d281db3dac02c8f43021a02147f780451fea0efc25a803102ce042c0a38d9e808b02147f78ff7099a3fc41b684a51c7a1ac4267850300b23d0c4c588ef05923ec47ef814f043a00c402c8f43009616d46be8ff3008a3a9a042c4a31fee01647a18ff502a212d4018804b010a3a9c01b80ed0a9215647f983c301d62fec27d8127102a0d9c676800301a6086c7b5884d1f6103b60428ea7096a00c40768117027503b67fa80591e86046c08a8f6b037603b47724115806e01647a181510062012cad385b51fe604540758bfb0006049c10d82d51f61046e01881178b6a1362085c03100b23d0c0dd948b01ea3b92076c03101da00dc02c8f4302a2012c27d835f06ba2074a478d0f024e01aa076c3c3291e3fca069c0910ab23fcc20080eb03e902167fa808501da026e04d84b500b23d0c0698d9f1ed6041c41740ed8062059c2a48146813701647a1927b1dca263c6824085806203ec0b383b307860f1c1dc811f00a23fcc7fc8ff1149615642ea9324806300c4085809b010a3fbc25190110275021604d8ff3022e042c7c98ff7096201647a1814d01da3fd42668ff10a9e0fec1b680848137045c25a8f931fee12c404d80591e86053402580ff025e3fbc01e80ed02363fd40b584cd0a0a01447f8821110a61d5c1f9878d1972070a097c10b00623e4c2518ff50a9a04ea08dc3bf076a3fd42668ff0822f026c7fb8f93022e3fd40b584a31fde046c2a78ff301fe04bc1e083b51ff21c547f8412f822e3fd40b5809b1f26046c2a78ff301fe0f5c028821109463fbc01e8ff7096201647a1814d009613fc03587790fca04bc1f9942506fe3fc41b593d0825f045c7fa8f930236153c7f983d71fee12c404d803100b23d0c9ef8cb926363b941738f6a8237042c018813a822f) (q (ReplayFast.packedGroup 6 0x298ca4d930b066a220c44090b70eea20d453783430d8e40840f7837d2526299a093c173024e29bc08e8a6b0c56298c1f08a710ca21cac07990392276078c5138a67047e253c4128a61089a559a093c52b14c5047e2938172823b046c0b992bd14de298c295857514b9046e53181170a4e29ba08bd2f51129035e0e881d306be0afc34640af8c8240542a34019a0720fcc36f8019037e02bc00c81bf12b900be36e86df0e62261c01783d1008d02bea558de11391006636f913b0a5a03cc95e92a3066a006457f8b1316422d2c0fe80af047e4734893825880334a8c00c852d0dbe44ec5d283351832337c0578c55018b08fc06b875d04b1006695e80f307e61b7c89d8187003252140638de1018a03ecad28ce1010632dc015905707f60e3c0228f56803300649518335257a03cc29686df2276045c57f8b13169607f405781e71d66468c74d41178dd214b408b8ba1170e2ddc328844a822f14b408b8cd918224cac6254117815e061c08a80451d1904563748651118642b200cc0f30a5a1b7c89d81e318a22e8c00c8cda805f1b7c09a802f092a090a012c0d90cca029200bc01706b2044418d86f908c6061c36b91af236620ac28d8987148e15046ad8d4d00ed005e08891af063600141b48017232a434c079816f2bfe068c87e80dd1bd631841a1802482231b9449791a70ba20c8437284630df20abc0888a4713e9044637c81448217042449b40f98d5a3642056c0ad238903b60328bf681d710fc3fd408d8dc2023206fc6c912e5035e19b885881a705bc39940b5836a047204fc6f50991026e28c851b00a1001618d86f9000902361c582bf206d0226ac68af2810f06847bc40858d5a1ec2037c18b0c8e05d4628406996ae2c02033c51d067a0d2462e406580ca0d0419e8bb480cb2e341a48c6480bb0dc419640398c0200e202dc5030381016607c842a808b114cab78c4e8087172c0bc817515fd00e633e8b528037085c0ec82bb045612ca004c025001202d47c94009804a00c400480391dca039406f8ff31d4e3fdc2ac801b095500e693d80251d4e03ac02e402580623fd402180251fe63fdc1e1854900b23d0c0048f1d0212052c025805b096a12ec2798ff1007204a409582b9007e01947ef80450fad01960218031004a0d74808404580620c1410b808d0e4500e60188ff500b23d0c02d84bb1fe200947f983c300123c740a5803900961e1c87080451fbe25f410b82251f623f0c7fc81df16b1011602c8f430096002478e8039029600c47fa80251fe60f0c3c390e10422016c25d8ff1096a010c7fb80452021016e02c8f4300123c7446a80591e86002478e814b021200c47fa80430a9200947f983c31fee04a409582b9007e1c0404384fc804b3fdc02d80591e86002478e80251a52347c72040258086152403380251fe20f2c0188ff500b23d0c0048f1d0212052c0258e3d02061c6c241863f07e6019425a84f122fa0ea4a4084371fde0dac3318089151e0dfc31180510fca05b43c58fdf0256088411282b922563f447fc825b132101960128ff10796019c02185490206120c1f9805b1dca00c402c8f4300123c74084814b00ca2bf409481bb0f0e3dac3b894290bde3a9a032c0430a9200947f8871b020600c47fa80591e86002478e81090296012c03780852a823f7c11082251fa21a0c7fc402580ce016c021854900623fd402c8f4300123c74084814b00960ee425d8ff7010a01a408180651fde009404d83f329262c243f482b9102a00fc38084fc8137040c8698482804b00c47fa80591e8612ec1dc80091e3a04240a5815724de00941f985c12a7e3fe2034c0091e3a01647a18d291a3e2bf2033c05b00b200c47fa8f4300d23fc425d841d1dca002478e809b04c234a40818ff700861524084814b009602140328fef00ce1fd43f98783102604a4095848509f9021601c91df0e02021204dc0311fea0ee47f88069885a3fda02dc05b1fed01961e88211024e05b4028405ba91e010c01884d8808700c47fa800900b23d0c02180d31fee12ec7f8806900ca027c0048f1d283a203c02d406980623fd402c8f4309763fc47fb84b507860efc03440658086034c25a803100b23fdc04d8ee51fea3d0c25d8ff100123c740a58039009638f41ae8fdf12fa3ec403281bb1ed606c441b943b10a20fcc326825f000621a4833822122fa43fc7f79519151e0daca4c406580123c7402c8f430296034c7728043096a00c47fb809b06ba3f7c4be8fb11fea12ec7f88039009638f409d85591bee06c407d883728762144326825f000621a4833822100ca45f487f8fc3065a531435e951881a7010c03780311fea01647a180091e3a052c27d8087874a204a037c0311fea01647a180091e3a04240a583c3077e0f1c08f8ff31fde3fe468f82e1027a1e3c3c1806f225635fa037cbaf0361010e03780311fea01647a180091e3a04240a5804b096a3fdc25d8ff102521e1c02193b926fe01a606b8ff2808701647a180091e3a04240a581290f1620740188ff509763fc47fb84b500d214040218f93010e3f7ca8c8217011b04447e14087842201160228ff904460d9c7e8404582da01647a180091e3a04240a582e1079e3fcc3db81410215010e02c8f4300123c740849383037e00c47fa80591e8612ec7f88ff71a5206d421e91551ed500c602c8f430012) (ReplayFast.packedGroup 6 0x197437480032a42220441a802f16c23f9c2d7866d198e55545b3402f8032000c36586e9096a1524663914916be00bcae687072aae2d9a017c019060e0c2448189010072061c4eb8f74803300bc00c41d980fe28aa02cc059227105561bb803280df0d64004402f805e10bc2b38359254500be36e9131227610bc0178155095900be39c864b0dbe3784017855900dd011e81187232afa011a0ebc651116107362dd8a50838b49541d7847d0d19070e1a38076838301dc0c58b50836305ec6d941ad88d2559a0d4c2651235064624395ca83030f64081805080a7110c6ca86e50df20c5c157896306060de410685a5088e0fc4029411785521b2c42e40f38c5e2b6a062c2ef238d01be4ae806e805f10bc2ae856102ce00ba061c265045e4e9c48d80c30eee1a0420681e08087132c040401d80164b0a00cc6df003201bc0c380f3007e0d447bc92f5008600746ad8fa11bba0644758401d86be46548fb8003131a35b40b38944803300740378529003100760378019216e00742998c36803b006436f806f216e007419c8008803b14cc60040198dbe006497a8c49187214b40374019818a006436e801d0dd240e431e8ba718361bcc5f040c581e603141a7806f007e0602062c01920720074824806f0dbe031409d8175261621fc812903308be2de2062cbf318ae21045c4406fa5ea1f24037801d00321ba406291b70236045c51586f314e5045e39d80c580de031481c8a2a818b01bc54a801d018a16ec548801914e64cacac78a5c818b007400c806f152a1f24374903914560a2c3168d6680df1b7489d80c523aa18f400c81c5003a0eac5538adb1502278c51c83df00dd031600c801d0dbe4a8c5fc92bd022e475419a8625018a29544208a29097e28c2062cadb14722b1454083e1095e01be11f85690dd21cac8644019a2760064543801d0dbe046c03780c5207228fa062c9e915c101be36e863d15de006600c806f25ea264a037c06f25ea3112037d2bd003a4bd454d8cab0dbe302459c817500de40e45ce406f855236d411f83372a61007697a80f30dbe4a8c89d81e3066a007400c81a900de310464d8b350f8a06bc062401da5460cd407992bd15d644ec36f86dd23aa2a5c5798651158e0f8400e41a981e640e400c8b9a83372b142938aed25ea06a2046c1f7011a01420ccc23919f1065693d8be68327007c54d418f8da627220c5c18b00324bd459a418b8a5e2daa0c2c529027505e6297807682e314d403b4169857a471408d4157833e066c74040bf846602fa0aac3750955051e56c8ae315d5015e1c1807d028e05cc150816b049a0a8c49a805707b60b7c1af853d081105363d2807682971794240832e80fb00141af807d029a052c1af81871a29052e151829d298e41341f6863f054201f40a59467000a0d7c6ad814d870626c20a5c16b049a49da03ec35f000a01f44d88567053a11dca42895c80fb0d5c002835f0ac21dfc3f0829d05464b6c0c98d1909220d6c03e92fb183a04ec35584e509ce54646c0917906e21abc2c2802480fb0d7c2b08d1909220a7415082a3030a531c03e41478a12141402b41458226263c48741419ef2066c793412f85963aea094c35f0d19047628a8566813b03c40748eac80ff28fc04e8a39003e4bd451e8cd3025244fc2d780551476047489e8a2d146e149c4a08173229228ba02ad13f0b5e40ac1c686510dd24c2c36388831102210c41a866f0e0e460c22684ef092a435c20984ab00aa01fc0f881348253027451c92f5147a334c328851d025228ec374930b0ec616ecae6941727b20df4277811b066a247c44e412982520502095c527003d027604e812b0a3a0e345918a2d0b1a28ec374959d146e44fc2d786c712d225044408a2f106a12448c1412b803e04ac4d6893b023e28f2095c12b145a027400f8575023d04ae51d85790c7e04ac094817308ee4af42088a3d06fa10d44b488830eea45c42d785b32baa28da094c129003d04ae32e801f07c628ec2bc85690e5a4af451e843527b225a4441887f1092430c0958a2f25c60ca4514412b8c3a1b9c1a141298a4e027697a8a3c803f2b2c04e8ac51462007c56386510c5a4bd456481291461007e04e8ac514622b2c095811d025e46cca9d801e82572a7c0958141927605ca095d2f5159218b40a08ac1025603cc56486cd0ca61b5c897954f10ee2abc42185072522564a0a0d13d227e2b0c2d78456825f2b0451880f315921b34328888310fe1d64814912f02360cd444c82af1a0e16bc2d890751b7a2b0a04ec12f2a1a2b2c0a08ac708c602720a0c12f08d60fa486b8ac105320e440a083a71586433c85e8510828304bc2ba8541295d04be09792bd159104be5188637153e2b2c32e812f02360d14814886f202644d4557814127b22b1a0a0c4910dae1f0437b82770e4a118c233412f953e18fc0978ac7000a24ec1908fa90e4a2b0c1698aaf0a7a21c2097ca9f159619745188637025104ae19f8a788253129c53c40bd8b5e1b2484740bb8dca124c32686e5230e02ec122835302620b0a05dc64d230e09c413a81f3017602f402981848237046c52d8a7114c6045c52f893b03c61f244b4887f21864094093c79b00ed046e08d8172823b44f41ea411794b6047408b8a6e823b298c293811c822f045c08ec173024e297403b8a711276078c374811d14d6))))) (q (q (q (ReplayFast.packedGroup 6 0x21520e3c239037714ac53c41ab851618b411e89ab2616220c44f928b0cce027489f82d4832f0a2c316823d0492195417281fd150e11cc363864f17820954570873715d216bc0f288770dfa163c303889e830b28c4121852b03b105161ab80028257090432f874481ff01dc0c2821881d30cec36782a903f5034e562821f0a562a52060c12b058102262bc808915e60d3415c81fd0c5e1b3447388e30caa22ec15781e512da2194430880710aa05741e1905e8133046c0fe862f150e4f4c3e44083856636fa032cc3701d214bc539405d8706159a01ec03d0106059c02e81d30a41017628a803d01f6040c032403dabfe1454aff855b0aae00f4251835f05de017420989e10006088c4a58a97115a1b1c37680990c322a541ae8a9b1fd619447fe90071d623d3c8c083bd049e053c6a44099894657fc2ad805d13c2104c1af8557007a059c26a868d1bd6014411993092a4a28aa02ec03d2bfe01dc17784a30ab6155c4c7805d013248a405fcf791e9e06ec779405d879a01741d683a9061a35746ca896f0cce242204ccd5d0885021e59281fc80cb128c20982c0807b522c2ad808700ca128c01e406586b20d7c04385570ab602642518413298a208406080bf1ad2019401840c186b2059c043855b0132144c02884a308262c74163409982ce0d642ab835f010e156c3268145013201441ed94c31ad201147bc409986b20d7c043864d0aae0514a18855b062a128c20994c518ce20842f980bf1ad2011413d8f68810f021c41b802b2915021e1ac81872bfe155c3df403d85f6104c04c942e8057034c043854905de03fc00481ab03423d6c79791f701f6059c65a855701820d7c7ba8f770056009c122800301e20f0c09a82b925360d747b3822110361c147bd92b3123e3dbc16e803d27ba071c7b840ff85de4f7c17391f701f6059c6c580c0810f03fc2ae85630a2647dc0d18087032d03fe06982ef27be03fc28a93db05cf2f9c16140ff81fe030401394850ac2059c09a8087869a021c00440d38a0600bc17385610206521490f80d3018200ac01381350dca45e41e8932d00a2468411b834d253501a62b88068825704ac0b9424d82d60932173c02f0ab9006600c8d0a85cb006461342e180322e4a01cc0190071019e00c806680cb00640324069803201a216fc0190791080600c820085b3006429f42d780320d0a16ac01919f90b4e00c8d3285a300645c042cb8032333a076c01901d90b2600c8cd28587006466342c18032324a15fc019191d0ade00c8c6a8563006465e42a180320d8214fc01918d90a2600c94dc84f700648cb42778032240a13ac019120109c600c88da84db00645a3426b80322cfa130c0191615097e00c8af084b300645b54253803233ca128c0191591090e00c8a3c84730064542422b80322b9a114c0191555088e00c8a98843f0064576421b8032237a10cc01916a5085600c8c5284230064615420d80322db20fec01915e907de00c8b2883eb00645b241f380322d9a0f5c0191999079e00c8cfe83c7006465f41e180322fa20edc0191a2d073600c8c64835f0064672419f803234220c5c0191635060600c8c1682af0064654414b80322cda074c0191885039600c8bb4814300645af409d80322b7a037c0e92229013e1a691c7009e185c1a682d51372059c6be91b92a3d013e1a681f3238e013c0b394a7030235e2027c29d062630b2020cde71b5206e46b2402f830e0064020802f2c0a2db2017c0190082140c66391490a7600bca3b883d0ace2cf420691790d8a1b9436b804f0a5e062c59f8b5f16ce1ba44b486270399013e00c8b5316962d3c589941716a100be00c80410a06331c0178b53009e00240a583630e49013e00c8b53066a0d241a38aff16260d7c05d402f8a5e00ba020c04f0a7612d42a480a128ee15642ab806f00823a3401b809c808351dc0ab81a106b2010204ed47702ae059c1af8003013a3ddc7978f751d1a3b2c1e1804b02a206cca8d8009004e04d41b182d71ece274c983406fa8ee03940d9806e81cb3a140dd8e8c81431524914918b17ce15642ab8d0306ba067c7bb8f671e5e3b2c1e1815d06be000c11080e500020282072c0e517f5067e0d0806e809f14ec26f818f0ab2013c0d786d31cbe3724729819f02ee05d49149121188d06be0c783591bed055e0ab8f01035e3a320cfcdc9033e34ea027c4d109b6013c28692fb07f1013e0c78559005e0d7c00184df09a2138426d84b50a92013c97d8df7066a052e00c853b0a5e331c5a88b551676452437486c70cba25945a5404f862624fc7178e671cbe394c110815d077214bc078804f11ee4c1a017c0190dfe076c5b58b530a762cfc1f18b6d0cba00bc0a58b672616220c3ff85030ace1134211839127e225746c6818f93ee063a0a5c019005e2db40ed8b6b0dd2078458d831300722ca44dc82b102962c2a0f0c01916d61ba40eec01916161a3c59441db8f821bdc017850d10560e2482e89f6805f006429d8b3f16da155c1af802f16ce076c37b835d2045076e00c8b6b2616000c4418881108620d40ed85bb16be452466341db80321ba44818901096a15245208b3722922d7c31392d1160656040ae822113ad00be00c835f16da14ec59f865d0aae156449d80d70d1a2dac5af85af0d922d84182802f16360d646638009017601a2017c0190d96) (ReplayFast.packedGroup 6 0x220c42187c9041e21ac06480cd04520e841fb81731336189c15786e514024aac2268223130a04cc1628935013d019615786f90636018e062830280bb19348c380750065013e0328019069a1bc402f87c90cbe1d0c4419097096a031403b804f050e0d7c14180c9030e2f9a027c019009e019425a834d018a01ac45d81e5238e0c5418992c703da017c1b4837b007a061c0048077096a031418982af0de21f2432f874311061dd4440805d0dfa0c0c102886b019a018c12f809d043e189c036406391061dd4031806d15d62b7455494a10cce0f4c276406d80ee12d4036817b1eee3de479784bb0a8e0f4c7b8406d958a34f4560405d8de21cbc02e81470bc652847a88fed201a3dec7388add0e0612e4193406b869a471c18984b50c8255d44dc81d1007a01b40e2854706390196378805f0f92197c3a1887f204a090408d91c301e24502027c173009e01940d6825e80cb1bc402f87c90cbe1d0c44088350032019408d88450c4206ec10f4065a58e066c1ee809d0a4e2b02027c6f100be1f2432f874310fe0064032884b0236013c45d406580ee1bc402f87c90cbe1d0c43f902500320a2412095f722820cd408d804f1639017610f801f80d6097a00cc05f011a006413180c10033007c00c808d00be01fc114846f04a201941af805c80ff090c02f8019011a007c03f82230c7208fc397865d226a03cc1ef8883089a049c424407f8aea01fa00fc08d0032152402f8185047e04ac138821b043e0b2406d8223003e052411483e30a7227346a2882902fa05fc2b6856e829354ec4418651228e027403b949b11ca24ec12f40db8256087c02f808d04a2036c0bd8076825702340c2826300bd03060ec852b146102360fe8019011a2bbc25a8acb15ca14ac2a385751535023600c893b147e2bcc0cb87c88033052400c805f04c60234060801904be087c0d5806a818303040fe808d043e006402f80772a7621fc8128883212e12d4954811b0256031419a949b04a104ae15786f906360c0c10284a8803300640b9408d8326094402f8173096a005c41c808d032607f412f81c709e6090c246949b0f92197c3799223025617f438582ad10c62044610908f098a04e411295d8838f1a5417187c8835b149c5634193811a05cc02f80870a4e007c2bb8246811b05cc02f808d067e0062046c08d091a0942046c2d7066a0b84046805e81bf1b242d983ea811b05cc00b825f09e6090c8e3813302622c7425a88390e8e2204442880d106a1d6c261839101be18ec04681f10546496c68c81bf01f643f42a98295270e088c11583f50cad037e04e907501be09a411541838a562a6a0a4c17303fa149c150819281e71974378805f0e5e090c111823f01e618e41ef88830ffe3d04a7784230ad208ac1c8809d0cc61bf4aa54127a9de15a411592bb013903ce8f487c880ff1f24114913510fe430c8128127003d019623786650d162084312863b044602741f0856900ca208cae5807680cb0f84ab887c880c718a4079405f80c605cc032851500ca017cadb4065847205245408a830d8e018c0b9806500fe57cc437901314ea25a45434065830600d453c806302e608e429581ad00c9060e0a48a81150e194454186e9047218a4363806302e654ec8c08335022a06ec08d82af1a7a451c53e41498472018c0b98a8714f214ac0a4806480c7018c11c414992762a0c374857514ea54844418881106a1dd453c83e3047224ec54186c708ee1f240a48a29294e0a740f794c50d1a29f41be85af059d052611c87290c6e08f48c294ef14fa567453f407f8376046c1578629066a052417286e900fe29d4a908d3d14fa18a402a811480ff045419f807e829306ec08d82af0c520cd49638149155a24ac55141498376046c9638249066a2c740f282af0d8e18a43298149114a22a45438a7d06961ba42dd88070fc62194430896d08b2024c42a81a6829306ec08d92c7038e2b8498588830f92425c1208149233a01da0a4c1bb02364b1c46088c503ae17142e187c90ca60cd418a86c70c520454143828d0cda07ec385939d0292060c5608e5b10e507ee08d84ef0175075e37486c70c52075cadd8d67046a116422a8206838f06ec08d8335163a079431485690b765284418901326161f241208475159504560e3811506222a6a08ac1c70376046c0fd852b14f20cfc51892c7022a2b020fdc1c705a606ec08d833500ca0cfc51592c708662a420e3c1bb02360abc169833503fa1ba403581ab2616090c69e92c7013906ee0e3833b03f606ec53941fb85720b5c0e3833b053e19340fd8a7514f2149c0b98469228e439c2368a7c83f70ae416b81c706760a7c37486cb00c605cc0fd8035226a2204a0b883503de29f20fdd417229229f20e3c29f04720aa4985887f00ee1f2481291b504a103c6144807680d708ac078806b047103c611585b70d920274365811b258e090c0e387c880d716dc2b5821b04e21ba4328872b03f6359c85692012b76075c11a82211106220443f83b901e20574812894d00d64aa415487fd052246ec25b957106de107c9fb41fb8dd217dc31382c9013a4b1c08d8077215a21fc81282892281071e449894683571ba43e4828b0c5a06ac2d78d6683571bf437487c9051618b41aa86e9051618b41248655035608e40e382df227e29f4a4a84730b76296c19a894708a2)) (q (ReplayFast.packedGroup 6 0x6486d907505724e8c7c240198116242c3c9800706b60d7c00c938922a2162ca2c8f9500923e6a01dc35f000e019c045835700120d6c07f927b00ae3c346a58109126e006611282171f463e142e48226800f001c1ab8009163a0b5a003c08b06ae00240338019000e00ec03482bb1176046a034cdfb00d203bc073807c80d3519403d403b800e022c00c81590492019c1ab800906be01d445d803b1e723b6c03481b901c2263c0e4876d022901d6003808b00320924033811080770aec08d400785fa022c00c81590492019c1ab80091a62001c03a8b2b1e29001e0458d310032056414d829704920d5c004815f00a20ecc003812d0faa20746fd82ef012a12d40a98fb8800f056401d82bb06161f343d381e923fa001c9ce80e101ce3b7415a8e9c80330924045835700120d6c1af8de71f060aec10e801905f20bf41808f85020608248fe8f9f0f4e0574109401981160d7c79a814f1f0608741ab800905760924033830b0f961f343c687a703d2004400c813c822b3b6c8838e9a82230d5c004835f02b2044415d821d06161f2c3e6878d0f4e07a4008927301f6242c77b41119e723b6c2df8f1480eb0aec18587cd0f061e9c03a41039f063e1478687b50c1247f203ece9b04ba3eda03dcf3904e63d7203ac1e923fa00449bb8f1680d33e0c79c8edb081e3d72033c07b06ae0d7c0c388cf24f63354004807500ce22ec97d8be7091601a40fb406781fa01f414380c72056019a03dc35706be061c467807d01fd01d61ab835f030e233c93d8cd500fa00241ad872505de2f9c018848b01fe1b5c09982dd253a0d9403a807a80cf0b8407682d92516019a045c35706b60d7c6fc807706b6022c752835f1f1e49ec77081b71ece0d6c1af811501163634752408b86b60d7c7c7803701ce040c03b81151fd6049c1af835b1f1e045408882fd01163f02093c4d10069022e0268549134e3fa47f583a31fc60ee42a18541083a12d40a1808b1fda294c2cc839e82070d6c1af810300ee045679f8f8f2bd606d4a328f6682070d6c1ab800906be3e3c0738111039e1e7c6768103049238bc36991c505ad0446717815b1a56343404a8fe882074dac0588f67011e5194770410182d601c207fc22f035103ee4688f0c81d703ac82840f983b6371c577403d806a03d42a0818701ea05bc0ea80fb007a263207ac557030e140c01e8141006903a608180e881e7056c0e58bd10f4503c683a843881d3040407a8de8813b005c0bc809b81360fcc060409b84322cb42ba809b16a22d5437484770d8e022404e856709de0c94aaa8dab12d1027623b809d06be5314410409d813a0d7c410409d811211dc33191f32116027480d409b88ee2d4404d80e90112151c8be856323e6406a074c4770c7e25acaaf823729b203f403980e90a2e159a074c35f12d5026e5918b4116aa1ba423b80890a8e44d42b18881106a026c2d781288137211c277855c80d30ce40c54031806246bc106850704da1bc40ee80768063062c0888031069a08040a2403180ee062c8d7803101d2350c03482970536026a074c93b031604440f983210dca04ec8d7835f02de434caff90fd000603ec100826f03f2028431380e90b5e16c433680f91b1e1c740fa8e5f0dee491a074cca7041a2804386845b0295036e01c807681930e5c0fa40c1858601da04fc179169502760178076810f01540438099829601dc2968218810f015404381c104da0224106896910fe430c03b821919ea07da043c055041a09b40468089226a220c851825703ea2504ae085af227e028202ac08d0112194c04e9607013e0264060953b0de2220c440887f106a1d6412b81c100aa021c31493d9066a210c3ba8b150b761d8c47294a10d0a277c1be8af903ca1134143924a80ab1b1c31481ef00a903063148b110182095c22440c18d9e070c8c04099813e581c0468089019202644379013139e4c2c0e0409980ee18a406086f1226a14bc5a5912f066a0e6c04c40c181822d0a064c09f2c0e0274314913d205a01540e040c180ee44bc1a08b1e813f027c0bc8b40813f581c04e8089226a220c851809f227e16bc0bc886c813f581c044913510fe1d6444190a3011a027c5ad89410b5e2d7428a807710764a6458a409fab8244bc03b834114fd027603b852f0a6e2cb204cc9cf0381023609d817101fd022603b826b0a5e2cea03fc50d00fd021e41d807680ff1b9c03f8077030e01146e4407f83821944314807702f2134a03ac36507b603e2036c21721bd00d600c803480d751dc0c792f917cd014e00c91a70069013e00c80350882061c3084019803201ac029804f15de2bcc036834d001204543e484b5107240b40448ae080db01b4029c04f03fa01ac00c805f053a014caba8aad0f921984565807515d203a408d959700ee550c32c407580320a74029804f159607f433188210305014e027805280db013c577804f03fa017c08d943510ea20d40358af30d8e12d441c801901322b2c570852b03de2a6a035c04f1276014e0438172809f12d4027805f00d6211408d8019069a0194102831b238a1bc403b80c50f9221ac06480cd127604cc0b985410a4e053454f90d321fa014a035c05f00d6046c03b81b104a101ae027801900be12d41a68065040a22ec963809d0636471418a81ed0dca005c10f86510df21bc403b80c52172) (q (ReplayFast.packedGroup 6 0x23c14980b1083a1dbc3c2879112b604fc78684b500163e8c008916d0cd252641bb887c80230f6c080400b809608944f789d91f3609347cf4001809609941248009045a1e743cf878d0f5e1e0c4ad800b1a7639e47408c5f121651140008011083a008474e81df05ee0bfc01182251d6622845ac8687093a250a011cd3b21c631d427a82091d5d008625a82170416438c2cb839307660ebc7554019800e001413382650032008407385bd1a760162010c007000a09941af8019180a099c6f380591f350066a32800f000e0014132824900ce022c1af80191d2e3d6c086936b221a242a00cc01904e63a3200cc22d00171e7c676879d0f1a02c4005890a801f001c002826504920d7c0458b0d00ce3cd474280e7001e07243cf8ced01624db40478f2f28ca3af2007c35f1e6a001c00282651d0a039c01b8da904ce0a6c124808b161a019c1ab800913ba03ac8c58ebd011e02c43b78ced0f9e1e7c0e7800f03be3cec10b8018801f0d5c004808b00ce0d7c003800504ce36a414d89dd01d62f9c1328e8504923cd40738ebd011e02c43b78785004600845868ced0f3e073c2a4800f006621f41f785428047041c08993771ded003e1af808b161a3cd40338007000a099474280e70492099c6d4829b13ba03ac75e808f016233b43cf81cf0ede1f3c8c5803706ae003c004402186be022c5868f3500ce001c00282651d0a039c12482671b520a6c4ee80eb1d7a023c0588ced0f3e073c3b787cf17ce462c01b8357001200a4053800f801e006627f83b300e20c2c18782bd09f23bdc0b58f4c801f089410b8f510b423cea002c007045e008c6d48051000a022c011800f1e76085c026835f1e6a006474280e7006e36a4586800700ce3af43d28be700421d7c3be8ced0a9250a41f9803b28b22f1c0128f510cd60f5c1e58f4d0db61c142e3403b80923cd2012c105178e120c340867b0852029caf2877680430014011800706ae0d6c1af80251e9651647a88021078e3d32010c0251e9608bc1268021238a25e2012cda9078a0ef47a88f45015a265a010cda9045e0414a2c82a500423d4433d840707823d12010c7a51b5208bc15280211e96213c3bb4005804636a4003822f000a014475e400586be008c79a80191d0a039c0458b0d00ce07243cf8ced001e3cec10b804d006e55fc1d98da31b4e023c0678b97285202c413e827f083a3d041f9844f11063d2c082840b0906001404d882d0a560832007c35f00463cd400c8e8501ce36a40458b0d000e019c1ab835b03be4bdc15c800f03921e7c3d08ced0f9e0c2c1128f5128b202b409085a11e963d143fd83fd28523af2007c00720ea0d6c113869b25ee0ae41af8357238e0bfc0118f3500323a14073803701162c340338025044a0c2c86f87d10a92003c7a4803b23161e945c28c711e9900ee07b9051087a2772012d0751ea201042e4861a8047001c033808b06be00ec0118061044a0094113907505fe09cc02b804128ca186c2e48f7a80834bdc37281df17322f9c020812100d31684400405780ce01da012c08b0046085c112806100760064003806706be3f3474e94591f9200946518edd045a023c3cf8ced27f602cc1998fc4804b022c0118217044a3f347058007045e03dc152867f0cf20292011c007004a436c15c803b00320d7c0458b0d00ce0c2c3e587cf0f1a1e8405a8023045a421468e94651d19008e1af808b161a001c01290db05720c2c3e987c700520d6c1ab82030076012c00c822f00ce06e403482a501aa015c0118d1d08ba3bc4340803701262f5a034c35f01ba03dc08290df0093153c5eb40258076012c00c835f01162c34003822f00ce0d5c004802509121d2c15289b701ba041402481b908ba2f5c01b80690a9e073a034cb0d0f421e8c4f794271732162c7734049845a1e843e782bf0615009631d80238076012c00c835f01162c3403383570012042c0128d1d00920c2c86f87cf0f4207240dc845d01f600dc02b939d1de2008c1e39459173101261ab800905720b5a012c2a3000e022ca32802506160ae40249486804b1f2c3c680b51b92009201dc01906be022c5868007045e379c01d805181ee0a94028863b0049014607b87c7009300a406a403b86be3a5c01b8de7000e019c045835706b6347476a808f00763e6c0248225042e3e8c7c281df25ee2d640568f9713fa3e52024c35f1d2e00dc68e803b1f363b54047804b000e019c04583570012042c78680491f4601441e183bd1f3e128c7ca4051806e1d7c9ce8ced05724fec4cb8f9480930d7c7cd8e971daa347401b8067011627bc3b78d23285100ee0258007045e019c045835700120d6c1af810528b20a947d1822502163c3402b8f9f22a20f1c846402187660f0c1e283bd00a23d345cc8f4502d602da00cc00701fe49ec01d918b00320d7c0458b0d00ce0d5c00480491d7a36a4070806d1e964aec1138f3b042e008486f8c4d05723d141c689fa80430d7c01080571dee519c15e8d3f24e50126003801900ce022c01d946701fe0d7c5f3806900da2f2c1398049026e015c7804049979609cc7ba80ff0cd60d7c02482b91eee17744fd83f301e501b6a2c80c280d335942078dc880932f2c95d8273044e3d842ee806c807703f42eb87c680330d7c0458b0d000e3cd407f927b00763b54a338f5b17ce043448587950fa6) (ReplayFast.packedGroup 6 0x964374827704ea16bc2d38261072245f421384c70126032c086813901421e4c2e090e080fb0834031808904da44d410c8881106a1cf41c8839703ea021c37e820d0062096437480830b5e010438386c90141019e106826d00c6022489a8881106a20340188259027613cc10c873d0b260adc1c881f5010e1bf403e8083017a0282031c099083a09b4106803104b21ba413b827507e6019c05086c90e86220c4408843101a20d403192d10b760f7431384f709ea1c24ac089df034e579a031c21904da00c412c80330276150490a839100c5019e1f9801504da083401882590dd2451c89f838d04321d0c09d85410b5e2204279880d106a1cf486e8691021a242c3c787e9284a3ff200ac26d0062096404e8883110221fc84b90a31086430c10c92e307ca180c2fa85fb0bfe0f841f183e70296022400a86c901422e441c68066802b0834395803104b21ba40fb8219091a045c0448835101a09dc13a885d055a0aac3aa87510ea600543e987790f261ff405985970dfa02d42d793cb04c20814140828501c6034205ac7090e0e242cae740b384321234106803104b21ba40fa80b30e121674610830a816707d401882590b5e16cc0508077227e0b0a04ec20d0062096437491e904c100ce000803300b1001604e8004816303a4002407f8cd601fa057c269000902a6abb8004802f005c00240a7815e0012052c0d70009028e19180048027004c002409b863e001204ac61f0009024e6e08004811f217c002408b9bd60012041d42d000901f6ace800480f7183400240758cd632da038cbb1000901b6aa4800480d31284002406796460012032c83d0009018e6bb800480c31c9c00240599042001202bd597000901461188004809b0a64002404baa1a0012024d4a70009011633582f480831724002403b8ba60012019c665000900a63318004804b190400240238c7e0012010c4770009007634680048037092c00d4019892a020a009c0012aa9001600280f88023149c2978172800b0044002852f01a60044002888f0f92470444187ff0a4e05cc0098335006a0b2c07685030dce2c7405d82651779004e0098011089a11a48cc8aa6802700440bc800480232b140028c4f0682339c02287d8801f00041b4400d8d721aec6e48686800f40ac0f8838d0c8a1b8420d82f307320acc24a87110245001610f8005000e094a002c00503e606bc10f802f187900160f581e1001e08140ed86f103e600140f180cd10d60732002c21f03c2076c32f81eb03e61bc43a1887f204a220c3ba800504a6004410881cd206605d4837800d01ca1a5458e92c703ca079c0d781910a5a17d40ab858306fa4082008c21f03c2076c0f586f10021001600281ae801f076c0f586f103c2087c007821100231a3c0e6400f843e003c2cb81e10cbe07ac37881f30e8e0734441887f02ea40fc6ce8775214640940728695001a22ec963806503ca079c1688aeb0afe55a406f95e90b0218940ab825303c60df494f400f833e1bf40f586f103e61d1c43f9025039a003c1578313001a018a007c1cd03c207ac37882110d1e087a006c21f069a40cc07240078a5206ba002c529043d00060338077000a4144000848f28ca001c17e822f00ce022c1ab800906be00340078de71c1637247378e67042e0044a478d831cbe0bbc2a8853b02e5003e1ab800105f20c0400787130189003e1af8007045e0004002848f20a200340148067290e099c05180590aca1eb40b9400d804e03dc20a94ba800b00041ab835b06be0014006800f05f20254839835700120b5c0008165000e08bc1c3806706ae002414d8935024e406c221805f02360cec114400f81160d7c007800106ae00240338005001a0d6c36981691e19004615e951c801f0d5c004808b00ce0d6c007812502d1003e002835f00020034008800f0da63c92008c35f0116000417e8005001a085c3698f16801f00140db80e106be462c006800f1e023c9c000811901160564003822f00ce0d5c1ad91c50022073c2a489bb292e06342a1948703fe09140548431138100463d087a30f9e4dfc18794711e3e1c047948997053a0bd2007c00506be0004369800d9bce06dc005c1871b910016045800105fa3b7403383570012359410b8b2b0da63ada000c007045e019c045835700120d7c586800504920a6c132826704b6003c025800113ba002c0dc801301d6004468e8be708ba2e6401b8225001a077c11382f705fe042c07d811300323ba41dd908d0e0a08247784019a0ee02a40aa400d844a00dc0258b0d1946042c07d800d1dd2006477883c7177500660b58934801b00dc68d92b50ede0032009cd6528ca0b32008c001001e002c0dc835f000a0a6c4ee800704ce099414e824901162c340338357001203ac68e8be708ba004c6518217021603ec00880211de23ba410b803700960ee425d88d709fe0072009c1df05fe1624034400b86be001414d800113ba003c003826704ca0a74124808b161a08bc03383570012379c74b80eb006e34745f38ed5011e02c43b787e70f0a1e444ad8f0d00163e8c0088f9f003204f400980211f2e0ee446e839d042e165c1138f848043008421d86688043044c13386a88033379c25a916d079e058c21b887c8003003c003800504ca0a74124835f01162c34117806706ae002400c8d1d0002379c74b8ed5006e)))) (q (q (ReplayFast.packedGroup 5 0x39bc01c800b0076001c87e8461026605b486a9072800f00ec01c8019000e069405f8004800f002c01c919521a60d741af8d69007e41cc16d86b5004600f4aff818900ea001c1604023978a008a01fc1a31afa2f1483982db004701140424019807600e400580191afa471a00cc03900760d741af808b003a01ec8699195001600648e3948b034a02c4055803f00460b0201fc00b0c4600a400b85e90dce02b404a83af04f100ee1ac80399a9a0012018c34d001500b6029800a802b0094000834d00ae003c028809b011e159a005c187005a005400592fb032a0012005c00b002a2722016c01528ee002a013c1d30062031c019801a802b0d64004800b05ae0054013802d0063000401780a6805b005c01f401b8a8600bc2a340158016001400d8335119e335493d80148037006c158800b0a5200b200dc01b004f002c0138f78805b00b46e28180805b0d1c19c8214804f00140ba817700720d1c5f8401b80160d7419a8559005e07440e980f506be000c6fb92fb026a00b401381a103660cc47978f671eee3a340a8802b0a8e006c1f48cae80372524a3a8f6100363d7200ad2fb17cd002e02f811b0552002c00b80150d9e0cec01d8031023d00ee56382e9159500c602f811b002a0cec0058035000a140c3e4852b29362a6c0198065155a06fc0de40158016005c02f811b05520014144825f03fa1ba46ce87c88017017c08d80050f920aa403c8289088a07f2002c077000a58140054005818202340058005002a015403b802f00621f042868d248063002c002801500ee14bc0468055005e016c28181c1006216ec03f8b1325f60d1c6d784aa8063002c002801500aa02348a4809e802b005403b800b011a03048a38b4b006244bc1a08b20806321dc3ba800b0d9a02340608469000a18a446581c10a2a04741ae8046800b0014046401582f2002a002c0050017083401882590dd200ec3a181f701b621fc81280150dfe0104130906f22820a9c0c5800b0e2501061208260807700ec1064015841a005401dc65f04c10056031808904da02640648063011209b404c8395072200c412c807d010e13d427b84ef04320f8c1069135091a151c0338549110220d444187ff0eea0054374872b04ee09d437e8093015e020c1308205008200ec05085690d922c0c42e810f013a02cc3ab84ff0ebe20143f480b5084a025c3a682ab03ed02d6475846507fe45c2059c0dd0196289406c89831f420584097409d841a00c412c86e9044235040fb409980c609b403e84ef041a022489a821907c6151c03388830ffe458a049c08700521bf4136848d041a022489a8881101a220c3ff80150062) (ReplayFast.packedGroup 4 0x8ec39a8c06803f003454480590c261b9a009c011001a007c0b9893b158e002c02f8037153e478432e82af017228c40188013258e2b0c3758ac0803f003400b80110a920004005805f030e2b1c00391e10a86220c43f877508f614c45188a8d11764b1c03481e52b122b02009c02900020094018804900da028c030800b01360dec0384011801a004c574802915960004008852b00b22a6a009c02d15e61b1c565800d000200442958a9b0066004c01080590f922ab42d7807b298a435c1be8ae10c5e15f441894ed04822a1a006c035005a0034314800b00be013c00f8ac7055e1f241318a6914620cd401140378a76006200fc00b00be00140c3817b0c2100368d981fd003e1bec005805f0dca0abc00281870e260a240064023a58e24ac5604019830e001e73780070da60064011800a800f00641ac8009000a02fc00c835d1fd600641af8003000e057400c88a71ef2088401c803701220674127806f07860ee48f99165200d00e693d8eb0800f006400380f52015008e1ac91c6803339bc0038561000a006424d800b02ca1b9402183011221006600c86d30071006600c9563000d006693d90e90069001e0118e6f000e00644da40239cde00d4373800a8033001c0b08e6f00161b9400c86b30922244200cc00b0dca001c73783b0800f)) (q (ReplayFast.packedGroup 3 0x4c0cc8073001a029405380f108e100362ac835f001a0022009cd470039003e0088313001d00461ac8031000a061c035400d800203d40e9802f09324f74022841313c20e044a54001800a00440fe800104860034005801700be00d40c3825f047e0a2412880070dd2004c114853b02e61494a4d8223066a012c02686e7238e4be46be8c9c8027548440f887f0d424722000c01104a2017c00680170016001400080a9002a08a40df81bd0f91000600580350022061c0038031238e094400081730a8614941118131092e0172008c0350026047c02f800b002600040088037000a05ec3e486990a56007c120817b07c6) (q (ReplayFast.packedGroup 2 0x3c00891c702ce000c6be90fd030e001c2a084910102182c30e84170581000e005800f0032004401780c50ab2074c002835f238e059c58e82af0036061c0068027001249ec681800300560684147819927ba01cc6aa400d8016061c00780f5003246bc1898011005e03142ac81d306be471c0b38b1d055e) (ReplayFast.packedGroup 0 0x10016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33316 : (runProg 6 (evenMask 217) (s33316,get4 s33316 0) p33316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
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
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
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
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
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
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h91 h95 h96 h106 h109 h128
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33316 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3686,(R (R Z7822 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z915,(R Z4726 u127 127),Z915,Z915⟩,⟨(R u46 Z1939 46),(R Z5355 u109 109),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2732 53),Z6422,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3883,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1151 u31 31),(R (R Z4822 u78 78) u93 93),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2077,(R Z5681 u109 109),Z2077,Z2077⟩,⟨Z2901,(R (R Z6747 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z377 68),(R Z4113 u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u95 (R u91 Z1386 91) 95),(R Z4919 u79 79),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨(R Z2268 u42 42),(R Z5859 u127 127),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3052,(R (R Z7067 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z621,(R Z4484 u109 109),Z621,Z621⟩,⟨Z1735,Z5086,Z1735,Z1735⟩,⟨Z2584,(R (R Z6166 u64 64) u128 128),Z2584,Z2584⟩,⟨Z3412,(R Z7408 u47 47),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R (R Z4749 u78 78) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1984,Z5405,Z1984,Z1984⟩,⟨(R u117 Z2751 117),Z6494,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3986 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1226 96),(R Z4852 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2176 106),Z5698,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2928 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4184,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1433 96),(R (R (R Z4971 u79 79) u93 93) u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2293,Z5966,Z2293,Z2293⟩,⟨Z3102,(R Z7160 u47 47),Z3102,Z3102⟩⟩,⟨⟨(R u46 Z662 46),Z4544,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1797,(R Z5168 u109 109),Z1797,Z1797⟩,⟨Z2646,Z6226,Z2646,Z2646⟩,⟨Z3471,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3791,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4768 u78 78) u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2024,(R Z5529 u93 93),Z2024,Z2024⟩,⟨(R u117 Z2783 117),Z6622,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4025 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1303,(R (R Z4877 u78 78) u109 109),Z1303,Z1303⟩,⟨Z2209,(R Z5749 u127 127),Z2209,Z2209⟩,⟨(R u121 Z2944 121),Z6918,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z523,(R Z4258 u93 93),Z523,Z523⟩,⟨Z1510,(R (R Z5021 u79 79) u109 109),Z1510,Z1510⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6036,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨(R Z3209 u110 110),(R Z7254 u47 47),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z762,(R Z4626 u109 109),Z762,Z762⟩,⟨(R u4 Z1834 4),(R Z5196 u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2681,(R Z6282 u47 47),Z2681,Z2681⟩,⟨Z3540,(R (R Z7587 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3854,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1110,(R Z4790 u78 78),Z1110,Z1110⟩,⟨Z2053,(R Z5579 u93 93),Z2053,Z2053⟩,⟨(R u53 Z2822 53),(R Z6678 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4044 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1338,(R (R Z4893 u78 78) u127 127),Z1338,Z1338⟩,⟨Z2234,(R Z5828 u109 109),Z2234,Z2234⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z6991 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4388 u93 93),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1643 96),(R (R Z5046 u79 79) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6098 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3352,(R (R Z7331 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z843 65),Z4674,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1879 53),(R Z5294 u87 87),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2710,(R Z6340 u47 47),Z2710,Z2710⟩,⟨Z3596,(R (R Z7711 u64 64) u128 128),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3694,(R (R Z7842 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z940,(R (R (R Z4734 u78 78) u79 79) u87 87),Z940,Z940⟩,⟨Z1954,(R Z5362 u127 127),Z1954,Z1954⟩,⟨(R u117 Z2738 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3894 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1183,(R Z4838 u78 78),Z1183,Z1183⟩,⟨Z2081,(R (R Z5686 u109 109) u127 127),Z2081,Z2081⟩,⟨Z2908,Z6769,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4120 u79 79) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1410,(R (R Z4934 u79 79) u87 87),Z1410,Z1410⟩,⟨(R u106 Z2272 106),Z5864,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3074 u64 64),Z7072,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),Z4494,(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R u106 Z1749 106),(R Z5108 u93 93),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2601,Z6174,Z2601,Z2601⟩,⟨Z3418,(R (R Z7433 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3745,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R (R Z4754 u78 78) u93 93),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2005,Z5412,Z2005,Z2005⟩,⟨(R u53 Z2755 53),(R Z6522 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z3995 u78 78) u93 93),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1242 57),(R Z4856 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5703,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2932 121),(R (R Z6862 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4206 u87 87),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1455,(R (R Z4977 u79 79) u93 93),Z1455,Z1455⟩,⟨(R u46 Z2352 46),Z5982,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7172 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4592 u109 109),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1813,Z5176,Z1813,Z1813⟩,⟨Z2661,(R (R Z6232 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3491,Z7502,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3805,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R (R Z4775 u78 78) u87 87),Z1076,Z1076⟩,⟨Z2028,(R (R Z5559 u93 93) u109 109),Z2028,Z2028⟩,⟨(R u117 Z2787 117),Z6634,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z281,(R Z4030 u78 78),Z281,Z281⟩,⟨Z1317,(R (R Z4881 u78 78) u109 109),Z1317,Z1317⟩,⟨Z2216,(R Z5794 u109 109),Z2216,Z2216⟩,⟨(R u57 Z2948 57),Z6930,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z546,Z4286,Z546,Z546⟩,⟨Z1520,(R (R Z5029 u79 79) u109 109),Z1520,Z1520⟩,⟨Z2454,Z6044,Z2454,Z2454⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z7277 u64 64) u128 128),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4634 u109 109),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u68 Z1848 68),(R (R Z5207 u87 87) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2693,(R (R Z6292 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3570,(R (R Z7622 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3861,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1116,(R Z4794 u78 78),Z1116,Z1116⟩,⟨Z2058,(R Z5584 u93 93),Z2058,Z2058⟩,⟨(R (R Z2857 u87 87) u127 127),(R Z6702 u47 47),(R (R Z2857 u87 87) u127 127),(R (R Z2857 u87 87) u127 127)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4048 u78 78) u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1370 91),(R (R Z4897 u78 78) u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2239,Z5838,Z2239,Z2239⟩,⟨(R u57 Z3000 57),(R (R Z7021 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4400 u93 93),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5053 u79 79) u127 127),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6106,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3359,(R Z7359 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z885,Z4686,Z885,Z885⟩,⟨(R u117 Z1900 117),(R Z5308 u87 87),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2716,Z6350,Z2716,Z2716⟩,⟨Z3633,(R (R Z7726 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R (R Z4740 u78 78) u79 79),Z970,Z970⟩,⟨(R Z1971 u110 110),(R Z5391 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2742 117),Z6470,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3954,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1203 u32 32),(R Z4843 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5690,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2914 57),Z6783,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4134 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1420 u32 32),(R Z4943 u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2278,(R Z5868 u127 127),Z2278,Z2278⟩,⟨Z3086,(R Z7092 u47 47),Z3086,Z3086⟩⟩,⟨⟨Z654,Z4504,Z654,Z654⟩,⟨Z1765,(R Z5113 u93 93),Z1765,Z1765⟩,⟨Z2609,Z6186,Z2609,Z2609⟩,⟨Z3425,(R Z7450 u47 47),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R (R Z4760 u78 78) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2011,(R Z5416 u127 127),Z2011,Z2011⟩,⟨(R u53 Z2759 53),Z6542,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z249,(R Z4005 u78 78),Z249,Z249⟩,⟨(R u121 Z1270 121),(R Z4869 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5720,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2936 121),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4222 u87 87) u109 109),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1472,(R Z4996 u79 79),Z1472,Z1472⟩,⟨(R u46 Z2362 46),Z6006,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7190,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u46 Z671 46),Z4600,(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1817,(R Z5186 u127 127),Z1817,Z1817⟩,⟨Z2667,Z6242,Z2667,Z2667⟩,⟨Z3500,(R (R Z7530 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3826,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1092,(R (R Z4779 u78 78) u87 87),Z1092,Z1092⟩,⟨Z2033,(R (R Z5563 u93 93) u109 109),Z2033,Z2033⟩,⟨(R u53 Z2808 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z303,(R Z4035 u78 78),Z303,Z303⟩,⟨Z1325,(R Z4885 u78 78),Z1325,Z1325⟩,⟨Z2222,(R Z5817 u109 109),Z2222,Z2222⟩,⟨(R u57 Z2955 57),Z6941,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4298,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1541 96),(R (R Z5033 u79 79) u109 109),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2472,Z6058,Z2472,Z2472⟩,⟨Z3321,(R (R Z7292 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u96 Z803 96),(R Z4644 u109 109),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1857 68),(R (R Z5257 u87 87) u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2697,Z6306,Z2697,Z2697⟩,⟨Z3585,(R (R Z7651 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3874,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1124,(R (R Z4798 u78 78) u127 127),Z1124,Z1124⟩,⟨Z2066,Z5656,Z2066,Z2066⟩,⟨(R Z2881 u64 64),(R (R Z6709 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4076 u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1375 91),(R Z4901 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2247,Z5843,Z2247,Z2247⟩,⟨(R u57 Z3011 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4410 u93 93),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1689 65),(R Z5071 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6122,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3376,(R (R Z7382 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z899,Z4702,Z899,Z899⟩,⟨(R u117 Z1913 117),(R (R Z5332 u93 93) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2722 53),Z6374,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3641,(R (R Z7753 u64 64) u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R (R Z4745 u78 78) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1975 u110 110),(R (R Z5396 u109 109) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2747 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3978 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1221,(R Z4847 u78 78),Z1221,Z1221⟩,⟨(R u121 Z2125 121),Z5694,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),(R Z6803 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4170,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z4949 u79 79),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u106 Z2282 106),(R Z5872 u127 127),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3098,(R (R Z7117 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z658,Z4520,Z658,Z658⟩,⟨Z1787,Z5132,Z1787,Z1787⟩,⟨Z2623,Z6210,Z2623,Z2623⟩,⟨Z3445,(R Z7476 u47 47),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3783,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4764 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2018,(R Z5525 u93 93),Z2018,Z2018⟩,⟨(R u53 Z2763 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z258,(R Z4016 u78 78),Z258,Z258⟩,⟨Z1288,(R Z4873 u78 78),Z1288,Z1288⟩,⟨Z2193,(R Z5730 u109 109),Z2193,Z2193⟩,⟨(R u121 Z2940 121),Z6905,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4238 u87 87),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1506,(R (R Z5001 u79 79) u127 127),Z1506,Z1506⟩,⟨(R u46 (R Z2374 u42 42) 46),(R (R Z6026 u64 64) u128 128),(R u46 (R Z2374 u42 42) 46),(R u46 (R Z2374 u42 42) 46)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7214 u64 64) u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z710,Z4612,Z710,Z710⟩,⟨(R u4 Z1827 4),Z5190,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2675,Z6256,Z2675,Z2675⟩,⟨Z3527,(R (R Z7560 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3830,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1101,(R (R (R Z4783 u78 78) u87 87) u127 127),Z1101,Z1101⟩,⟨Z2040,(R Z5570 u93 93),Z2040,Z2040⟩,⟨(R u53 Z2818 53),Z6666,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4040 u78 78),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1334,(R Z4889 u78 78),Z1334,Z1334⟩,⟨Z2226,(R Z5824 u109 109),Z2226,Z2226⟩,⟨(R u121 Z2976 121),(R Z6956 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4310 u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z5041 u79 79) u127 127),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2489,(R Z6090 u47 47),Z2489,Z2489⟩,⟨Z3331,(R Z7304 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z814 1),Z4652,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1863 68),(R (R Z5286 u87 87) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2703,Z6322,Z2703,Z2703⟩,⟨Z3591,(R (R Z7681 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3879,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1128,(R (R (R Z4818 u78 78) u93 93) u109 109),Z1128,Z1128⟩,⟨Z2071,Z5677,Z2071,Z2071⟩,⟨Z2892,(R (R Z6730 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4092 u79 79) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R Z4905 u79 79),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2259,Z5855,Z2259,Z2259⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7053,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z609,(R (R Z4418 u93 93) u127 127),Z609,Z609⟩,⟨(R u65 Z1700 65),Z5081,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6146,Z2560,Z2560⟩,⟨Z3385,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z908,Z4716,Z908,Z908⟩,⟨Z1931,(R Z5337 u93 93),Z1931,Z1931⟩,⟨(R u53 Z2726 53),(R (R Z6398 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3647,(R (R Z7768 u64 64) u128 128),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z916,(R Z4730 u127 127),Z916,Z916⟩,⟨(R u46 Z1942 46),Z5356,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2735 53),Z6426,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3884,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1153 u31 31),(R (R Z4823 u78 78) u93 93),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2078,(R Z5683 u109 109),Z2078,Z2078⟩,⟨Z2904,Z6748,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z378 68),(R Z4115 u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1391 91),(R (R Z4920 u79 79) u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2269 106),Z5860,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3068,Z7068,Z3068,Z3068⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z4486,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R Z1736 u42 42),(R Z5087 u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2585,(R (R Z6168 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3413,(R (R Z7410 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4750 u78 78) u79 79) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1998 u47 47),Z5406,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2752 117),Z6506,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3988 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1228 96),(R Z4853 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2177 106),Z5699,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2929 57),(R Z6836 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z436,(R Z4186 u127 127),Z436,Z436⟩,⟨(R u96 Z1438 96),(R (R Z4972 u79 79) u93 93),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2321 u47 47),Z5970,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3103 u128 128),(R (R Z7162 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z663,Z4548,Z663,Z663⟩,⟨Z1802,(R Z5169 u109 109),Z1802,Z1802⟩,⟨Z2649,(R (R Z6229 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3472,(R (R Z7488 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3799,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4770 u78 78) u87 87) u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2025,(R Z5530 u93 93),Z2025,Z2025⟩,⟨(R u117 Z2784 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z277,(R Z4026 u78 78),Z277,Z277⟩,⟨Z1305,(R (R Z4878 u78 78) u109 109),Z1305,Z1305⟩,⟨(R Z2210 u47 47),Z5750,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2945 121),Z6920,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4266,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1517,(R Z5023 u79 79),Z1517,Z1517⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6038,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7256 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z765,(R Z4628 u109 109),Z765,Z765⟩,⟨(R u4 Z1836 4),(R (R Z5200 u87 87) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2683,(R Z6284 u47 47),Z2683,Z2683⟩,⟨Z3550,(R (R Z7596 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3858,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1113,(R (R Z4791 u78 78) u109 109),Z1113,Z1113⟩,⟨Z2055,(R Z5581 u93 93),Z2055,Z2055⟩,⟨(R u117 Z2833 117),Z6682,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4045 u78 78) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1339,(R Z4894 u78 78),Z1339,Z1339⟩,⟨Z2236,(R Z5832 u109 109),Z2236,Z2236⟩,⟨(R u121 Z2981 121),(R Z6998 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4392 u93 93) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1644 96),(R Z5048 u79 79),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6099 u64 64) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3353,Z7341,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z845 65),Z4676,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1885 53),(R (R Z5297 u87 87) u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2713,Z6342,Z2713,Z2713⟩,⟨Z3603,(R (R Z7717 u64 64) u128 128),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z941 u27 27),(R (R Z4735 u78 78) u79 79),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1962,Z5364,Z1962,Z1962⟩,⟨(R u117 Z2739 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3910,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1186,(R Z4840 u78 78),Z1186,Z1186⟩,⟨Z2082,Z5687,Z2082,Z2082⟩,⟨(R Z2909 u128 128),(R Z6776 u47 47),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4122 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z4935 u79 79) u87 87),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2273,(R Z5865 u127 127),Z2273,Z2273⟩,⟨(R Z3075 u64 64),(R Z7079 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),Z4496,(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R u106 Z1752 106),(R Z5109 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2602,Z6176,Z2602,Z2602⟩,⟨Z3420,Z7434,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z4756 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2007,Z5413,Z2007,Z2007⟩,⟨(R u53 Z2756 53),Z6526,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z225,(R (R Z3996 u78 78) u93 93),Z225,Z225⟩,⟨(R u57 Z1253 57),(R Z4857 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z5704 u127 127),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z2933 121),(R (R Z6868 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4210 u87 87),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1469 u31 31),(R (R (R Z4978 u79 79) u93 93) u127 127),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u46 Z2356 46),Z5986,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7176,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u46 Z668 46),Z4594,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1814,(R Z5177 u127 127),Z1814,Z1814⟩,⟨Z2662,Z6234,Z2662,Z2662⟩,⟨Z3493,(R Z7509 u47 47),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,(R (R (R Z4776 u78 78) u87 87) u109 109),Z1087,Z1087⟩,⟨Z2029,(R (R Z5560 u93 93) u109 109),Z2029,Z2029⟩,⟨(R u117 Z2788 117),(R Z6642 u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z291,(R Z4031 u78 78),Z291,Z291⟩,⟨Z1319,(R (R (R Z4882 u78 78) u109 109) u127 127),Z1319,Z1319⟩,⟨Z2219,(R Z5806 u127 127),Z2219,Z2219⟩,⟨(R u57 Z2950 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4290,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1521 u32 32),(R (R Z5030 u79 79) u109 109),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u46 Z2465 46),Z6046,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R Z7282 u64 64) u128 128),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨Z780,(R Z4636 u109 109),Z780,Z780⟩,⟨(R u68 Z1851 68),(R (R Z5231 u87 87) u93 93),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2694,Z6294,Z2694,Z2694⟩,⟨Z3581,(R (R Z7626 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3866,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1118,(R Z4795 u78 78),Z1118,Z1118⟩,⟨Z2059,(R (R Z5585 u93 93) u127 127),Z2059,Z2059⟩,⟨Z2859,(R (R (R Z6705 u47 47) u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z347 4),(R Z4058 u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u95 (R u91 Z1372 91) 95),(R Z4898 u78 78),(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,⟨Z2240,Z5839,Z2240,Z2240⟩,⟨(R u57 Z3001 57),Z7022,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4402 u93 93),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1659,(R Z5054 u79 79),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6110,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3372,(R (R Z7361 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z888,Z4688,Z888,Z888⟩,⟨(R u117 Z1903 117),(R (R Z5309 u87 87) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2717,Z6354,Z2717,Z2717⟩,⟨Z3635,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R (R Z4742 u78 78) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1972 u110 110),(R Z5393 u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2743 117),Z6474,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3958,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1207 u32 32),(R Z4844 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5691,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2916 57),Z6787,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4158 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z4944 u79 79) u109 109),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u106 Z2279 106),Z5869,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3087,Z7093,Z3087,Z3087⟩⟩,⟨⟨Z655,Z4506,Z655,Z655⟩,⟨Z1773,(R (R Z5114 u93 93) u127 127),Z1773,Z1773⟩,⟨Z2610,Z6190,Z2610,Z2610⟩,⟨Z3427,(R (R Z7452 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R Z4761 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2012,(R Z5417 u127 127),Z2012,Z2012⟩,⟨(R u53 Z2760 53),Z6546,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z250,(R Z4008 u78 78),Z250,Z250⟩,⟨(R u121 Z1271 121),(R Z4870 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u106 Z2188 106) u110 110),Z5722,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2937 121),(R (R Z6883 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4224 u87 87) u109 109),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1473 u31 31),(R Z4998 u79 79),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u46 Z2363 46),Z6010,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨Z3158,(R Z7199 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u46 Z672 46),Z4602,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1818,Z5187,Z1818,Z1818⟩,⟨Z2668,Z6246,Z2668,Z2668⟩,⟨Z3501,(R (R Z7545 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3827,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,(R (R Z4780 u78 78) u87 87),Z1093,Z1093⟩,⟨Z2035,(R (R Z5564 u93 93) u109 109),Z2035,Z2035⟩,⟨(R u53 Z2809 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z304,(R Z4036 u78 78),Z304,Z304⟩,⟨Z1326,(R Z4886 u78 78),Z1326,Z1326⟩,⟨Z2223,(R Z5820 u109 109),Z2223,Z2223⟩,⟨(R u121 Z2973 121),(R Z6943 u47 47),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4302,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1551 u78 78) u93 93),(R (R Z5034 u79 79) u109 109),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6074,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3323,Z7295,Z3323,Z3323⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4646 u109 109) u127 127),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1859 68),(R Z5266 u87 87),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2698,Z6310,Z2698,Z2698⟩,⟨Z3586,(R (R Z7666 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3875,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,(R (R Z4814 u78 78) u93 93),Z1125,Z1125⟩,⟨Z2067,Z5661,Z2067,Z2067⟩,⟨(R Z2883 u64 64),(R (R Z6710 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4080 u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1376 91),(R (R Z4902 u78 78) u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2248,Z5848,Z2248,Z2248⟩,⟨(R u57 Z3013 57),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z599,(R Z4412 u93 93),Z599,Z599⟩,⟨(R u65 Z1692 65),(R (R Z5072 u87 87) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6126,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3380,(R Z7385 u47 47),Z3380,Z3380⟩⟩,⟨⟨Z901,Z4704,Z901,Z901⟩,⟨Z1924,(R Z5333 u93 93),Z1924,Z1924⟩,⟨(R u53 Z2723 53),Z6378,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3642,(R (R Z7758 u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R (R Z4746 u78 78) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1976 u110 110),Z5399,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2748 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3980 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1222 96),(R (R Z4848 u78 78) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2164 106),Z5695,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2922 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4174,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z4950 u79 79),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u106 Z2284 106),Z5954,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3099 u128 128),(R (R Z7127 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u46 Z659 46),Z4528,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1788,Z5135,Z1788,Z1788⟩,⟨Z2634,Z6214,Z2634,Z2634⟩,⟨Z3462,(R (R Z7478 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3786,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R Z4765 u78 78),Z1023,Z1023⟩,⟨Z2020,(R Z5526 u93 93),Z2020,Z2020⟩,⟨(R u117 Z2780 117),(R (R Z6567 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z264,(R (R Z4018 u78 78) u109 109),Z264,Z264⟩,⟨Z1299,(R Z4874 u78 78),Z1299,Z1299⟩,⟨Z2198,Z5736,Z2198,Z2198⟩,⟨(R u121 Z2941 121),(R Z6914 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z515,(R Z4246 u87 87),Z515,Z515⟩,⟨Z1507,(R (R Z5004 u79 79) u109 109),Z1507,Z1507⟩,⟨Z2432,(R (R Z6028 u64 64) u128 128),Z2432,Z2432⟩,⟨(R Z3206 u128 128),(R (R Z7226 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z716,Z4614,Z716,Z716⟩,⟨(R u4 Z1828 4),(R Z5191 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2677,Z6266,Z2677,Z2677⟩,⟨Z3530,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3833,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1103,(R (R Z4785 u78 78) u93 93),Z1103,Z1103⟩,⟨Z2044,(R (R Z5571 u93 93) u127 127),Z2044,Z2044⟩,⟨(R u53 Z2819 53),(R (R Z6669 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z4041 u78 78),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1335,(R Z4890 u78 78),Z1335,Z1335⟩,⟨Z2228,(R Z5825 u109 109),Z2228,Z2228⟩,⟨(R u121 Z2977 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4374 u93 93),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5042 u79 79),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2498,(R Z6092 u47 47),Z2498,Z2498⟩,⟨Z3337,(R (R Z7306 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z823 1),Z4654,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1864 68),(R (R Z5288 u87 87) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2704,Z6326,Z2704,Z2704⟩,⟨Z3593,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3880,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1135,(R (R Z4819 u78 78) u93 93),Z1135,Z1135⟩,⟨Z2072,Z5678,Z2072,Z2072⟩,⟨Z2895,Z6733,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z371 68),(R Z4100 u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1381 91),(R (R Z4907 u79 79) u93 93),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2264 u42 42),(R Z5856 u127 127),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3039 121),Z7056,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z615,(R (R Z4420 u93 93) u127 127),Z615,Z615⟩,⟨Z1706,Z5082,Z1706,Z1706⟩,⟨Z2576,Z6150,Z2576,Z2576⟩,⟨Z3386,(R (R Z7397 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z911,(R Z4718 u127 127),Z911,Z911⟩,⟨(R u46 Z1935 46),(R Z5338 u93 93),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2728 53),(R (R Z6400 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3649,(R (R Z7807 u64 64) u128 128),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R (R Z7832 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z917,(R Z4732 u127 127),Z917,Z917⟩,⟨(R u46 Z1944 46),Z5359,(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u53 Z2736 53),Z6430,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3885,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1155 u31 31),(R (R Z4824 u78 78) u93 93),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2079,(R Z5684 u109 109),Z2079,Z2079⟩,⟨(R Z2906 u128 128),(R (R Z6763 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4116 u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1394,(R (R (R Z4929 u79 79) u87 87) u109 109),Z1394,Z1394⟩,⟨(R u106 Z2270 106),(R Z5861 u127 127),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3072,Z7070,Z3072,Z3072⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4490,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R Z1738 u42 42),(R Z5103 u93 93),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2598,Z6170,Z2598,Z2598⟩,⟨Z3415,(R (R Z7422 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R (R Z4751 u78 78) u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2001 u47 47),(R Z5407 u127 127),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2753,Z6510,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z3993 u78 78) u93 93),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1231 u87 87),(R Z4854 u78 78),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u106 Z2178 106),(R Z5701 u127 127),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2930 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z440,(R Z4190 u87 87),Z440,Z440⟩,⟨(R u96 Z1439 96),(R (R Z4975 u79 79) u93 93),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u46 Z2350 46),Z5974,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3104 u128 128),(R (R Z7166 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4552 u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1805,(R (R Z5171 u109 109) u127 127),Z1805,Z1805⟩,⟨Z2658,(R (R Z6230 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3475,Z7491,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3801,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4772 u78 78) u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2026,(R (R Z5531 u93 93) u127 127),Z2026,Z2026⟩,⟨(R u117 Z2785 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4027 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1310,(R (R Z4879 u78 78) u109 109),Z1310,Z1310⟩,⟨(R Z2212 u47 47),(R Z5752 u127 127),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2946,Z6922,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z535 91),Z4272,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1518,(R Z5026 u79 79),Z1518,Z1518⟩,⟨(R (R Z2452 u79 79) u127 127),Z6040,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7271 u64 64) u128 128),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z767,(R Z4630 u109 109),Z767,Z767⟩,⟨(R u4 Z1837 4),(R Z5201 u87 87),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2684,Z6286,Z2684,Z2684⟩,⟨Z3563,(R (R Z7611 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3859,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1114,(R Z4792 u78 78),Z1114,Z1114⟩,⟨Z2056,(R Z5582 u93 93),Z2056,Z2056⟩,⟨(R u117 Z2835 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4046 u78 78) u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1340,(R Z4895 u78 78),Z1340,Z1340⟩,⟨Z2237,(R Z5833 u109 109),Z2237,Z2237⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7000 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4396 u93 93),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1646 96),(R Z5049 u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2505 u128 128),(R (R Z6100 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3355,(R (R Z7342 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z864,Z4678,Z864,Z864⟩,⟨(R u53 Z1888 53),(R (R Z5302 u87 87) u127 127),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2714,(R (R Z6346 u64 64) u128 128),Z2714,Z2714⟩,⟨Z3613,(R Z7720 u47 47),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3719,(R (R Z7848 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u91 Z958 91),(R (R (R Z4737 u78 78) u79 79) u93 93),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1963,(R Z5365 u109 109),Z1963,Z1963⟩,⟨(R u117 Z2740 117),Z6450,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z175,Z3930,Z175,Z175⟩,⟨Z1192,(R (R Z4841 u78 78) u109 109),Z1192,Z1192⟩,⟨(R u57 Z2095 57),Z5688,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2910 u128 128),(R (R Z6778 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4124 u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1418 u27 27),(R (R (R Z4936 u79 79) u87 87) u127 127),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2274,Z5866,Z2274,Z2274⟩,⟨(R Z3077 u64 64),(R (R Z7081 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4498,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u106 Z1755 106),(R Z5111 u93 93),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2607,Z6178,Z2607,Z2607⟩,⟨Z3422,(R Z7441 u47 47),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z4757 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2008,(R Z5414 u127 127),Z2008,Z2008⟩,⟨(R u53 Z2757 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z228,(R Z4003 u78 78),Z228,Z228⟩,⟨(R u57 Z1254 57),(R (R Z4858 u78 78) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z5706 u127 127),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2934 121),(R (R Z6873 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4212 u87 87),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1470 u31 31),(R (R Z4994 u79 79) u109 109),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u46 Z2357 46),Z5990,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7185 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z669,Z4596,Z669,Z669⟩,⟨Z1815,Z5181,Z1815,Z1815⟩,⟨Z2665,Z6236,Z2665,Z2665⟩,⟨Z3495,(R (R Z7511 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3808,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R (R Z4777 u78 78) u87 87),Z1088,Z1088⟩,⟨Z2030,(R (R Z5561 u93 93) u109 109),Z2030,Z2030⟩,⟨(R u117 Z2789 117),(R Z6644 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z301,(R Z4032 u78 78),Z301,Z301⟩,⟨Z1320,(R Z4883 u78 78),Z1320,Z1320⟩,⟨Z2220,Z5812,Z2220,Z2220⟩,⟨(R u57 Z2951 57),Z6934,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4292,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1537 96),(R (R Z5031 u79 79) u109 109),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u46 Z2467 46),Z6050,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3317,(R (R Z7286 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z783 u32 32),(R Z4638 u109 109),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u68 Z1853 68),(R (R Z5233 u87 87) u93 93),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2695,Z6298,Z2695,Z2695⟩,⟨Z3582,(R (R Z7632 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3868,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1119,(R Z4796 u78 78),Z1119,Z1119⟩,⟨Z2060,(R (R Z5586 u93 93) u127 127),Z2060,Z2060⟩,⟨Z2878,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z351 4),(R Z4060 u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u95 (R u91 Z1373 91) 95),(R Z4899 u78 78),(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,⟨Z2241,Z5841,Z2241,Z2241⟩,⟨(R u57 Z3002 57),(R (R Z7026 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4406 u93 93),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u1 Z1663 1),(R (R Z5056 u79 79) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6114,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3373,(R Z7374 u47 47),Z3373,Z3373⟩⟩,⟨⟨Z895,(R Z4690 u127 127),Z895,Z895⟩,⟨(R u117 Z1907 117),(R Z5310 u87 87),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2718,Z6358,Z2718,Z2718⟩,⟨Z3637,(R (R Z7732 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4743 u78 78) u79 79) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1973,(R Z5394 u109 109),Z1973,Z1973⟩,⟨(R u117 Z2744 117),(R Z6482 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z3973 u78 78) u79 79),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1208 u32 32),(R Z4845 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5692 u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2918 57),(R Z6790 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4162,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1422 91),(R Z4946 u79 79),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u106 Z2280 106),(R Z5870 u127 127),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3092,(R (R Z7094 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u46 Z656 46),Z4508,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1776,(R Z5130 u109 109),Z1776,Z1776⟩,⟨Z2611,Z6194,Z2611,Z2611⟩,⟨Z3428,(R (R Z7467 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z35,Z3778,Z35,Z35⟩,⟨(R u68 Z1013 68),(R Z4762 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2013,(R Z5523 u93 93),Z2013,Z2013⟩,⟨(R u53 Z2761 53),Z6562,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z251,(R Z4013 u78 78),Z251,Z251⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4871 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2189,(R Z5725 u109 109),Z2189,Z2189⟩,⟨(R u121 Z2938 121),Z6885,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4226 u87 87),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1500,(R Z4999 u79 79),Z1500,Z1500⟩,⟨(R u46 Z2364 46),(R Z6018 u47 47),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u46 Z3178 46),(R (R Z7201 u64 64) u128 128),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z706,Z4604,Z706,Z706⟩,⟨(R u4 Z1822 4),Z5188,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2670,Z6250,Z2670,Z2670⟩,⟨Z3503,(R Z7554 u47 47),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3828,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R (R Z4781 u78 78) u87 87),Z1098,Z1098⟩,⟨Z2036,(R (R (R Z5565 u93 93) u109 109) u127 127),Z2036,Z2036⟩,⟨(R u53 Z2810 53),Z6654,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4038 u78 78),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1328,(R Z4887 u78 78),Z1328,Z1328⟩,⟨Z2224,(R Z5821 u109 109),Z2224,Z2224⟩,⟨(R u121 Z2974 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4306,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R (R Z5035 u79 79) u109 109) u127 127),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2485,Z6078,Z2485,Z2485⟩,⟨Z3325,Z7297,Z3325,Z3325⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4648 u109 109) u127 127),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1860 68),(R (R Z5277 u87 87) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2699,Z6312,Z2699,Z2699⟩,⟨Z3587,(R (R Z7672 u64 64) u128 128),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3876,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1126,(R (R Z4815 u78 78) u93 93),Z1126,Z1126⟩,⟨Z2068,(R Z5672 u109 109),Z2068,Z2068⟩,⟨(R Z2884 u64 64),(R (R Z6712 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4088 u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1377 91),(R (R Z4903 u78 78) u127 127),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2250,Z5850,Z2250,Z2250⟩,⟨(R u121 Z3027 121),(R (R Z7036 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z602,(R Z4414 u93 93),Z602,Z602⟩,⟨(R u65 Z1694 65),(R Z5074 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6130,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3382,(R (R Z7387 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z903,(R Z4706 u127 127),Z903,Z903⟩,⟨(R u46 Z1926 46),(R Z5334 u93 93),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 Z2724 53),Z6382,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3644,(R (R Z7762 u64 64) u128 128),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R (R Z4747 u78 78) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1977,Z5401,Z1977,Z1977⟩,⟨(R u117 Z2749 117),(R (R Z6491 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3982 u78 78) u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1223 96),(R Z4850 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2166 106),Z5696,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2926 57),(R (R Z6817 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4178,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1431 96),(R (R Z4951 u79 79) u127 127),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2285,Z5958,Z2285,Z2285⟩,⟨(R Z3100 u128 128),(R (R Z7136 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z660,Z4534,Z660,Z660⟩,⟨Z1789,(R Z5137 u127 127),Z1789,Z1789⟩,⟨Z2635,(R Z6222 u47 47),Z2635,Z2635⟩,⟨Z3469,(R Z7480 u47 47),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3787,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4766 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2021,(R Z5527 u93 93),Z2021,Z2021⟩,⟨(R u117 Z2781 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z270,(R (R Z4020 u78 78) u109 109),Z270,Z270⟩,⟨Z1300,(R (R Z4875 u78 78) u127 127),Z1300,Z1300⟩,⟨Z2199,(R Z5742 u127 127),Z2199,Z2199⟩,⟨(R u121 Z2942 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4248 u87 87),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1508,(R Z5008 u79 79),Z1508,Z1508⟩,⟨(R (R Z2448 u109 109) u127 127),Z6030,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7237 u64 64) u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R (R Z729 u31 31) u47 47),Z4616,(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨(R u4 Z1831 4),(R Z5192 u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2678,Z6270,Z2678,Z2678⟩,⟨Z3531,(R (R Z7566 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3837,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1105,(R Z4787 u78 78),Z1105,Z1105⟩,⟨Z2047,(R Z5575 u93 93),Z2047,Z2047⟩,⟨(R u53 Z2820 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z334,(R Z4042 u78 78),Z334,Z334⟩,⟨Z1336,(R Z4891 u78 78),Z1336,Z1336⟩,⟨Z2232,(R Z5826 u109 109),Z2232,Z2232⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z6970 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4376 u93 93),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5044 u79 79),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6094,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3341,(R (R Z7319 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z825 1),Z4656,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,(R (R Z5290 u87 87) u109 109),Z1871,Z1871⟩,⟨Z2705,Z6330,Z2705,Z2705⟩,⟨Z3594,(R (R Z7687 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1141,(R (R Z4820 u78 78) u93 93),Z1141,Z1141⟩,⟨Z2073,(R Z5679 u127 127),Z2073,Z2073⟩,⟨Z2897,Z6736,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z372 68),(R Z4104 u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z4909 u79 79),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨(R Z2266 u42 42),Z5857,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7058,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z618,Z4478,Z618,Z618⟩,⟨Z1712,Z5084,Z1712,Z1712⟩,⟨Z2581,(R Z6158 u47 47),Z2581,Z2581⟩,⟨Z3388,Z7400,Z3388,Z3388⟩⟩,⟨⟨Z913,Z4722,Z913,Z913⟩,⟨Z1937,(R (R Z5339 u93 93) u127 127),Z1937,Z1937⟩,⟨(R u53 Z2729 53),Z6402,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3651,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3692,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R Z938 u27 27),(R (R Z4733 u78 78) u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1951,Z5360,Z1951,Z1951⟩,⟨(R u117 Z2737 117),Z6442,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3886,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1182,(R (R (R Z4825 u78 78) u93 93) u127 127),Z1182,Z1182⟩,⟨Z2080,(R Z5685 u109 109),Z2080,Z2080⟩,⟨(R Z2907 u128 128),Z6766,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z387,(R (R Z4118 u79 79) u127 127),Z387,Z387⟩,⟨Z1409,(R (R Z4933 u79 79) u87 87),Z1409,Z1409⟩,⟨(R u106 Z2271 106),(R Z5862 u127 127),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3073 u64 64),Z7071,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),Z4492,(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R u106 Z1743 106),(R (R Z5107 u93 93) u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2599,Z6172,Z2599,Z2599⟩,⟨Z3417,Z7428,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z4752 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2003 u47 47),(R Z5411 u127 127),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2754 53),Z6514,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z3994 u78 78) u93 93),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1235,(R Z4855 u78 78),Z1235,Z1235⟩,⟨(R u106 Z2182 106),Z5702,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2931 121),(R (R Z6847 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z461,(R (R Z4198 u87 87) u93 93),Z461,Z461⟩,⟨Z1453,(R (R Z4976 u79 79) u93 93),Z1453,Z1453⟩,⟨(R u46 Z2351 46),Z5978,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3105,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z666,(R Z4590 u109 109),Z666,Z666⟩,⟨Z1808,Z5174,Z1808,Z1808⟩,⟨Z2660,(R (R Z6231 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3489,(R (R Z7500 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3803,Z88,Z88⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z4773 u78 78) u87 87),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2027,(R (R Z5534 u93 93) u109 109),Z2027,Z2027⟩,⟨(R u117 Z2786 117),Z6630,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4028 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1313,(R (R Z4880 u78 78) u109 109),Z1313,Z1313⟩,⟨(R Z2215 u47 47),(R Z5789 u109 109),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2947 57),(R Z6929 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4282 u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1519,(R Z5027 u79 79),Z1519,Z1519⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6042,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7275 u47 47),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z771,(R Z4632 u109 109),Z771,Z771⟩,⟨(R u4 Z1838 4),(R Z5206 u87 87),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2691,(R (R Z6290 u64 64) u128 128),Z2691,Z2691⟩,⟨Z3568,(R (R Z7617 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3860,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1115,(R Z4793 u78 78),Z1115,Z1115⟩,⟨Z2057,(R (R Z5583 u93 93) u127 127),Z2057,Z2057⟩,⟨(R u117 Z2844 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4047 u78 78) u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u95 (R u91 Z1368 91) 95),(R Z4896 u78 78),(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,⟨Z2238,(R (R Z5834 u109 109) u127 127),Z2238,Z2238⟩,⟨Z2999,(R (R Z7015 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z583 68),(R Z4398 u93 93),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1649 96),(R Z5052 u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6102,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3357,(R (R Z7352 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z882,Z4682,Z882,Z882⟩,⟨(R u53 Z1891 53),(R Z5305 u87 87),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2715,(R (R Z6348 u64 64) u128 128),Z2715,Z2715⟩,⟨Z3620,(R (R Z7722 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3721,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R Z966 u87 87),(R (R Z4739 u78 78) u79 79),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1966,Z5368,Z1966,Z1966⟩,⟨(R u117 Z2741 117),Z6466,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3950,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1195,(R Z4842 u78 78),Z1195,Z1195⟩,⟨(R u57 Z2100 57),Z5689,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2911 u128 128),Z6781,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u1 Z404 1),Z4126,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z4938 u79 79) u93 93),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2275,(R Z5867 u127 127),Z2275,Z2275⟩,⟨(R Z3078 u64 64),Z7087,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z653,Z4502,Z653,Z653⟩,⟨Z1761,(R Z5112 u93 93),Z1761,Z1761⟩,⟨Z2608,Z6182,Z2608,Z2608⟩,⟨Z3424,(R (R Z7443 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z4759 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2010,Z5415,Z2010,Z2010⟩,⟨(R u53 Z2758 53),(R (R Z6532 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z248,(R Z4004 u78 78),Z248,Z248⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4868 u78 78) u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2186 106),Z5719,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2935 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4220 u87 87),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1471 u31 31),(R Z4995 u79 79),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u46 Z2358 46),Z6002,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7187 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u46 Z670 46),Z4598,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1816,(R Z5182 u127 127),Z1816,Z1816⟩,⟨Z2666,Z6238,Z2666,Z2666⟩,⟨Z3498,(R (R Z7521 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,(R (R Z4778 u78 78) u87 87),Z1090,Z1090⟩,⟨Z2031,(R (R Z5562 u93 93) u109 109),Z2031,Z2031⟩,⟨(R u53 Z2807 53),Z6646,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z302,(R Z4034 u78 78),Z302,Z302⟩,⟨Z1322,(R Z4884 u78 78),Z1322,Z1322⟩,⟨Z2221,(R Z5813 u127 127),Z2221,Z2221⟩,⟨(R u57 Z2953 57),Z6940,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4296,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1539 96),(R (R Z5032 u79 79) u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u46 Z2469 46),Z6054,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3319,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R Z784 u32 32),(R Z4640 u109 109),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1854 68),(R Z5249 u87 87),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2696,Z6302,Z2696,Z2696⟩,⟨Z3583,(R (R Z7642 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3873,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1123,(R Z4797 u78 78),Z1123,Z1123⟩,⟨Z2064,(R Z5655 u109 109),Z2064,Z2064⟩,⟨(R Z2880 u64 64),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4068 u79 79) u93 93),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u95 (R u91 Z1374 91) 95),(R (R Z4900 u78 78) u127 127),(R u95 (R u91 Z1374 91) 95),(R u95 (R u91 Z1374 91) 95)⟩,⟨Z2242,(R Z5842 u127 127),Z2242,Z2242⟩,⟨(R u57 Z3010 57),(R Z7028 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4408 u93 93),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1674 1),(R (R Z5065 u87 87) u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6118,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3375,(R (R Z7376 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z897,Z4698,Z897,Z897⟩,⟨(R u117 Z1909 117),(R (R Z5312 u87 87) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2721 53),Z6362,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3639,(R (R Z7747 u64 64) u128 128),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R (R Z4744 u78 78) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1974 u110 110),(R Z5395 u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2745 117),Z6486,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z3976 u78 78) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1219 96),(R Z4846 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2123 121),Z5693,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),(R (R Z6792 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4166,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1424 91),(R Z4948 u79 79),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u106 Z2281 106),(R Z5871 u127 127),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3093,(R (R Z7106 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z657,(R Z4510 u127 127),Z657,Z657⟩,⟨Z1782,Z5131,Z1782,Z1782⟩,⟨Z2613,Z6206,Z2613,Z2613⟩,⟨Z3430,(R (R Z7473 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3780,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4763 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2014,(R (R Z5524 u93 93) u109 109),Z2014,Z2014⟩,⟨(R u53 Z2762 53),(R (R Z6565 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z254,(R Z4015 u78 78),Z254,Z254⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4872 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2191,(R Z5729 u109 109),Z2191,Z2191⟩,⟨(R u121 Z2939 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z493,(R Z4230 u87 87),Z493,Z493⟩,⟨Z1505,(R Z5000 u79 79),Z1505,Z1505⟩,⟨(R u46 Z2368 46),Z6022,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R Z3180 u64 64),(R Z7212 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z707,Z4610,Z707,Z707⟩,⟨(R u4 Z1825 4),(R Z5189 u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2671,Z6254,Z2671,Z2671⟩,⟨Z3505,(R (R Z7556 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3829,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,(R (R Z4782 u78 78) u87 87),Z1100,Z1100⟩,⟨Z2038,(R Z5566 u93 93),Z2038,Z2038⟩,⟨(R u53 Z2817 53),(R Z6662 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4039 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1331,(R (R Z4888 u78 78) u127 127),Z1331,Z1331⟩,⟨Z2225,(R (R Z5822 u109 109) u127 127),Z2225,Z2225⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6949,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4308,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z5040 u79 79),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2487,Z6082,Z2487,Z2487⟩,⟨Z3327,Z7299,Z3327,Z3327⟩⟩,⟨⟨Z811,Z4650,Z811,Z811⟩,⟨(R u68 Z1862 68),(R Z5283 u87 87),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2700,Z6318,Z2700,Z2700⟩,⟨Z3589,(R (R Z7677 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3877,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1127,(R (R Z4817 u78 78) u93 93),Z1127,Z1127⟩,⟨Z2070,Z5673,Z2070,Z2070⟩,⟨Z2891,Z6715,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4089 u79 79) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u95 (R u91 Z1378 91) 95),(R (R Z4904 u79 79) u87 87),(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨Z2252,(R Z5852 u127 127),Z2252,Z2252⟩,⟨(R u121 Z3028 121),(R (R Z7052 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z603,(R Z4416 u93 93),Z603,Z603⟩,⟨(R u65 Z1698 65),(R Z5080 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6142,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3384,(R (R Z7391 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z905,Z4714,Z905,Z905⟩,⟨(R u46 Z1929 46),(R Z5336 u93 93),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u53 Z2725 53),Z6394,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3645,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R (R Z4748 u78 78) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1978,Z5404,Z1978,Z1978⟩,⟨(R u117 Z2750 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z3984 u78 78) u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1224,(R (R Z4851 u78 78) u109 109),Z1224,Z1224⟩,⟨(R u106 Z2171 106),(R Z5697 u127 127),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2927 57),Z6823,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4182,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1432 96),(R (R Z4970 u79 79) u93 93),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2287,Z5962,Z2287,Z2287⟩,⟨(R Z3101 u128 128),(R (R Z7151 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u46 Z661 46),Z4540,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1790,(R Z5166 u109 109),Z1790,Z1790⟩,⟨Z2645,(R Z6224 u47 47),Z2645,Z2645⟩,⟨Z3470,(R (R Z7482 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3789,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4767 u78 78) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2023,(R Z5528 u93 93),Z2023,Z2023⟩,⟨(R u117 Z2782 117),Z6606,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4024 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1302,(R (R Z4876 u78 78) u109 109),Z1302,Z1302⟩,⟨Z2204,Z5748,Z2204,Z2204⟩,⟨(R u121 Z2943 121),Z6917,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4250 u87 87) u127 127),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1509,(R Z5010 u79 79),Z1509,Z1509⟩,⟨(R (R Z2449 u79 79) u109 109),Z6034,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7247 u64 64) u128 128),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z758,(R Z4622 u109 109),Z758,Z758⟩,⟨(R u4 Z1833 4),(R (R Z5194 u87 87) u93 93),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2679,Z6274,Z2679,Z2679⟩,⟨Z3534,(R (R Z7577 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3839,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1108,(R Z4788 u78 78),Z1108,Z1108⟩,⟨Z2052,(R (R Z5576 u93 93) u127 127),Z2052,Z2052⟩,⟨(R u53 Z2821 53),(R (R Z6672 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4043 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1337,(R Z4892 u78 78),Z1337,Z1337⟩,⟨Z2233,(R (R Z5827 u109 109) u127 127),Z2233,Z2233⟩,⟨(R u121 Z2979 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4380 u93 93),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5045 u79 79),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R Z2502 u110 110),(R (R Z6097 u64 64) u128 128),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3351,Z7330,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z840 65),(R Z4670 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1874 53),(R (R (R Z5291 u87 87) u109 109) u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2709,(R Z6338 u47 47),Z2709,Z2709⟩,⟨Z3595,(R (R Z7696 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3882,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1148,(R (R Z4821 u78 78) u93 93),Z1148,Z1148⟩,⟨Z2076,(R Z5680 u109 109),Z2076,Z2076⟩,⟨Z2898,(R Z6745 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z373 68),(R Z4108 u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u95 (R u91 Z1385 91) 95),(R (R Z4913 u79 79) u109 109),(R u95 (R u91 Z1385 91) 95),(R u95 (R u91 Z1385 91) 95)⟩,⟨Z2267,Z5858,Z2267,Z2267⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7065 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z619,(R Z4482 u109 109),Z619,Z619⟩,⟨(R Z1734 u42 42),Z5085,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2582,Z6162,Z2582,Z2582⟩,⟨Z3390,Z7401,Z3390,Z3390⟩⟩,⟨⟨Z914,Z4724,Z914,Z914⟩,⟨(R u46 Z1938 46),Z5354,(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨(R u53 Z2731 53),Z6406,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3684,(R (R Z7817 u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33316 ok33316)
