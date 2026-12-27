import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s22628 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117659824472116) (lf 90117) (lf 90117)) (node (lf 103365704237220) (lf 1022420481854636088) (lf 103365704237220) (lf 103365704237220)) (node (lf 1558312547387064346) (lf 1153022671488221232) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3211569)) (node (node (lf 1646745) (lf 131955220676686) (lf 1646745) (lf 1646745)) (node (lf 103916265447589) (lf 140751984590860) (lf 103916265447589) (lf 103916265447589)) (lf 8855486620552901755048) (lf 3359083)) (node (node (lf 1253401) (lf 117654187360342) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 999887088138846228) (lf 1564735) (lf 1564735)) (lf 1859795) (lf 1026919680147488820)) (node (node (lf 125906229502117) (lf 1022435872735952918) (lf 125906229502117) (lf 125906229502117)) (node (lf 1974479) (lf 1153024869035114522) (lf 1974479) (lf 1974479)) (lf 1711436586065756268) (lf 1117010364392734806))) (node (node (node (lf 1204359) (lf 9371981916323250487348) (lf 1204359) (lf 1204359)) (node (lf 105015105904783) (lf 140754334220348) (lf 105015105904783) (lf 105015105904783)) (node (lf 811043) (lf 999917876880801848) (lf 811043) (lf 811043)) (lf 3506491)) (node (node (lf 81605370723237347941498886) (lf 126458199326806) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93696104730989123407855638) (lf 5903651735997144842254) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2056363) (lf 3449251)) (node (node (lf 12416393365) (lf 124804636262412) (lf 12416393365) (lf 12416393365)) (node (lf 17047216302) (lf 693636810550755350) (lf 17047216302) (lf 17047216302)) (lf 16712114357) (lf 13825515598)) (node (node (lf 1035923583015338118) (lf 140752723329050) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734814781461) (lf 7010591498306157215776) (lf 46734814781461) (lf 46734814781461)) (lf 1153061709118619838) (lf 1080990363466727526))) (node (node (node (lf 1105927) (lf 125351037141046) (lf 1105927) (lf 1105927)) (node (lf 132503030849705) (lf 140754334302278) (lf 132503030849705) (lf 132503030849705)) (node (lf 1892455) (lf 8560262136579375169606) (lf 1892455) (lf 1892455)) (lf 3457359)) (node (node (lf 11879587985) (lf 1015904) (lf 11879587985) (lf 11879587985)) (node (lf 1116994424494424216) (lf 7010501416418004992014) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 7449731119) (lf 3506559)) (node (node (lf 12684894357) (lf 1022399588314824718) (lf 12684894357) (lf 12684894357)) (node (lf 118211393151171) (lf 1153012774138593302) (lf 118211393151171) (lf 118211393151171)) (lf 17114783975) (lf 16644087928)) (node (node (lf 11879653541) (lf 1022408385884373028) (lf 11879653541) (lf 11879653541)) (node (lf 122610110881991) (lf 6789149506826970382372) (lf 122610110881991) (lf 122610110881991)) (lf 3293449) (lf 11543511084))) (node (node (node (lf 598041) (lf 12482986042) (lf 598041) (lf 598041)) (node (lf 12148170915) (lf 81368424022028) (lf 12148170915) (lf 12148170915)) (lf 62129454243881) (lf 3318163)) (node (node (lf 1220629) (lf 17046683772) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 999903580410855438) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 811091) (lf 810743599498428462)) (node (node (lf 6509830169) (lf 1022425976996937748) (lf 6509830169) (lf 6509830169)) (node (lf 14564270279) (lf 140752387751958) (lf 14564270279) (lf 14564270279)) (lf 141303956185273) (lf 117656804573268)) (node (node (lf 11745452171) (lf 124805710381094) (lf 11745452171) (lf 11745452171)) (node (lf 66526963769431) (lf 999895885439959078) (lf 66526963769431) (lf 66526963769431)) (lf 3326231) (lf 117659421818926)))) (node (node (node (node (lf 548871) (lf 126455917625396) (lf 548871) (lf 548871)) (node (lf 26941189316623) (lf 972878681226281016) (lf 26941189316623) (lf 26941189316623)) (node (lf 140202699579599) (lf 1153024870511509552) (lf 140202699579599) (lf 140202699579599)) (lf 3424565)) (node (node (lf 1006739467) (lf 14362001492) (lf 1006739467) (lf 1006739467)) (node (lf 6936804533563976614036) (lf 7010429358823966933006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 909421) (lf 3408241)) (node (node (lf 5972893719) (lf 131948912312410) (lf 5972893719) (lf 5972893719)) (node (lf 4228341807) (lf 7010510426915794632724) (lf 4228341807) (lf 4228341807)) (lf 2007157) (lf 1144013270459334708)) (node (node (lf 8412526040113556504708) (lf 140754333909014) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1974473) (lf 1044957169676255258) (lf 1974473) (lf 1974473)) (lf 14020088513050675347516) (lf 131950321729626))) (node (node (node (lf 1335435) (lf 13825065014) (lf 1335435) (lf 1335435)) (node (lf 855780697969082510) (lf 140752723623998) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1859747) (lf 999917877149237308) (lf 1859747) (lf 1859747)) (lf 3350935)) (node (node (lf 927837190414786694) (lf 139652339056726) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 31339772813353) (lf 693632412504244238) (lf 31339772813353) (lf 31339772813353)) (lf 8389501029) (lf 3375485)) (node (node (lf 14564139161) (lf 124805710135308) (lf 14564139161) (lf 14564139161)) (node (lf 55531042021443) (lf 6789122477532624715798) (lf 55531042021443) (lf 55531042021443)) (lf 8121147495) (lf 14362386518)) (node (node (lf 3825541159) (lf 1022413883174158368) (lf 3825541159) (lf 3825541159)) (node (lf 12544308436063486623764) (lf 999902482107170848) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17249059064) (lf 131950321827952))) (node (node (node (lf 581639) (lf 117656066375734) (lf 581639) (lf 581639)) (node (lf 797232803100295312) (lf 140752723837016) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 108203214782563297027211302) (lf 140752388292696) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424599)) (node (node (lf 1543675923) (lf 136354743648356) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665770) (lf 999890386271125518) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1657386792662171696) (lf 136348502523909)) (node (node (lf 103364831690900) (lf 124804099768334) (lf 103364831690900) (lf 103364831690900)) (node (lf 7896134315035445444742) (lf 1153018271696814102) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 66527500640313) (lf 17046683653)) (node (node (lf 15637815465) (lf 124805576163364) (lf 15637815465) (lf 15637815465)) (node (lf 122609976631447) (lf 6936768495413189017636) (lf 122609976631447) (lf 122609976631447)) (lf 3244301) (lf 136350985551916))) (node (node (node (lf 1187975) (lf 131953878499386) (lf 1187975) (lf 1187975)) (node (lf 837768498751226002) (lf 122056528363532) (lf 837768498751226002) (lf 837768498751226002)) (lf 108807751488355205487591464) (lf 3514795)) (node (node (lf 10182981059645284720644) (lf 1117010363385823316) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9224227823600260169882) (lf 999917874062229518) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2023669) (lf 963865986829303854)) (node (node (lf 2617548835) (lf 140752723279892) (lf 2617548835) (lf 2617548835)) (node (lf 15638143177) (lf 6789122479731647971354) (lf 15638143177) (lf 15638143177)) (lf 9445854497302812360888) (lf 125353386082388)) (node (node (lf 1417261) (lf 1044959919260631078) (lf 1417261) (lf 1417261)) (node (lf 66526963769417) (lf 828753595465138214) (lf 66526963769417) (lf 66526963769417)) (lf 3277089) (lf 126455514972206)))) (node (node (node (node (lf 286739) (lf 139650057355316) (lf 286739) (lf 286739)) (node (lf 91277957943849737030778894) (lf 140754334187576) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 17047478478) (lf 1153030368069730352) (lf 17047478478) (lf 17047478478)) (lf 3178809)) (node (node (lf 11476885643) (lf 15435874388) (lf 11476885643) (lf 11476885643)) (node (lf 9002857884217955877012) (lf 6124994650483552600078) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 909411) (lf 3359091)) (node (node (lf 3825475609) (lf 1117018060235931748) (lf 3825475609) (lf 3825475609)) (node (lf 69823216672815) (lf 1153018271562596372) (lf 69823216672815) (lf 69823216672815)) (lf 8121131061) (lf 125353251864630)) (node (node (lf 88858040197222780681601030) (lf 1022420479841370138) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5839167571) (lf 7010501426313609642016) (lf 5839167571) (lf 5839167571)) (lf 1720444884832141374) (lf 126452897726560))) (node (node (node (lf 1597603) (lf 786486) (lf 1597603) (lf 1597603)) (node (lf 62125695688745) (lf 15235530820) (lf 62125695688745) (lf 62125695688745)) (node (lf 107598678076773038304280612) (lf 999917877283455038) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342661)) (node (node (lf 2214731791) (lf 16107044954) (lf 2214731791) (lf 2214731791)) (node (lf 11511025036863824265240) (lf 6125039686479826386958) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 8523751535) (lf 3473789)) (node (node (lf 12550627475) (lf 124807320944652) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115941660810297348) (lf 999887088273063958) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8523800663) (lf 1089632)) (node (node (lf 7046766629) (lf 124805307727904) (lf 7046766629) (lf 7046766629)) (node (lf 48934106488855) (lf 891800691847757856) (lf 48934106488855) (lf 48934106488855)) (lf 3227907) (lf 98967589650476))) (node (node (node (lf 1630343) (lf 1117019159478976566) (lf 1630343) (lf 1630343)) (node (lf 1080961229026295952) (lf 17181925598) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1108013067185963174) (lf 3227993)) (node (node (lf 1812127763) (lf 136354877866086) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124557991190806554) (lf 7010555459613533536270) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 17248952497) (lf 11543085061)) (node (node (lf 2214780943) (lf 1022399588717477908) (lf 2214780943) (lf 2214780943)) (node (lf 1646665) (lf 1153022669743390742) (lf 1646665) (lf 1646665)) (lf 141303956299993) (lf 113258758045774)) (node (node (lf 3154485291) (lf 1044959919126413348) (lf 3154485291) (lf 3154485291)) (node (lf 8191327264458147414166) (lf 1153018272636338212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162383) (lf 9150620983040286703660))) (node (node (node (lf 1187973) (lf 102262903570490) (lf 1187973) (lf 1187973)) (node (lf 31339638464533) (lf 140748494503948) (lf 31339638464533) (lf 31339638464533)) (lf 136905372803303) (lf 3457381)) (node (node (lf 1237015) (lf 1117018059967332436) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 1153049057485979662) (lf 68723570860077) (lf 68723570860077)) (lf 2007219) (lf 98965106638900)) (node (node (lf 11476983971) (lf 1022407285433204758) (lf 11476983971) (lf 11476983971)) (node (lf 1504262753983479822) (lf 1153009475872096282) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 9445854496202495295672) (lf 136348502523988)) (node (node (lf 33538124849165) (lf 1022420481317765168) (lf 33538124849165) (lf 33538124849165)) (node (lf 136903762043033) (lf 855775193229410342) (lf 136903762043033) (lf 136903762043033)) (lf 3309861) (lf 139649654702126)))) (node (node (node (node (lf 1204357) (lf 9150611980239078457396) (lf 1204357) (lf 1204357)) (node (lf 97318524477583) (lf 1022435875286089788) (lf 97318524477583) (lf 97318524477583)) (node (lf 23623114784) (lf 1153024871048380472) (lf 23623114784) (lf 23623114784)) (lf 3359035)) (node (node (lf 1206988890263601156) (lf 17046683732) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 34638441930775) (lf 675618013994729486) (lf 34638441930775) (lf 34638441930775)) (lf 811051) (lf 3252619)) (node (node (lf 10805780631) (lf 124807187226684) (lf 10805780631) (lf 10805780631)) (node (lf 12819316910) (lf 5903651740395191353366) (lf 12819316910) (lf 12819316910)) (lf 7852564565) (lf 12483354682)) (node (node (lf 783718705347707014) (lf 1022435873004388378) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14430134419) (lf 7010555469509138186272) (lf 14430134419) (lf 14430134419)) (lf 141304358953151) (lf 1035953267681312868))) (node (node (node (lf 303109) (lf 16643981366) (lf 303109) (lf 303109)) (node (lf 11216124826914660876304) (lf 1022435875957178438) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1099005867797004452) (lf 140750776483908) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3293511)) (node (node (lf 3288604689) (lf 15301640288) (lf 3288604689) (lf 3288604689)) (node (lf 136901614280857) (lf 720654010268516366) (lf 136901614280857) (lf 136901614280857)) (lf 7449927759) (lf 3383707)) (node (node (lf 12684894363) (lf 15235530764) (lf 12684894363) (lf 12684894363)) (node (lf 98530627489893313900199942) (lf 7010501420816051503126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7986667575) (lf 15436128358)) (node (node (lf 11342766245) (lf 138003608764448) (lf 11342766245) (lf 11342766245)) (node (lf 12618104419007622332438) (lf 1153040262600785952) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178761) (lf 113261241024556))) (node (node (node (lf 204817) (lf 136347764326454) (lf 204817) (lf 204817)) (node (lf 3959857203) (lf 720654007852449804) (lf 3959857203) (lf 3959857203)) (lf 62129454243941) (lf 3440987)) (node (node (lf 14161207443) (lf 16107143280) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276715) (lf 999900281875922958) (lf 105015911276715) (lf 105015911276715)) (lf 958547) (lf 927836090164428844)) (node (node (lf 4228079639) (lf 1022413882368851988) (lf 4228079639) (lf 4228079639)) (node (lf 5973286981) (lf 1153030366324899862) (lf 5973286981) (lf 5973286981)) (lf 141303956283577) (lf 1026933973798649934)) (node (node (lf 11611234467) (lf 1022418281623388198) (lf 11611234467) (lf 11611234467)) (node (lf 9076798001593970114710) (lf 1153024869706203172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277077) (lf 11677384750))) (node (node (node (lf 1253521) (lf 13825114190) (lf 1253521) (lf 1253521)) (node (lf 93091568025196665124454420) (lf 140749299908620) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 136905372803273) (lf 3506535)) (node (node (lf 83573018345606) (lf 1144040757645852756) (lf 83573018345606) (lf 83573018345606)) (node (lf 12685107381) (lf 6051252713483388846100) (lf 12685107381) (lf 12685107381)) (lf 2023603) (lf 98961684070407)) (node (node (lf 88255274378863047984037892) (lf 1022420479572934678) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14966972559) (lf 7010555466210603302938) (lf 14966972559) (lf 14966972559)) (lf 1007707) (lf 117656804655190)) (node (node (lf 103915728511141) (lf 124809469362224) (lf 103915728511141) (lf 103915728511141)) (node (lf 1117012018962432152) (lf 1153040263003439142) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3522861) (lf 1116991671687888948))))) (node (node (node (node (node (lf 90119) (lf 12080332852) (lf 90119) (lf 90119)) (node (lf 103365905588388) (lf 101161714090040) (lf 103365905588388) (lf 103365905588388)) (node (lf 1558312547386998810) (lf 7010609521500759752752) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3244337)) (node (node (lf 1646761) (lf 136353267253326) (lf 1646761) (lf 1646761)) (node (lf 103916265447573) (lf 17181687820) (lf 103916265447573) (lf 103916265447573)) (lf 9150634525732254580904) (lf 3391851)) (node (node (lf 1677910037) (lf 8486529212276024311894) (lf 1677910037) (lf 1677910037)) (node (lf 34638576148527) (lf 6493992585651732906004) (lf 34638576148527) (lf 34638576148527)) (lf 1859763) (lf 1035926879402246196)) (node (node (lf 6641602578041397330052) (lf 124809469149206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695889) (lf 999903581216161818) (lf 1695889) (lf 1695889)) (lf 14020088513050675347516) (lf 117656804884566))) (node (node (node (lf 1335431) (lf 9150666023434607001652) (lf 1335431) (lf 1335431)) (node (lf 105015105872015) (lf 124807320993854) (lf 105015105872015) (lf 105015105872015)) (node (lf 1876195) (lf 140752388030520) (lf 1876195) (lf 1876195)) (lf 3522875)) (node (node (lf 113811198697611) (lf 131955757547606) (lf 113811198697611) (lf 113811198697611)) (node (lf 93696104703966975552176150) (lf 6493947546356924235790) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 16779067562) (lf 3506553)) (node (node (lf 14563877013) (lf 124804904730636) (lf 14563877013) (lf 14563877013)) (node (lf 4765294659) (lf 999883789738131478) (lf 4765294659) (lf 4765294659)) (lf 16443547829) (lf 13825531982)) (node (node (lf 1384489) (lf 140754333941786) (lf 1384489) (lf 1384489)) (node (lf 64327403610181) (lf 7969822190140798730272) (lf 64327403610181) (lf 64327403610181)) (lf 1153061709118423230) (lf 126452763689062))) (node (node (node (lf 122887) (lf 126450682986550) (lf 122887) (lf 122887)) (node (lf 132503030849681) (lf 124809469689944) (lf 132503030849681) (lf 132503030849681)) (node (lf 57731273252903) (lf 1153040265150922822) (lf 57731273252903) (lf 57731273252903)) (lf 3490127)) (node (node (lf 1319057) (lf 17046683744) (lf 1319057) (lf 1319057)) (node (lf 136351858360472) (lf 1153011674090078222) (lf 136351858360472) (lf 136351858360472)) (lf 1974385) (lf 3539327)) (node (node (lf 1319061) (lf 1022401787338113038) (lf 1319061) (lf 1319061)) (node (lf 127007486173379) (lf 6789194535126662774806) (lf 127007486173379) (lf 127007486173379)) (lf 17114783959) (lf 16644104312)) (node (node (lf 12416524453) (lf 1022413883442593828) (lf 12416524453) (lf 12416524453)) (node (lf 122610110881943) (lf 7010510435711887654948) (lf 122610110881943) (lf 122610110881943)) (lf 3326217) (lf 125355869110316))) (node (node (node (lf 598057) (lf 12483035194) (lf 598057) (lf 598057)) (node (lf 12148170899) (lf 140747420631052) (lf 12148170899) (lf 12148170899)) (lf 66528037642341) (lf 3375457)) (node (node (lf 10182836929063844724740) (lf 1026938369496236116) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227824150620029082) (lf 1153025967741452302) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 811059) (lf 95666571755566)) (node (node (lf 6509830161) (lf 1022435872601735188) (lf 6509830161) (lf 6509830161)) (node (lf 15638012103) (lf 1153049058022850582) (lf 15638012103) (lf 15638012103)) (lf 141303956054201) (lf 9060434004)) (node (node (lf 12550758563) (lf 1022425978204897318) (lf 12550758563) (lf 12550758563)) (node (lf 66526963769429) (lf 8560081975002093977638) (lf 66526963769429) (lf 66526963769429)) (lf 3162395) (lf 11677679662)))) (node (node (node (node (lf 155659) (lf 131953475846196) (lf 155659) (lf 155659)) (node (lf 34637904994319) (lf 1022435875017654328) (lf 34637904994319) (lf 34637904994319)) (node (lf 139652943757518) (lf 999903582692556848) (lf 139652943757518) (lf 139652943757518)) (lf 3408183)) (node (node (lf 1812045835) (lf 737364) (lf 1812045835) (lf 1812045835)) (node (lf 9002857885867424759972) (lf 1153002877996924942) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 893027) (lf 3441009)) (node (node (lf 2214797333) (lf 1144050653250650202) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705583) (lf 6789194534027151147028) (lf 69823216705583) (lf 69823216705583)) (lf 8389599349) (lf 1089590)) (node (node (lf 8412526040113757855876) (lf 1022405086678351898) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1974417) (lf 140752387784730) (lf 1974417) (lf 1974417)) (lf 2089087) (lf 8926494810))) (node (node (node (lf 1597579) (lf 688182) (lf 1597579) (lf 1597579)) (node (lf 855780147877691534) (lf 140754334236734) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1876069) (lf 1153040264479834172) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 927837190347636870) (lf 786522) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 66524279136309) (lf 7305604285601620901902) (lf 66524279136309) (lf 66524279136309)) (lf 7315693613) (lf 3391869)) (node (node (lf 1269787) (lf 124806381305868) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 7010483406417541988374) (lf 55531042054213) (lf 55531042054213)) (lf 8121147479) (lf 14362402902)) (node (node (lf 7046766631) (lf 1022418281220735008) (lf 7046766631) (lf 7046766631)) (node (lf 12544308434414017740820) (lf 1153024869437767712) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17249059056) (lf 136348502556792))) (node (node (node (lf 1171591) (lf 131948912312374) (lf 1171591) (lf 1171591)) (node (lf 1080961229026328744) (lf 140754334449752) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 128108608413863) (lf 1153049062452035672) (lf 128108608413863) (lf 128108608413863)) (lf 3473751)) (node (node (lf 1812111379) (lf 15301836900) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665754) (lf 1153012773601722382) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 17248952553) (lf 9060712453)) (node (node (lf 2214813719) (lf 1022425976594284558) (lf 2214813719) (lf 2214813719)) (node (lf 8486430125394151096454) (lf 7010591492808599076886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13872496543863466164312) (lf 17046741118)) (node (node (lf 15637881001) (lf 1022425978070679588) (lf 15637881001) (lf 15637881001)) (node (lf 122609976533143) (lf 7969786163542802956324) (lf 122609976533143) (lf 122609976533143)) (lf 3260685) (lf 11543740460))) (node (node (node (lf 1253511) (lf 136351925076026) (lf 1253511) (lf 1253511)) (node (lf 1482805) (lf 140748226035724) (lf 1482805) (lf 1482805)) (lf 108807751488355205353373736) (lf 3375461)) (node (node (lf 12147925139) (lf 8322236500) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 1153040261392826382) (lf 1548349) (lf 1548349)) (lf 2056437) (lf 95666572050478)) (node (node (lf 11208532131) (lf 140754333892628) (lf 11208532131) (lf 11208532131)) (node (lf 6107553867) (lf 7010483408616565243930) (lf 6107553867) (lf 6107553867)) (lf 9445854497302812229816) (lf 126452897726548)) (node (node (lf 33538393350181) (lf 140752723427366) (lf 33538393350181) (lf 33538393350181)) (node (lf 103971162662587912732344344) (lf 8560118003799113007142) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3195173) (lf 131953073193006)))) (node (node (node (node (lf 548899) (lf 1026919677798547508) (lf 548899) (lf 548899)) (node (lf 105015240155307) (lf 1022421581634715708) (lf 105015240155307) (lf 105015240155307)) (node (lf 139652943757518) (lf 1153040263674527792) (lf 139652943757518) (lf 139652943757518)) (lf 3227961)) (node (node (lf 93468824289419) (lf 16107044948) (lf 93468824289419) (lf 93468824289419)) (node (lf 9002857885867424645268) (lf 6493929531958414721038) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 909387) (lf 3391859)) (node (node (lf 5972959257) (lf 1144039658134405220) (lf 5972959257) (lf 5972959257)) (node (lf 8523341879) (lf 1153022669609173012) (lf 8523341879) (lf 8523341879)) (lf 8389566565) (lf 139646903238710)) (node (node (lf 88859811084653856798556166) (lf 1022421579353014298) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 999889287967440928) (lf 6107603027) (lf 6107603027)) (lf 1720444884832075838) (lf 131950455947360))) (node (node (node (lf 7158066364012550996100) (lf 15301640246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11215841098488869093392) (lf 127558583386180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 107598678076771388835266596) (lf 1153040264614051902) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162439)) (node (node (lf 3288473615) (lf 16643981402) (lf 3288473615) (lf 3288473615)) (node (lf 11511308765289750265880) (lf 6493974567954688507918) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 7584211023) (lf 3506557)) (node (node (lf 12550627467) (lf 15234269196) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910847266820) (lf 1153009475603660822) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 8523800631) (lf 1106016)) (node (node (lf 3825606697) (lf 1022425977802244128) (lf 3825606697) (lf 3825606697)) (node (lf 12618104419557713788998) (lf 1044923081460056096) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3416479) (lf 810742496564248620))) (node (node (node (lf 57349) (lf 126452159529014) (lf 57349) (lf 57349)) (node (lf 1080961228892078224) (lf 140753059471464) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 9076843046387410583718) (lf 3277145)) (node (node (lf 10134659219) (lf 15436054630) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559987) (lf 999895883829346318) (lf 105016045559987) (lf 105016045559987)) (lf 140753663492272) (lf 11543814188)) (node (node (lf 4228128791) (lf 1022405086275698708) (lf 4228128791) (lf 4228128791)) (node (lf 4899528773) (lf 1153024868766679062) (lf 4899528773) (lf 4899528773)) (lf 141303956299961) (lf 963883579015348302)) (node (node (lf 3959791659) (lf 140752723410980) (lf 3959791659) (lf 3959791659)) (node (lf 9076798002144061571222) (lf 8560118002699601379364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178773) (lf 1035922480617537580))) (node (node (node (lf 1253509) (lf 102262903619642) (lf 1253509) (lf 1253509)) (node (lf 33538661720085) (lf 828753594659684364) (lf 33538661720085) (lf 33538661720085)) (lf 132506789404873) (lf 3359079)) (node (node (lf 5838675991) (lf 1144039658134208596) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810925) (lf 5903633724897170210836) (lf 68723570810925) (lf 68723570810925)) (lf 2056439) (lf 12080685108)) (node (node (lf 1351717) (lf 1022408384944848918) (lf 1351717) (lf 1351717)) (node (lf 12322920480632667160590) (lf 6789140494130157486106) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2056315) (lf 9060712532)) (node (node (lf 90673421238059478307651620) (lf 124806381469744) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 136354006221000) (lf 999903582021468198) (lf 136354006221000) (lf 136354006221000)) (lf 3162407) (lf 1144009971320127534)))) (node (node (node (node (lf 1335429) (lf 9371972909123995729972) (lf 1335429) (lf 1335429)) (node (lf 105015240155279) (lf 124809469460540) (lf 105015240155279) (lf 105015240155279)) (node (lf 1859683) (lf 999903583229427768) (lf 1859683) (lf 1859683)) (lf 3391803)) (node (node (lf 1206988890464952324) (lf 14362034262) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 31339772698647) (lf 7305586271203111387150) (lf 31339772698647) (lf 31339772698647)) (lf 614443) (lf 3375481)) (node (node (lf 12416393367) (lf 15234719812) (lf 12416393367) (lf 12416393367)) (node (lf 139650796044462) (lf 6493947550754970746902) (lf 139650796044462) (lf 139650796044462)) (lf 7852564533) (lf 102263641817146)) (node (node (lf 8486285992611741450374) (lf 124809469181978) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117661905731730) (lf 999895885037305888) (lf 117661905731730) (lf 117661905731730)) (lf 141304358756543) (lf 1080989263820882020))) (node (node (node (lf 565253) (lf 1015862) (lf 565253) (lf 565253)) (node (lf 97318524526761) (lf 124809469542470) (lf 97318524526761) (lf 97318524526761)) (node (lf 127558718603428) (lf 140751984590916) (lf 127558718603428) (lf 127558718603428)) (lf 3342663)) (node (node (lf 10805715087) (lf 15435874400) (lf 10805715087) (lf 10805715087)) (node (lf 101716906541208) (lf 999887087736193038) (lf 101716906541208) (lf 101716906541208)) (lf 7449927727) (lf 3408255)) (node (node (lf 1319067) (lf 127558583386124) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 7305649325995941199894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17114800375) (lf 15436144742)) (node (node (lf 11879653543) (lf 1044959918857977888) (lf 11879653543) (lf 11879653543)) (node (lf 122610110882003) (lf 1044957170078908448) (lf 122610110882003) (lf 122610110882003)) (lf 3211529) (lf 11543412780))) (node (node (node (lf 335889) (lf 113262180548666) (lf 335889) (lf 335889)) (node (lf 3959873587) (lf 738668406630367244) (lf 3959873587) (lf 3959873587)) (lf 66527500755045) (lf 3473755)) (node (node (lf 12013756563) (lf 139654083887216) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 1153022669206519822) (lf 105015911276699) (lf 105015911276699)) (lf 958515) (lf 94566926204972)) (node (node (lf 4228079631) (lf 1022418280415428628) (lf 4228079631) (lf 4228079631)) (node (lf 7047028805) (lf 999917874599100438) (lf 7047028805) (lf 7047028805)) (lf 136905641238745) (lf 1117005966346223694)) (node (node (lf 12550774955) (lf 1022420480646676518) (lf 12550774955) (lf 12550774955)) (node (lf 1777753) (lf 1153025969217847332) (lf 1777753) (lf 1777753)) (lf 3293461) (lf 102266258800686))) (node (node (node (lf 1384593) (lf 13825163342) (lf 1384593) (lf 1384593)) (node (lf 103916265447603) (lf 972880879511109644) (lf 103916265447603) (lf 103916265447603)) (lf 136905372803241) (lf 3178857)) (node (node (lf 963853893275631750) (lf 1117024657037197396) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685107373) (lf 6789122476433113088020) (lf 12685107373) (lf 12685107373)) (lf 2056419) (lf 98965106933812)) (node (node (lf 88255274414891845003001860) (lf 124804636639254) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 122609439662223) (lf 999895884634652698) (lf 122609439662223) (lf 122609439662223)) (lf 1007675) (lf 1026938369496236039)) (node (node (lf 846773498580123812) (lf 1044959919931719728) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1117012018962432152) (lf 140752387883046) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3359023) (lf 102266661453876))))) (node (node (node (node (node (lf 155655) (lf 12080382004) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 124806918340664) (lf 1433647) (lf 1433647)) (node (lf 12765696388194831515674) (lf 7969840213335401267248) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260721)) (node (node (lf 7379454317793767374980) (lf 13825441870) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 101716973625493) (lf 5534689832924518449166) (lf 101716973625493) (lf 101716973625493)) (lf 9150666052579047833768) (lf 3457387)) (node (node (lf 2214797335) (lf 9150611998930776129622) (lf 2214797335) (lf 2214797335)) (node (lf 4228341815) (lf 1153011674492731412) (lf 4228341815) (lf 4228341815)) (lf 1728691) (lf 1144013269854748677)) (node (node (lf 8412490009117514285188) (lf 1044959918186889238) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16174932169) (lf 1153025968546758682) (lf 16174932169) (lf 16174932169)) (lf 1711436586065756220) (lf 9060483162))) (node (node (node (lf 1597575) (lf 9372026952319524274228) (lf 1597575) (lf 1597575)) (node (lf 855780697969082534) (lf 138003609010238) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1892579) (lf 140750105378876) (lf 1892579) (lf 1892579)) (lf 3244349)) (node (node (lf 783705509597364358) (lf 136353804124246) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93696104730988573316399126) (lf 6789095451536813932558) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 7584194661) (lf 3187075)) (node (node (lf 12416458905) (lf 124805307432972) (lf 12416458905) (lf 12416458905)) (node (lf 14161600707) (lf 1153006177068728342) (lf 14161600707) (lf 14161600707)) (lf 2023543) (lf 1089620)) (node (node (lf 2751782949) (lf 1022407286104293408) (lf 2751782949) (lf 2751782949)) (node (lf 48933972254741) (lf 999900283083882528) (lf 48933972254741) (lf 48933972254741)) (lf 1148555360443547838) (lf 126452897906790))) (node (node (node (lf 188423) (lf 139646433132598) (lf 188423) (lf 188423)) (node (lf 132503030833321) (lf 1044959922616074328) (lf 132503030833321) (lf 132503030833321)) (node (lf 108203214782563847118798918) (lf 140752388145222) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424597)) (node (node (lf 1450129) (lf 126459138850916) (lf 1450129) (lf 1450129)) (node (lf 1116994424494424216) (lf 6936723447322287325198) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 1657386792662171752) (lf 1105925)) (node (node (lf 1548449) (lf 1022405085873045518) (lf 1548449) (lf 1548449)) (node (lf 127008023044291) (lf 7010555464011580047382) (lf 127008023044291) (lf 127008023044291)) (lf 16577781975) (lf 1089660)) (node (node (lf 15637749925) (lf 1022418281489170468) (lf 15637749925) (lf 15637749925)) (node (lf 119311441649815) (lf 1153012775078117412) (lf 119311441649815) (lf 119311441649815)) (lf 3178765) (lf 126455380754476))) (node (node (node (lf 79791760605869320014184452) (lf 125356808634426) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550824099) (lf 140747554865164) (lf 12550824099) (lf 12550824099)) (lf 66527500738633) (lf 3408225)) (node (node (lf 10182981044251920580612) (lf 1035945568885194836) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150619963546) (lf 140747018371086) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 679987) (lf 11678031918)) (node (node (lf 1297089471455625232) (lf 124809469132820) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1777865) (lf 6051252716781923729434) (lf 1777865) (lf 1777865)) (lf 136904835801273) (lf 125353251864660)) (node (node (lf 12550758539) (lf 1022435873809694758) (lf 12550758539) (lf 12550758539)) (node (lf 53332287332377) (lf 1153018272770555942) (lf 53332287332377) (lf 53332287332377)) (lf 3211553) (lf 11677728814)))) (node (node (node (node (lf 286731) (lf 136351522422836) (lf 286731) (lf 286731)) (node (lf 34637770711055) (lf 1044959920468590648) (lf 34637770711055) (lf 34637770711055)) (node (lf 14967029966) (lf 1153025970023153712) (lf 14967029966) (lf 14967029966)) (lf 3424567)) (node (node (lf 10403045515) (lf 786516) (lf 10403045515) (lf 10403045515)) (node (lf 9002857885867424759956) (lf 5682272792713718054926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 893003) (lf 3457393)) (node (node (lf 3825410069) (lf 1035953266943115364) (lf 3825410069) (lf 3825410069)) (node (lf 8523341883) (lf 6936768486617095995412) (lf 8523341883) (lf 8523341883)) (lf 8121131109) (lf 1105974)) (node (node (lf 1368103) (lf 1022407285701640218) (lf 1368103) (lf 1368103)) (node (lf 131955221397648) (lf 6789140497428692369440) (lf 131955221397648) (lf 131955221397648)) (lf 1720444884832141422) (lf 9060712538))) (node (node (node (lf 1335443) (lf 14362001462) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 124807857881156) (lf 1450033) (lf 1450033)) (node (lf 57731139018789) (lf 140752388063292) (lf 57731139018789) (lf 57731139018789)) (lf 3195205)) (node (node (lf 1187857) (lf 15301640282) (lf 1187857) (lf 1187857)) (node (lf 66524279136297) (lf 999883789201260558) (lf 66524279136297) (lf 66524279136297)) (lf 8389500973) (lf 3416479)) (node (node (lf 6107389979) (lf 124806918242316) (lf 6107389979) (lf 6107389979)) (node (lf 11953868501719538221060) (lf 720658408315027478) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8121147447) (lf 1089626)) (node (node (lf 3288670245) (lf 1022420480244023328) (lf 3288670245) (lf 3288670245)) (node (lf 1761367) (lf 999903581618815008) (lf 1761367) (lf 1761367)) (lf 141304291852528) (lf 139646903238780))) (node (node (node (lf 1237127) (lf 1035953265466703926) (lf 1237127) (lf 1237127)) (node (lf 8855234388183685070992) (lf 127558584352872) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135805189808295) (lf 140753059430504) (lf 135805189808295) (lf 135805189808295)) (lf 3490135)) (node (node (lf 3422724115) (lf 139653278580836) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 6789194530728616263694) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 141303419314353) (lf 810742494416699399)) (node (node (lf 2214813711) (lf 140752723230734) (lf 2214813711) (lf 2214813711)) (node (lf 8486466154191170060422) (lf 7969822184643240591382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13872496543863466164280) (lf 17046683655)) (node (node (lf 8560118009301034123428) (lf 1022435873675477028) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 135804653068439) (lf 999895885305741348) (lf 135804653068439) (lf 135804653068439)) (lf 3293453) (lf 139649520484396))) (node (node (node (lf 1384583) (lf 12483264570) (lf 1384583) (lf 1384583)) (node (lf 33538930286629) (lf 972867685371379724) (lf 33538930286629) (lf 33538930286629)) (lf 132506789404901) (lf 3391845)) (node (node (lf 12147957909) (lf 1035953265466703956) (lf 12147957909) (lf 12147957909)) (node (lf 33539064504365) (lf 1044957168870948878) (lf 33539064504365) (lf 33539064504365)) (lf 2007267) (lf 95666438111278)) (node (node (lf 11476967587) (lf 1022401787874983958) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 720660607338283034) (lf 1695823) (lf 1695823)) (lf 9187586568371679461560) (lf 131950455947348)) (node (node (lf 26941055082509) (lf 140754334040102) (lf 26941055082509) (lf 26941055082509)) (node (lf 103972048106303450790821912) (lf 1153022670817132582) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3227941) (lf 136351119769646)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486529193584326639668) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524510351) (lf 124807186776124) (lf 97318524510351) (lf 97318524510351)) (node (lf 23623114840) (lf 140752387964976) (lf 23623114840) (lf 23623114840)) (lf 3277113)) (node (node (lf 9887652990688889487364) (lf 16643981396) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339772796951) (lf 6789077437138304417806) (lf 31339772796951) (lf 31339772796951)) (lf 909355) (lf 3424627)) (node (node (lf 5973155865) (lf 1117019159747559526) (lf 5973155865) (lf 5973155865)) (node (lf 8523341871) (lf 1153024868632461332) (lf 8523341871) (lf 8523341871)) (lf 8389566549) (lf 139647037456438)) (node (node (lf 88859811120682653817520134) (lf 124804905074714) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107619411) (lf 6494001599448057430048) (lf 6107619411) (lf 6107619411)) (lf 14093884496544902529086) (lf 9060712544))) (node (node (node (lf 106501) (lf 15435874358) (lf 106501) (lf 106501)) (node (lf 91882494582086001678942224) (lf 17181728836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 134705812644005) (lf 1044957172092174398) (lf 134705812644005) (lf 134705812644005)) (lf 3211591)) (node (node (lf 2214731789) (lf 1015898) (lf 2214731789) (lf 2214731789)) (node (lf 11511308765289616048152) (lf 6789122473134578204686) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 7584210991) (lf 3539325)) (node (node (lf 102264984453258) (lf 124807857881100) (lf 102264984453258) (lf 102264984453258)) (node (lf 1630279) (lf 6125057705276382412822) (lf 1630279) (lf 1630279)) (lf 7986798679) (lf 15301910628)) (node (node (lf 7046832169) (lf 1022435873407041568) (lf 7046832169) (lf 7046832169)) (node (lf 12618104419557713788950) (lf 8560181050895361425440) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3514795) (lf 11543167020))) (node (node (node (lf 139271) (lf 131949717749814) (lf 139271) (lf 139271)) (node (lf 1466419) (lf 140754334580840) (lf 1466419) (lf 1466419)) (lf 1108012517094375590) (lf 3359067)) (node (node (lf 10403111059) (lf 139653412798566) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559979) (lf 1153018271159943182) (lf 105016045559979) (lf 105016045559979)) (lf 974965) (lf 11543085063)) (node (node (lf 4228128783) (lf 1022407285298987028) (lf 4228128783) (lf 4228128783)) (node (lf 5973286983) (lf 999903580947726358) (lf 5973286983) (lf 5973286983)) (lf 136905775456473) (lf 113258758094926)) (node (node (lf 3959808043) (lf 140754334023716) (lf 3959808043) (lf 3959808043)) (node (lf 9076770979996205891734) (lf 1153022670682914852) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195157) (lf 98967723868206))) (node (node (node (lf 1384581) (lf 9372026955618059157562) (lf 1384581) (lf 1384581)) (node (lf 93091568025198314593337380) (lf 972874282441244684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 136905372803301) (lf 3408231)) (node (node (lf 5838921751) (lf 1080990361923141716) (lf 5838921751) (lf 5838921751)) (node (lf 1423171021246464044) (lf 6789077440436839301140) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 2023651) (lf 12080701492)) (node (node (lf 55528894341157) (lf 1022413882503069718) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972615) (lf 1153012774407028762) (lf 14966972615) (lf 14966972615)) (lf 1024123) (lf 139646903238740)) (node (node (lf 97318390292645) (lf 1022425978875985968) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311374549144) (lf 1153025969352065062) (lf 119311374549144) (lf 119311374549144)) (lf 3211559) (lf 12080037940)))) (node (node (node (node (lf 1597573) (lf 8855473082258443518004) (lf 1597573) (lf 1597573)) (node (lf 105015105904807) (lf 1044959920737026108) (lf 105015105904807) (lf 105015105904807)) (node (lf 827491) (lf 1153025970560024632) (lf 827491) (lf 827491)) (lf 3440955)) (node (node (lf 1171471) (lf 14362083414) (lf 1171471) (lf 1171471)) (node (lf 34638307581975) (lf 999881590177972238) (lf 34638307581975) (lf 34638307581975)) (lf 109412288176133264657432618) (lf 3408249)) (node (node (lf 14563877015) (lf 124804099325964) (lf 14563877015) (lf 14563877015)) (node (lf 17047216314) (lf 6789095455934860443670) (lf 17047216314) (lf 17047216314)) (lf 7852433461) (lf 1026922978548154426)) (node (node (lf 1035920284480454790) (lf 138003608715290) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 48933972369477) (lf 1153018272367902752) (lf 48933972369477) (lf 48933972369477)) (lf 140204310257855) (lf 1117018059967332359))) (node (node (node (lf 1220741) (lf 17046683702) (lf 1220741) (lf 1220741)) (node (lf 97318524526737) (lf 1044959921408114758) (lf 97318524526737) (lf 97318524526737)) (node (lf 1099005867797004452) (lf 17181687876) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3359055)) (node (node (lf 11879456911) (lf 16107044960) (lf 11879456911) (lf 11879456911)) (node (lf 136351858458792) (lf 1153009475066789902) (lf 136351858458792) (lf 136351858458792)) (lf 8523735119) (lf 3441023)) (node (node (lf 1269909) (lf 17181728780) (lf 1269909) (lf 1269909)) (node (lf 98531217821732469624815622) (lf 7010510428015306260502) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16712130791) (lf 16107217008)) (node (node (lf 12416524455) (lf 140752723378208) (lf 12416524455) (lf 12416524455)) (node (lf 119311441748167) (lf 140752387833888) (lf 119311441748167) (lf 119311441748167)) (lf 3227913) (lf 117659287601196))) (node (node (node (lf 598033) (lf 12482936890) (lf 598033) (lf 598033)) (node (lf 3691405347) (lf 792711602964119564) (lf 3691405347) (lf 3691405347)) (lf 57731273498697) (lf 3490139)) (node (node (lf 14161240211) (lf 16644014200) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 7010609502809062080526) (lf 105015911211163) (lf 105015911211163)) (lf 974931) (lf 94566926483500)) (node (node (lf 4228046863) (lf 1022420479438716948) (lf 4228046863) (lf 4228046863)) (node (lf 7047159881) (lf 1153040261929697302) (lf 7047159881) (lf 7047159881)) (lf 136905641107641) (lf 113258624155726)) (node (node (lf 11611234443) (lf 1022421580158320678) (lf 11611234443) (lf 11611234443)) (node (lf 53332287348821) (lf 6789194543922755797030) (lf 53332287348821) (lf 53332287348821)) (lf 3326229) (lf 113261375242286))) (node (node (node (lf 1646737) (lf 13825212494) (lf 1646737) (lf 1646737)) (node (lf 101716973740197) (lf 140750105313292) (lf 101716973740197) (lf 101716973740197)) (lf 9150666052579048063176) (lf 3211625)) (node (node (lf 117657945956486) (lf 1144046255204073556) (lf 117657945956486) (lf 117657945956486)) (node (lf 12685058221) (lf 6936696429023057936404) (lf 12685058221) (lf 12685058221)) (lf 2056403) (lf 1026919680013271092)) (node (node (lf 99517413499043) (lf 1022425977131155478) (lf 99517413499043) (lf 99517413499043)) (node (lf 122059683840142) (lf 1153018271965249562) (lf 122059683840142) (lf 122059683840142)) (lf 2089211) (lf 1035945571099918422)) (node (node (lf 96768634470564) (lf 140752723509296) (lf 96768634470564) (lf 96768634470564)) (node (lf 136354006106264) (lf 6936804530807277813808) (lf 136354006106264) (lf 136354006106264)) (lf 3408175) (lf 113261777895476))))) (node (node (node (node (node (lf 286727) (lf 125356405981236) (lf 286727) (lf 286727)) (node (lf 34637904994343) (lf 1022425979412856888) (lf 34637904994343) (lf 34637904994343)) (node (lf 12765696388194831515674) (lf 999902483180912688) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3309873)) (node (node (lf 1138699) (lf 139651802185806) (lf 1138699) (lf 1138699)) (node (lf 134702591025317) (lf 6124985643284297842702) (lf 134702591025317) (lf 134702591025317)) (lf 9150666052578913616040) (lf 3285391)) (node (node (lf 3825410071) (lf 9150666042126304673878) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705591) (lf 6789149498030877360148) (lf 69823216705591) (lf 69823216705591)) (lf 9224480056518695862450) (lf 1144013270325116980)) (node (node (lf 8412526037914533249156) (lf 140752723296278) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16174932113) (lf 999917874867535898) (lf 16174932113) (lf 16174932113)) (lf 1711436586065690684) (lf 126452897726554))) (node (node (node (lf 1204363) (lf 12482723894) (lf 1204363) (lf 1204363)) (node (lf 792729753094504590) (lf 1044959920871243838) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1859779) (lf 1153030368875036732) (lf 1859779) (lf 1859779)) (lf 3277117)) (node (node (lf 927820697673220230) (lf 14362312790) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1515577) (lf 7010456380421731205134) (lf 1515577) (lf 1515577)) (lf 8389533805) (lf 3219847)) (node (node (lf 14563942553) (lf 124805575901196) (lf 14563942553) (lf 14563942553)) (node (lf 124258908422339) (lf 6493974572352735019030) (lf 124258908422339) (lf 124258908422339)) (lf 8523817079) (lf 1106004)) (node (node (lf 3288670247) (lf 1022408385615937568) (lf 3288670247) (lf 3288670247)) (node (lf 12544308436063486623812) (lf 1153022670414479392) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 141304358969585) (lf 1144040758250029158))) (node (node (node (lf 319495) (lf 1117010363385823286) (lf 319495) (lf 319495)) (node (lf 132503030833297) (lf 140751984681048) (lf 132503030833297) (lf 132503030833297)) (node (lf 108203214782563847118798886) (lf 1153049061244076102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408215)) (node (node (lf 1204243) (lf 131956697071716) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 7010510423617259749390) (lf 1531963) (lf 1531963)) (lf 13577312605488510992432) (lf 9060384773)) (node (node (lf 1548437) (lf 1022420479036063758) (lf 1548437) (lf 1548437)) (node (lf 127008023109831) (lf 999895884366217238) (lf 127008023109831) (lf 127008023109831)) (lf 2039929) (lf 1106044)) (node (node (lf 12416589993) (lf 1022420480512458788) (lf 12416589993) (lf 12416589993)) (node (lf 135804250415255) (lf 6789194542823244169252) (lf 135804250415255) (lf 135804250415255)) (lf 3195149) (lf 131952938975276))) (node (node (node (lf 1106053) (lf 126456320278586) (lf 1106053) (lf 1106053)) (node (lf 12550824083) (lf 792721498568917004) (lf 12550824083) (lf 12550824083)) (lf 108807456308923179341512744) (lf 3490145)) (node (node (lf 83418980840614172431630340) (lf 1080981565829988436) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224218816401005428890) (lf 1153030365788028942) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 111830139851395718072385586) (lf 11678048302)) (node (node (lf 10805772432) (lf 1044959918052671508) (lf 10805772432) (lf 10805772432)) (node (lf 1908937) (lf 6493974574551758274586) (lf 1908937) (lf 1908937)) (lf 9445854497302812360920) (lf 125351037140999)) (node (node (lf 6862972516324592599178) (lf 124809469280294) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526426865737) (lf 7010591501604692099110) (lf 66526426865737) (lf 66526426865737)) (lf 3244321) (lf 125356003328046)))) (node (node (node (node (lf 548875) (lf 12080611380) (lf 548875) (lf 548875)) (node (lf 91277957943850287122169894) (lf 140752723574840) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 17047478486) (lf 140749300072496) (lf 17047478486) (lf 17047478486)) (lf 3473719)) (node (node (lf 11476787339) (lf 15301640276) (lf 11476787339) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 5903633721598635327502) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 892971) (lf 3482023)) (node (node (lf 5972893717) (lf 9371981942711529554020) (lf 5972893717) (lf 5972893717)) (node (lf 4228309039) (lf 999895884231999508) (lf 4228309039) (lf 4228309039)) (lf 8121131093) (lf 8926216246)) (node (node (lf 56628540203047) (lf 1022413882771505178) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728595) (lf 6936714450018637217824) (lf 1728595) (lf 1728595)) (lf 14093884496544902529086) (lf 125353386082400))) (node (node (node (lf 1597587) (lf 737334) (lf 1597587) (lf 1597587)) (node (lf 62125695688749) (lf 124809065988164) (lf 62125695688749) (lf 62125695688749)) (node (lf 107598678076773038304280644) (lf 999907981678657598) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227973)) (node (node (lf 1140973581) (lf 15435874394) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136281) (lf 1153006176531857422) (lf 66524279136281) (lf 66524279136281)) (lf 7584211047) (lf 3441021)) (node (node (lf 10404369013426299748362) (lf 124807186710540) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 11953940559313576148996) (lf 7969714098252183502870) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8523800679) (lf 1106010)) (node (node (lf 3825541157) (lf 1022421579755667488) (lf 3825541157) (lf 3825541157)) (node (lf 48934106587159) (lf 1153025968949411872) (lf 48934106587159) (lf 48934106587159)) (lf 17249009904) (lf 95669054717996))) (node (node (node (lf 1368199) (lf 1144039658134208566) (lf 1368199) (lf 1368199)) (node (lf 1080961229026328720) (lf 17181728990) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1108013067185963206) (lf 3211609)) (node (node (lf 5570207763) (lf 131956831289446) (lf 5570207763) (lf 5570207763)) (node (lf 94905178115550791936065562) (lf 6936768483318561112078) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16175145137) (lf 810742499986800684)) (node (node (lf 4228128795) (lf 140754333843470) (lf 4228128795) (lf 4228128795)) (node (lf 8486466157489772093574) (lf 999900282412793878) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 13872496543863466033208) (lf 17046757502)) (node (node (lf 1400875) (lf 124809469263908) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061571270) (lf 8560081973902582349860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326221) (lf 8855473077860397006892))) (node (node (node (lf 1646727) (lf 139650460008506) (lf 1646727) (lf 1646727)) (node (lf 33538930286613) (lf 122056796831756) (lf 33538930286613) (lf 33538930286613)) (lf 136904835916005) (lf 3424613)) (node (node (lf 810731505810817156) (lf 1080989262411497556) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570860085) (lf 140752387686414) (lf 68723570860085) (lf 68723570860085)) (lf 2007251) (lf 1144009971924451374)) (node (node (lf 12013838499) (lf 1022405086409916438) (lf 12013838499) (lf 12013838499)) (node (lf 1504262753983479878) (lf 999887088541499418) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 9445854497302006923448) (lf 136347495596039)) (node (node (lf 33538393350157) (lf 1022418282294476848) (lf 33538393350157) (lf 33538393350157)) (node (lf 136903762043081) (lf 7010609516003201613862) (lf 136903762043081) (lf 136903762043081)) (lf 3260709) (lf 11677958190)))) (node (node (node (node (lf 1138821) (lf 8855464075059188760628) (lf 1138821) (lf 1138821)) (node (lf 105015240155303) (lf 1022425979681292348) (lf 105015240155303) (lf 105015240155303)) (node (lf 193520556769312) (lf 1153049059767681072) (lf 193520556769312) (lf 193520556769312)) (lf 3309881)) (node (node (lf 1206973497100812292) (lf 1015892) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 34638441930791) (lf 7010438366023221690382) (lf 34638441930791) (lf 34638441930791)) (lf 811083) (lf 3473779)) (node (node (lf 10268893333) (lf 1144046255204171888) (lf 10268893333) (lf 10268893333)) (node (lf 140200551866543) (lf 140752387735572) (lf 140200551866543) (lf 140200551866543)) (lf 8389566517) (lf 12483338298)) (node (node (lf 88859811120685952419553286) (lf 1022425977399590938) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430134467) (lf 1153012774809681952) (lf 14430134467) (lf 14430134467)) (lf 141304358953183) (lf 1035953267547095140))) (node (node (node (lf 172037) (lf 16107044918) (lf 172037) (lf 172037)) (node (lf 11216124826914795094032) (lf 17181925444) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134155989721314) (lf 140752388079678) (lf 134155989721314) (lf 134155989721314)) (lf 3227975)) (node (node (lf 3288473613) (lf 17046683738) (lf 3288473613) (lf 3288473613)) (node (lf 136901614280873) (lf 7010483402019495477262) (lf 136901614280873) (lf 136901614280873)) (lf 8523735143) (lf 3359103)) (node (node (lf 10805797013) (lf 124809065988108) (lf 10805797013) (lf 10805797013)) (node (lf 56630687948871) (lf 6789140491931134230550) (lf 56630687948871) (lf 56630687948871)) (lf 7986798647) (lf 15301927012)) (node (node (lf 7046897705) (lf 124809469231136) (lf 7046897705) (lf 7046897705)) (node (lf 103367511405016791359471638) (lf 999917875270189088) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3383707) (lf 102266124582956))) (node (node (node (lf 204807) (lf 1144046255204073526) (lf 204807) (lf 204807)) (node (lf 3691421747) (lf 693632409685573644) (lf 3691421747) (lf 3691421747)) (lf 1908841) (lf 3391835)) (node (node (lf 12013723795) (lf 136355548954736) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559963) (lf 7010591488410552565774) (lf 105016045559963) (lf 105016045559963)) (lf 958563) (lf 11543830572)) (node (node (lf 1812127759) (lf 1022408384810631188) (lf 1812127759) (lf 1812127759)) (node (lf 7047028807) (lf 1153025968278323222) (lf 7047028807) (lf 7047028807)) (lf 141303956283609) (lf 113258758144078)) (node (node (lf 11745468587) (lf 1022413883576811558) (lf 11745468587) (lf 11745468587)) (node (lf 9076798002144061472918) (lf 7969840206738331500580) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227925) (lf 810743596075876398))) (node (node (node (lf 1646725) (lf 9372062984415078187066) (lf 1646725) (lf 1646725)) (node (lf 93091568025198314593337364) (lf 122057602236428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 136904835899593) (lf 3457383)) (node (node (lf 84023517546404981246148614) (lf 1117019159478976596) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916399665325) (lf 7010438369321756573716) (lf 103916399665325) (lf 103916399665325)) (lf 2023635) (lf 927840488345157684)) (node (node (lf 88253503491431971867082756) (lf 1022418280549646358) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893165199) (lf 6789194537325686030362) (lf 13893165199) (lf 13893165199)) (lf 1040507) (lf 117656804606038)) (node (node (lf 103915728511147) (lf 1022435874480783408) (lf 103915728511147) (lf 103915728511147)) (node (lf 136354006220952) (lf 140748628983846) (lf 136354006220952) (lf 136354006220952)) (lf 3309863) (lf 98961684086836)))) (node (node (node (node (lf 1138823) (lf 9150620987438333214772) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 140752723607612) (lf 96218744414351) (lf 96218744414351)) (node (lf 843875) (lf 999907981276004408) (lf 843875) (lf 843875)) (lf 3473723)) (node (node (lf 5301985295) (lf 125358687682646) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855654) (lf 1153003977508569102) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1859755) (lf 3424633)) (node (node (lf 10805780629) (lf 124804502028300) (lf 10805780629) (lf 10805780629)) (node (lf 139650796044462) (lf 7010456384819777716246) (lf 139650796044462) (lf 139650796044462)) (lf 16712114405) (lf 102263507877946)) (node (node (lf 1035923583082487942) (lf 1044959918455324698) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 48933972369429) (lf 6936804522011184791584) (lf 48933972369429) (lf 48933972369429)) (lf 1153061709118619870) (lf 125353386279012))) (node (node (node (lf 1351813) (lf 113258019799094) (lf 1351813) (lf 1351813)) (node (lf 132503030849709) (lf 140752723689542) (lf 132503030849709) (lf 132503030849709)) (node (lf 134155788370084) (lf 140753058463812) (lf 134155788370084) (lf 134155788370084)) (lf 3408207)) (node (node (lf 1187983) (lf 16643981408) (lf 1187983) (lf 1187983)) (node (lf 136351858458776) (lf 6789140487533087719438) (lf 136351858458776) (lf 136351858458776)) (lf 8523735087) (lf 3473791)) (node (node (lf 1548443) (lf 17181925388) (lf 1548443) (lf 1548443)) (node (lf 127008023060679) (lf 7305658333195195957270) (lf 127008023060679) (lf 127008023060679)) (lf 16712130775) (lf 16107233392)) (node (node (lf 15637749927) (lf 140754333990944) (lf 15637749927) (lf 15637749927)) (node (lf 119311441748119) (lf 1153049058693939232) (lf 119311441748119) (lf 119311441748119)) (lf 3260681) (lf 11543461932))) (node (node (node (lf 335897) (lf 117660227125306) (lf 335897) (lf 335897)) (node (lf 12550840499) (lf 140747017928716) (lf 12550840499) (lf 12550840499)) (lf 66528037642343) (lf 3539291)) (node (node (lf 7748434236364146507923) (lf 139654620758136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 1153024868229808142) (lf 102816351084699) (lf 102816351084699)) (lf 974899) (lf 1144008872278605868)) (node (node (lf 1318945) (lf 124804502421524) (lf 1318945) (lf 1318945)) (node (lf 1646791) (lf 1044957169407819798) (lf 1646791) (lf 1646791)) (lf 141303956185305) (lf 113258758373454)) (node (node (lf 12550791339) (lf 1130507971215212582) (lf 12550791339) (lf 12550791339)) (node (lf 66526426882133) (lf 6936768496512700645414) (lf 66526426882133) (lf 66526426882133)) (lf 3162391) (lf 11677630510))) (node (node (node (lf 1384601) (lf 126457662455886) (lf 1384601) (lf 1384601)) (node (lf 101716973740181) (lf 140750776483852) (lf 101716973740181) (lf 101716973740181)) (lf 9150666052579048063144) (lf 3309929)) (node (node (lf 117657878806662) (lf 1144050653250650196) (lf 117657878806662) (lf 117657878806662)) (node (lf 103916332548268) (lf 7010483405318030360596) (lf 103916332548268) (lf 103916332548268)) (lf 2056371) (lf 1026919677798285319)) (node (node (lf 99517413531813) (lf 972859989528608790) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695945) (lf 999900282681229338) (lf 1695945) (lf 1695945)) (lf 2056379) (lf 1080981567373705302)) (node (node (lf 103365905588394) (lf 140754334122032) (lf 103365905588394) (lf 103365905588394)) (node (lf 1558312547387064394) (lf 8560118009296671146032) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3457327) (lf 12080283700))))))
set_option maxRecDepth 524288 in
private def p22628 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1836350860c9a6f347c5154d358a361a56350869509cd174635285d09a5315f4250857f19370c74112464b993621b2222c5350766192c22245c78d4e171a693c0c10109326e183883a93bf05e469984fb09e613ac26985691a52071c06289df1a6a021464d805108a2349c3d249df93be34d601f8a5513aa10b451b49df818a13ac27985691a52277a693ca5513da110c52049df89f613cc64d8451038e02142be85730afe1d3c38c873b096e14bc4ef823f1a4e1b5c18081d305e21c3465b86230c561b0c2ca49df8afa1d3c2bf87190dce0c2c18d870d031e277a0bcc4fb09d605e4697c475086d05e66998d2f02f2071c23d84d29a6713cc275847919130d942b34179991205e469b88cb0afe288469982471a6934de0bc84a10afe232c51081ff1a6b219417887c29a671cd439b80849a63030c0424d2f991205e427984eb0ad211ec23c8a211a6234bc17788ca9a6315fc4324d2f89fe13ac403828d119600f425082f10e6e1f0c0428d2b848e07fa644c17909fe13cc2bf84eb1a5211d45108c890ad62844091828d12d609bc4034c8988ea232c23a8c889a5313cc2758567025215a2644cc8905de21920bccd2909d613cc0bc856908f215ac6958a5107ea04fc1e18d2d9346052c4c44d2b89d613cc0bc856b07e20e042be85eb8816294221ccc8b0b7505e60bc8565087217aa694c145137d17ae525888f028e25ac1d28a368b7f16fc07286870bb105e621c84f309d6130c2a384d30ace03141b2812914aa34a40f481f9127e275401a81b11a5611ac33e86a70bd605e40b489ed0e6a326a695c35b146d34a60e382491a3e1cd4693c4a119360214025822a9a3f15f42bf831c8bdb1a642f6443989f615fc27584751a3e134c21c81f905fd349605f80849a4704a40424d21919612b43e14d1f89f613cc29084750ad20a0421c4d1d83a60bc41664d1b98a614542468580880f0b3468b840698ab0bec62a4cd78afa335a68cc57904b604b463284011a2f188c315865e9a2b15ec183866698e331c432a4cf58a7233d2689c0c102cd33be67785a08c931a8432446438cd2190a688c129038e343e06280849a1b18ac3114d0b8c1e34263478676996f15ec1838cb69a0f15ec12d8305059134161a3844e8b1f1adc30c85770b1e137c1644d038cca105a680cc730d5133fe1ca83fe99fb15ec096840299f7140c251463d8d7218f267cc52f096e163267bc0bd014d33d607a82a499e70cdc2224cc987ee3322668c1c705891a0e32b868319a1178e35285e2994f329c03246138d32184a30bc6610c2d33c61ca83b48b6f12c42db4cef89f20b82342c4b10b191276342849c99db03d45b046ab8a86167a2d9c5b30d5533ae0ef84a299d315fc0ef83170b4a13e417445b78af20fdc2db8cc899cf15fc0ef831705c213e42d24ce583b60bec0ff45b78caa16342db84d50d521602671c6b90ca933262bc84030802124c66445938aee164a670c4bd0b25199e299859087ef15d435b86bb0b6e16cc354865707ed16d62da86669953019465482b487ef100c200848d09b216021f9c0d501fd0f5e1ee83b4849f0fcc04083f68497093c03d824a87a30f5c27b83d099bf12fc2bb85330622163a66ec3470a8a11541be8223017e029266dc5770a5e12dc2c74449883e112266cc425068e151422a4cd7862e168266ac1bf037210e2669c4250852066a668c3ff09c21272340c49d0d521ae4340465d8b6a1972667c577199a1604633c6a90b6e195435b8c66999b0dac25e857709aa13642c68c6f07fd332e356865698df31bc32b4cc989ba1632663c427085200ca662c4c719871aac3568688998315dc2c74cbf83be08a265ec423193932ee65786b699730754107464b8cee1a3c3254cb784b60b2265ac21109360dc2659c1d504b60b422c6c5770b1932c632a8caf8d721aa22ffc68f0bfd32b606980ee85670acc655c06519531854653c6870b7d0a4e01f81b902d6061a144c28909e20a4a652c25f05c1328e27c8505079d326601e81210109112e22583631931328621284a2993f05ac0c24bb5993a04d25d9c1bb037207ea5d8cbb1176a0d4c5d94bb186ae0d6c5d841e782e2079a64ec57f03b6128a64cc04f1931326e02781bd010932660ce80310699325e1af83750719325602883630109324e212857d0a82141a648c13702720a42647c561099a0b0c0408484991b0d9c2b084cb0909322e35385ea9907013c6414c8583723212644c2b908ea201a643c12502cd3216027816b0339003e10b800e9907067400d8084801f013c0dd819e8003003c001800100ca0ce42dc86338d4a18ca640c57518f6100c165865509b631fe2db8c7d8d52162263dc5750c3218842db85b50d521974200840309b212342c44c798aee14cc189859498ef0d9c042461d8d2a1a8430e4c7580f20fd2639c6b90c3131c635c866298df16cc35d4c59883a146c2558c5898db097c1484c6b87ba1052634c423086d319e2bb84bd06d6163426e83fe98cb04b41684c638a2e12b4179858298c315dc2c8859309aa12242c14c5f8d763176356861a98b709641644c5982ea10ca62bc5770caa195c2db85b30d521aec2c084890b1931560ed82e4857f04b40ea840109ca0b4215ec2bf00fe0af2629c57907260ffa628c579025a0b32627c6b90d6d11fe03c807f04a511f623e808308fd) (ReplayFast.packedGroup 6 0x162264fc04b19ed31562bf8c548d5715f43554c8d88463352641c03d19590fce02683f298ff15fc6524c7d8372327a225c1bf0895318e0e58c8c8333013c0cc419b809e066a0cec04f0339068602781a0869b01441a6434b80a20d2a1a4c05106910d3e028834e8b4315f42d045a38afa168a2cfc57d0b3d16962be85a4833f013c0cf4185807e0612174c57f05d10c9e21383268157012c0554455884a115207dc04d01f503fe02680fe81fb013407e40a9809602a2052c04b0149029e02580a681df00f407740f9809a03e221ec4230879114e212845288a31094228444f884a113a0c1c03f0305062e01f818a830f00fc0c34189807e0622170c57f05c10b8e2bf82e285cb15fc17242e78afe0b9a62dc57518c510ee211843a887f108c21f48738aea21ca36fc03f0dbd31460278cd2987f0bc40968c7b18a129c60f781eb14e12fc60528bdb811e128a5bacb75172e05345654bc391b21fbc11787ca864b0d3421383250a0d2db628380df16592cee24f81e503c6141c59ac397073200ca596c49f0126331a55cc4ed09ea159a439c5790af621ca525c51f08ea159a520c53f084a11c468245718ae201441e849578852127c0c381fc8f471e8c61f44378a3e10da2b8c53f07a20f4c192834a8adf15bc27485708f5b047408d856a8ebb0fc41e846df80da008c0c346b795722cb40ab8b6c8c47074c1838cb70c4618ac3ae46198aea1862223c41f097614dc0c784468b1f15d42c746778a2612a42ba8c7c8c37144c25485838aea160a10bc425148105e60ed81fc803b1d142ba8573013a05e436e801d0e6a1bcc36984a90a261c2c5f3871703a60bc410b85890e96186465b45898a76168210bc25b0dba1b4c17881d30ae61cd428984a90aea0c043d6401d82f21b743a28573007e09ac39a86d305e605d436f8179003a1d2c033c53b19ad007600e81790ae61cd436e86d302ea1c2c01f831317b50076039826b00ea1d140bc85730e6a1b74369817505761c2c254851700e20064033803f00ee03e400e8217084a27144b88c830536270200ec01900e6019c07c870b083a01c400e803f00ea01dc29e853f0e72320c1a68729096e03d459a8b3b18f2110c35f86710861085e0bc87450ae61cd436e86d30e160bcc25485170aea085c39c84b718f231fc35b421788e2114410b8a3682f31d142ba8573007a00fc0bc84ed084a140c33b861b0e6a1b9438b87390de612a42898291051e1c2c17582a70606096c0c785370b120a7c30686ae8ddb0dac629467780ce01d40bc8cd3084a01c401f86e50e72186c3798bc505ee1c2c12486d3031e275c49481ed1381186e0bc84250e721b94033807519a601cc01e803f04d61c2c15d818f13b2255c13889c08c1f00f401f895d138e09c450041798ae600f4033801b007e01d404e81791496162c37687350dca1c5c379841d097e075418581990e160c6c520853304b61ce40c78bf1178610b422386750cee1ab4347861b0c1e32dc14f82eb054e0a225f3c2f9178b00f401f852118d9292e62d86ed807a00fc37985210dd905e62b98067003601d40cc8a41149605e42c5807304d601d415d80670036066401e803f06361b9438b870b0e720c2c0c78bc482f305e439a4bc597ce2c241388bc282f31c2c3728739031e019c03a801b033200fc0bc86d302ea2f12525c07300e2059c04e8a4b18b7316c3a54caf831e2f9a62dc53b063216822c2c5750b092fde0ea8c5a949702743a5853b0b42292c5e0c2d50945292e01e814905ba128a520c4710a7a11420fbc1f7094528de23884d28b1f160c657858e8c831a3c32049df807a006400b813502911eb6164861998fe18623d1cbf7088630e23c5c57b03aa0c0c164475d8d86336a0bcc03f02f11c7e01e803f0ddb097c17c82908dbf0bfc5ec46dd807e08fc0eb81fc8c3b187427345fb8d7217ea36dc1a513d11b6669d80648d07085410d82e88cab019469d809a82f3076c0bc45eb807e2f045f5842d17d1165632a86b90cc610522b9c4230a3e34ba0bcc2fb040102762f5803f13be11c422b81790afa15cc250857f099e07f41c0809d0b2a28dc36f4595895228dc36c8ccf0db5027620e878b0f5a1c7c3d186dd0eba074c29784b709560dac34186ad0c7e19d435d8371088e165404e820d031a089c3764a37807e24fa338c68f0ce124fe4ff89d503da24fa515c313104d16f634c85bd00c910e6032843902ed26fe10b819a8bbf1a942ef4989824a349a349c6ad0d26139a2f5c17913be34cc69b85ea8dd31ba43db82ef0f611ba617882f30ff517ae27984eb0bd615ac267847108f610ac4ff8a4b0dd2021464c81010572049408d896b137e262401b80c9017201145158d29052627540d68a3706b20e942dfc5bf00c928ae2be857f033e0c6c4f68a2b053a081c3ec46e9949627fc27e84f309420134025804f00a226244a789ed044e29041ea820907621ba269ec64f0bab1a9c2ea4d379a6605e44ef8d370bd6133c22b80ad018602fc28984a9083a15cc4ff8a4b137e24fc4a78113006a022402185810d621a3c3388431085e06b40f6835900ca025469dc5c70b75194632886990dc7179c0b245eb87161594267847b070217ac02584a1009e089c0268a1113fe26244a789ed0536082437145eb8afa02141f885ea9a73047407c4d379a6e15f42bf864b11c1)) (q (ReplayFast.packedGroup 6 0x390e26f82c89c830484148462d947227942218a448b7716ec316846a9c7f046c1614e3d9aaa161271dc59b0b5138e603c82c29c6f05a40bb4e3592ce09cc4e84e33843602f41244e318a66376267dc57f03be33ec1734e2f895a161a716c1db05c938ae08c80fc9c5302ec0544ab782ae2ada713c2571b7d1a7e18b869e9bcb077c6f24e258362329a6edcddb1161388e28585849c43145469f4e1f8b96176270ec07904a1386e0ef82e88ca7329c32949078a4e1642329c65307d9239e70d88e707c6241a70dc3e107ba23ea70ccb3b05c1385e29885909c2b035407d4e1389ba384624983fe9bbb077c6ee8d469c1f076c17d82e09c1b13542c04e0b863216826edc8d91bb6236c4498d731c1314cc41b4e018cbe197468686c11c01381e2a28347089d146e0ba851b0861381618986669c07095c34a4e01861a164c2c8849509be0b426ffc3151bf537f617786909bf712fc2c94df78a2a16126fac51f087d376e6ed8869025a37dc6fa84009bef20dc6ed8869060a096c32f865d1a1a1acc34b848f1bed37e62cd822a9bef23642c085151125376e2c58ddb11b137d61c988929be714a434a4df18612075432f8d0d0d2d37be0eb81fe9bdb075c2514deb825a0b3a6f4c3930801379e18b85a49bb7376c46d4d8b85f2097c6c58de29bcb0be463f4ddb9bb620da6f1c2f91b79378612f8b3b18fd376e44985150d4a191c6ed840911021bb432e86b30b0212a42568ddf918e32f43e34cd786d613041b9469f83be335c34f84f91bbb04fc1744ddb917a224c6d088a29bb3160465d85909baf2cec1734dd5884a15142834dd38a4631a26e8c49707fd373e174813f05c1373625685809b9714f422a4dc984ae145c6df4dc7897a31e26e2c0f5076b0f7c1da4dc3830210f26e0c54508a1342e685829e9b7f107c29b86949b7b097c1714dbb87ee16425fbc4c117ed36e60f282e49b6f115c2284db5860a096c6d9c12d05a2126c67e4db18a2e16126d7c6250bae038a6d6c0ff07e6035c1714dab8b821aa267ac25b19e936a6041807f07f9369e0c78bf49b4b14b432143d781ea14e41c883d69b4703d46784da181ea14e41ee8cf09b3f03d429c8cf09b3b0dac04f84c106e1366e08e80fc8d3f077c34f4d99824a0b0a6cbc25f0519340e17d8d029b2b046407c4d938baa16e26c8c181087d363e0ed82e09b1b097c2834d8b85ce36260ef83209b0f149c2858c569b0b1aec6c1c5b30b01360625485130b0135fe04780aa9afb076c63f4d7b82fa07ea6b9c3931ae5315e62b83ff091a124c2c08cbb0b1935ce28a86a518ae0ffc35d8d729af3199433185b3189e16046bbc4890b1935d662783ff1ae7124c2c64d7188ae0cd42274d6f8cba10026b6ccbb0b0535ae68d86b29ad3052c1da4d67837e06626b2c6b30b01358e66583fe9ac3159c29082ba9abf18dc34d4d5d88ae152a6adc5b30c8d11de23b84369ab302340524d5781a603e26aac5b30d39354e08d80f89aa304a41fe4d4f839612026a6c50d08b61532681c1db05cd19e63528d028ceb0be417346438a160f8c352869d0a9d0ee61b583950cea19e466586430c9a10141b981570771352e1d986490cb1352630385ba9a8f077c1704d45811a02aa6a1c5bb0c0e08da6a0ccb10b0534fe25685828d4b332c2d986a49a77023464f4d39811a029a69bccb10b0134ce05f80a89a5f190432d4d2987c61052693c14d083134763328ccb0801346e2da84149a332af40a98a9e9a0b07242404cff86d60ffa67bc3a719e7191432c4cef81aa03e2670c50f07c6152a66ac5bb0c0e08e2669c3d1079e0e6407c4cb387c2152a647c1d505a1319629d859e987f02f40544bf783a212725f8cbf90886310a4dfc65d07fd26261ef854a8cab00d432a44078af6101a15fc309057d255e0e98c3e8d73012c5f846ad8846255a222c41f08891a9e1828d188d4b15d468d4437884610da350c53519e51a7e2be8cee8d33071c64746978af63192341c57f0d051a462bd8bf68d1f013c4df468d838e2622343c57b1a3919fe2bc8cfe8ce7046c15d466d860632ca333c5770ccd0b362bd82cc885f107421740e3806e038a0bdc03902f505de01c8176865f00ec197432d80760cb2198c03b0661026601a8098812b00d404a4097806a025a04dc035013503de02280f681cf00dc07340a1808602820c9c0470325065602381948323011c0c840e9806e03a2199c03b0665065e023819681cb00dc072433b80920cea19ec04906790ce602483388b2315dc2c846698d5a19b22e0c6b90b8118de35c86728bdf1a1c2f745cb8d0e172a302c6870c09005634c80148c5f1a6431745d78d32175a315c6990c6d17e631585f88c9b19a4326449d8d1e1272337c68f0d191986350869e8c131a8430446458d421912318c6a10cdd18a631486308c7718a431d462d8cc219fa303c6610c0d17de33085f68be319842f845f38d4e18b22e1c6a50be5139e34b84e68b831a4427340658b8601922ddc5c100c916e62dd80648b6316e403240158b62005232bc30d025a0b2c2728577059a126c26f849519821aec3568657080932b62bb8ce0859315ec16442d18af60b42165c57b05950b3e2bd82ce8b0315d42c045878aea161a201c57908050ffe2bc83fe880315e420044058af21012218c41d086110ce20e8432994b013469c45898afa) (q (ReplayFast.packedGroup 6 0x3ce60938f378176059a79ac47509a516262d38588992b071464a4e69809239a200cc0190042021200bc017003e0212732c5c71cc93cce03c807d07f93cc60e584829e5f042c72e4f2d8786385275fc365023a0f0c1fa41b983723afa2dfc0370b7d385608e8e149e5717cc31a4f298812379a793c4090d55085610a84a29e4b032c13880e2886b10d41494d3d823a0f0c07d45f78bee06521f5c0e51a7a0faa791c0d519493c861bd834898eb01f463a4f1f8052029278ec1a502d205ea63bc0c518ed3c6e1d88984917722e422c88ba93cf293422189e69e3302346634f13893e3c4a757c3931d5d3c5e025806904560942515ca2b10de0c1441e4a2b861a28aa78acefd138a2804139895a9e27080477f81fe9e23254c08789b49e1f117c4764f0d84de043407148c588be231277dc36507f920662118425102a206422f88168db73bec36d89d09e1709cc71b4f09899a11f24b1c1130216258a783c03f04013c1665385490c2a0ad2781c0b51e03022c04a4eff884610a4727482382460ff240fc823103d3bf677e895d04da255277ec26f04e2271a720c2bd1c820b0a77dc1b10356270221cc169087123a647485b89df316f42dc85c91ccb175473248e98baa03a2471c8e311d13bde01b803b12bd3bd605e821b04a13af61428e7491cb014424f8425084e0d7c1a6820103fe00fc0e180c51d7a239404249d793ae27ec0d389e893af06d40d589d69de704a41b083fc9de3133c6a74eef92c20ec44a84eed80f601e416248f78102020c16248f191e2116447b4eeb88b22342411c45910453ba640b8ee788b62072772c423084a072c2418081058939d621184291ce93b8e1bb834a9dc310b44d84edf809201144be4edd81723352472c11b1db5238e211842511ca116c4714edb89ea1404212842707aa0f4c1ba834a9493294c5248549141d3b66212842903393b5e24d84049dab108c21481c5030d3b4e51a83a514913b464d883a513693b3e1ca84009d9b01c403d80c50d593b2e14d896e9d9327444b3827114193b164e2842d14093af60948085038e070c0fe4c8989ea13b41b38c889ceb070c0c34dc3935626941388952929b28ec52183b113051dee11f84d28edf108c212808100fe12023b3c65f1a1a0b2a37fc367099e1136062838c8897148c6e14287808a0a1c54f43f998d20a4a143c04915ce3b14226804715960124573844b15e20fe457582870102020c07d8ae5005a034c0ce8a8b0dfe0e943b7854905862b6a143c3f915d6012457380471596112c57880ff089a0124573802f005a034c1a68a8b0dfe1dec2918ae5074a1dbc3b38549085a2b6c1438ac28ef7011c5658e7515b615243b783a515c91bfe27485210a3e3af45728ac3074a10b43b343f980922b9c0238acb08962bc4226811d06c203ec1fc80d30a42157428f8a8b15ca2b6c1498ac304e210b437f444d808e2b2c0248ae7129e25343bd811d078a0d8407d802f1cfe11341a64ec79cfe03e23bdc77b00922b9c762c3cb15dd3b0e2ea80e28ef7011c565804915ce1dec226894d129e1e7673f80fe8ef72bac0238acb00922b9c5728ec3190a112c561843d15e210b43b3877b07be1e72761c44b1d86046c2b74ec381f6112c016856f037b06f40ce4ec181a6045c07d4c83822e320a75fc16b03052f7e1068bde88a706ec0e484529c8f0e547234ebd830e0a4c0e284509d7709940f182e09acf11546b3844e9d2b10fc0e28c688a1b143474a4eb98aa615642834eb78176356274dc533198128de10b8a3703763a6a75ac3e30cf13ace298839518ad1a8620f86a09d6316046588cfe9d5f165467f4c7198e234a2756c52b07c216046aa854a9d57095c29c85c09d530dac25984a70b021ac435486b30c82338c2da83711a4e100a753c3471c0e3a841ec8455194a06fc01681989d4b0d7c1a74ea3823603f231bc6370d513a861a38545079d3a7e298858c8dc716f43714e9d816e08cc04a85c70c013a6e0628248873f1824330869504ee0e7c2a74e998cba1acc2c34e9789f20a2a74ac463085d19a6334869c9d27049c748c0c302cd3a3e6278cc09d1b098c075828c9d1713dc2b64e898a2e0bbc2c14de18afe3782743c5150b013a1623d801d01093a0e2ad85550a0d3a0613881769cff036406b85069cfb0e9406480e69b9712046e584869cf709940f182e69cf3038c15886170bb539de1a9832301ca177419641938886064a73ac11b037a0b02328c0b5006a011406485be80bf018c02f805b0ca20faa739c523087d178631d85e09ac30e94191832c8c53038413883a5051e204a109c2130495173e31485ce98970d9c1b28083010235841614bf197e2312a70ec07f1c3939c61b1834e8bbb18a42ee4e6f810601ec1c64e6d88b20cba735c565090933162538cc49cd30d5c2de4d57822e355a273cd0909cd036e06d85069ccf05bc0c345f183720662030c06100ba018c0bb85f10bb61734732c0e30016025272fc06100ba00340088e5e9cc70eb41fa4e618b92025272fc0951c3e039272ec0cb01c9396e1ba83cb069139662ea80e49caf17c42ed4e55868e0e0424240a181120282729ccc11ca3317c1644e4f8382061a662ccc50b0139360e181849c97030464346e98afe0bb6374880f0f960bb44364e49872a0e444754e478a560f841d94e458912330234dc5c10d35) (ReplayFast.packedGroup 6 0x380c18b87e509c61a9431f86471b4622747938d9d10f922e67fe88c089c7151c2d485af200a380c18b87e5115623041c98579200a14b428784e31b5622e42118fc51b9a32743e04fc58af23742271c579200a1ccc398850f09c6095c4028fc50f8212b40e88dcd0d623ea41c0887ca00b22ac1c988630a5a380c180850f093135b67298d6c89230e4c2484cb78d5212546398cb69b4714b41ef8da29d1f0084802449984b615e424c4e4581ae03fa30cc6190591341e1788d068923391424584911d1e1602286c4a70aea143c2c08dab0d621abc33886610a1940263048274a00f129c2c0500580d603ba6d5c41d1b5636021a0c341064d24061c983911201374635786a90d2a338c6e85003883e117c34d50018962361276bced705a1143628784630a193ffe0e982f11fde34041644fd791860c4c418461d9a2a1af434a84911fad12660968499080a126c24b861d0d2d39162ba86930d2a1aec3578e449c07380c46088c310623ff62968d731155380e4558e03113a0e4446088310d4a3fc63238dc49c0723042ba88310a5a143c79e887d11560e4c37686590cba1acc24c88631fe216046be848b1c06201224cc30504b604b424c4f91966a3e441ea864f089d3fee29386849d3f12c474f4fd78af2163435e8fd70d751a6e28783910d353fe62128ff788fa294a7fac21506f933ce1d48cf307fd3f861788fe11c413ea61b58fa89c8b39142c04ff388b6146a7f8c50f115621f43e084ad1f9934de2568d369de70f4c77983d89ae314ac1ef83910c9219841d98d7113113fbe1788e208d230bbc3484fed996237a27f5cc731bd53fa61848dfc9fcf02ec0534fe589da108c63e828a9fc7150c2834d0783a6341a7f0cd010d0d3f7e01f803d05213f761a385451acd3f6e5cc8b4502a22b427ecc4bf1ad938060968e01080111260c784489faf1a546658dd09fab12fc6604e8f9d1e1aa27b9c5b30b0931be6378cfe8d233dcc3484fd3985630941d28b149fa315f46754fcf873e1aba7e6cd370dd93f2e2cd82e89f930bf47ba4fc784be0be46a34fc584be3d727e1cf911acd31c663886ec9f83049c0b34fbf83ae08026a3c3171a8d1a6e295869b13113ef62a183ce9f7701a401943b587220ed27dcc16b03f93ede20f84b906d612726f9c41f1be53ed67d789889f67046c6684fb18a7e148412f8b3b0ce93a2e2778e8a8ceb097c33a4faf88ae31a27d6c53d089d3eae27884f90ad93ea6260849c8a1b152c1ce850c88ab013c0288454875700dc01d83aa9313143c4c44fa789360b327cac50f1f2926262958988890f020403f84869b6f17fc337820f098e06346db46a18a82114224cc57b0cb2197c34a8d0d09320b421cfc50f073d0ee619b83b90d410ed629583b49f4b00bc09a40db81b604d2701c52d1c053e8e03f807904913e860e3824882fb05f41004ad9974a2b645a74d7d85ee35f271cc07b1c713e7e18b8f9d83be0b9248ac4631229386e18b8e1a9f3714fc1e94f99838e0b0a237c46f0a7a11427cbc51f08de10f27cac52b07be153a7c9c45702e610f27c8c051068a00ca7c7c1c904a53e361c984049f1703141294f89844a327c1154ca399463e1e65283d89f0b00ac0534e959d2a12146344f8385860a3a6b1ce9f072a358c35d4e9789d23a5a6bdc1d91af53e0675180fd022e0a32218c4a90a2610c27bfce4105153df612f8d029a0f160c6808d069ef7116c2234407825a164c2c88495092613742034e4f8402393c0ff45f98bf21ad26b6cd6d1981342e29b818f1a163dea6fece891a0237f27bdc459088d3c3e2318f0e9e2f0aac296854c9d0b11e47424dd78afe375a70cc57f1c3133762128cdc9b0b129c6c243ed821e0fb273cc06d1e2d39560868e7886c70d8c72a4dc58a72371259dc57f16750c960288324857f15ec15f4651820a194274dc4b11d35034608480d09ecb04347b24d31809a34c2792c10d1e493c2e0d28f0a9ac30d546b04e7d821239f20c9c1ab03253a060d78e809cd7072c7354d4d8a5235327bcc3791a653ca62a18f289c6f069471b450d894a1432350c4b90d41396e1af8e5a814302bc050468f83761a3a336c57b0cd90a1e02182869eef15042d24c7d807e31f27b1c5411acd2b660a88ad89b0b361474d426384c63d8a1f5c10f07d53dd611f8dee9ee7343435a85849ebf14ec7af4d918a463642729c489091e394a1b9c21109360dca691c1c71a4503461d880d101ed3dc602281090b79374e0c18dd30309173e28f843c80c7018c02d809b0b9e0cba7b7c1e109453db605f83791a713dae08a85bc9ed300ec31785bd00120cb27b3c0bd1ab1397e72f80609ecb09c407442218442128a63bc1c918ed024604884a29ec7098401945f182d617c2698c1191a613d862a185a09ebf169c2cf4d8d8afe36327aecd03193a3d6e0998131198d3d6610a80bd0d71330e66184c89eaf109c212850109ea0f3c7aac35f0695111619b845b088903762e38f3e81b7037406d4f5181123d427a9c07f00f6059a7a8c0af012d3d3e1b0808486930d7c1bb83489e8f02fc7a34f4d86f23d2e05f80a69e93155c2a88e7e9e8f0ddc0534f458bb6185c15a4e59824e0ff2327c36907f9178607b85e106790fb61f68e590c9d3d0e63481869e830cf41d680fc9d873b0c31a4f3f8116025a79ec5430812169279dc1cb0109)))) (q (q (ReplayFast.packedGroup 6 0x4034291841d09de12a43ef888d1b021ac43548ce31c0621e47d4888908123a9c415863711213ea66c086b30b6a0f8420a4e038af20dac7d48e03080532ce2958cb2a03f0bc43e64dd9883a376268dcd1b0d4512662948498a03b07b476e4d79a01a35e4245c48b10790c2e1858311104d35d66718d74a03720a41a3882c9bb312ac5fb4d79a01a35e445c8dd89c07073c7014d799af2376644b900d0a4e148c28484a91bb20c4c4154d79a03620ec80685270a1235e4694501ba01a0f8c7028d1b0d81390e1868e42a02b12a4743447385e211ca721c5930b221254721500da036403429090150a4612a42848fcd1129403680685210702220a7c3cd410dd90f3e27784e91f0e0f3a80dc5211165406629988388c3b14cc30e50178a6235ca806c52110724034189900d202a1424290900111ad12f629984bca01f12c42c9500da02e403c29088830a464054254900d0a4216bc44a8f271d0e229445986af07ba19246cf8838a02f148445f500f8a46405425485210a12403c7e688b2a02b148446e43b98a6a0ee2809ce1d1a25404617582e6a01f148444a500d8a42237a150c459054123d61c984a91d610d0e1a18d668a47148429188f51191402e2998472857f338c63982be91eb23d4291888ea013129c74350058d4a199420a4cd78dda027c32d864119ad3fb67f68e8691eb22e447a8523115923d647a90038d4a3ffe3328d289e6b0f0c1274f0f8dda34be6978d9c91f73e8c68948f58a46232a477c8ef11f6116c47a48f19e1e23c2488c45f08b2244223bc51f0a7611da6ddc3610699344629f856c9497145c754447788ea3cd452584771a2215a206dc09101b535961fb8cc91b76164c32e84d5091235927fcc08d02693cee1b38f3a9fe72bbc0a88b609fe3095c28e86929fcb164c7dac6a50d7539ae26c85809b2714ec2d24439834a10e2607c0fd01f214fc73f498998262c441d28c0e81cf043c06580e68af7063c46a448b91c222dc24587cd0a1637343548ce313121bb444c448b93120db42bd886f0a5a076c45b88c31132190c2458d930ce938f662d82f302ea40243574e03825619d267dc8d51c0e22a24c4c8870af621bc2858cfb0d5e19844c4838108ae236c65b845f1132235470388a91f6a3e54291848a99f737346c087cd197a23324c4c6b10d5e3424330857b10de195c40882f90afe1d3c3a5898903be33ec7ad84a2931315ec437857f0fe2111c46a8ca103c63f744548989113137461ca8cfe9b2722dc095888706d6100c32e8d910d6636044664d4d8db23c0a683c2ef1021101e186840698a712ac7f94a0988463fe24bfc5031fc9205e2bf8cea8a3712ac28d466986d239aa314c2a70c5115ee07883af1131138e255845b0a3619a46a6448b85562042233c3931ba2160c245848d0d2a1964629444f8a82113a1dbc46311890ab62568d0681e30ab41c8839301e2226a157c17103410ab628783b71ffa38f4296857b04b636ac0788547049e138c20f848b148e16042d786af0986191433083a9074e153c2a5835b055e0ab4233867d0baa038c06380c901fe25fa271c4e30a1e0edc7fe8e3d0a5a15ec12d8dab01e21a5432c86af1b9a160440b848d0cfe22b46c98802902f227c4008d910f790ede7fe80f10a1e14b42a3825b0af60edc15e880f0556153c34e8693049e28221dbc3b7102e107420f88cb11a6148c637481781e2229c287852d04b615ec3498ff08d37117c22d8816876f3ff4078854704b615ec7ff824f11b216bc8018a4711a6380c2a0850f0a5a096c2bd86930d36191c22b844f066a03d41db4fff81e2229a7fec3e311713e46665867e9b27148c28786931b253c5e3308fb4893312646c0450d80ea00fc01e807305860a22236c46d0875126622d8f16854b12cc26242a1895e1312078c50f1ffa380c27183e31c7a12642a1852d0a8e096c2bd872f0e5a200c28687e306063ffc3df82fd1b2222b46d58d810c6e1abc457860d0cc20a8467082a708ae11440c685f1054a080414480f103b2077407680eb1f21143624c850f1ffa143427183e31c7a200c12d83051ffe3f243df4ffd893222d278bcd5519c118de6c086371ef5357e6af8ce08a1b1264287852d04b622c427183e3116a14346b58f169f8b04747634f178b0216146e684a705de231c4058d910f8d3b5e40587d5045e1ec2729c2ab0fa938f629682ab05de38f42a74e03875e22dc24cc3930a1e14b418284988f17096c3c54d938d3a34567d78ce0996f233423188da89cf15142734c5f847e089a1d7cc5f1a290a86330860d0a5a0a8414f854f0a9a35341d7818d08ae22bc6e0889a98bf0c1c296825b1b26142c62f8cb70f7612443df4cb79b26142c12d852d060e1aec2d98cb71b22380c2488d81111d380e6c886bb1b6b16cc6c088ac996f364c65b82ef0a160c1c296825b0ffe12444014da398ba332c76b4d93916a1aec62e8ccb1b6931be2368c6898bf0bc465b46578a223c5a30ec25b0af60e4c30e44bd98de12f2203c65718be101a6b6c1d7047e0892361cd0d0d86188432e83951982124c2024cb78a5a32da073cd9301cd32de285847289cf0d1c1ec44bd897a3302239c25b060e394c2c18cb71ad907d60fa84a28843107c2738446867f11cc2a2833f089d0976210825d0b8122e627188308493076c12444e3918222e446188ab200a) (q (ReplayFast.packedGroup 6 0x9cc40849cd885a23fe4e683a512a923ce82d84d111e523e64998937074a247a479c4290846070c81c81848f4f3b4c211842511f223ca3bac1290eea158c161808307f91dd6094828320b611e427a84250852109c2698c4b038e03147cc819d0032005c00e80331b461e9c38ac9eb088628fa141c47914a60a0c377c5630b510a0e23c8a33148a1dd4377808111fe0a0c38a48ff8eea1bbc04082bb08f22914519905b11fe317c142871498bf11e42128429033a27a424f81fb047e15ea47fc479143a1dd42118429030a41623bac479093e070c0e389d113f61dd450e81fb03d61f323bac479146629140a387148ddf11e45198a4506b200ec82d8425085206744f4804711fe07a4377905d18be0aec141826b0502259c4e8810f074a10e43ba80ad0109317e23c8c5ea0bb1094214819d08f227a4377905d18bf048438a46ef893e10940258c5f0ddd417624f8f07010a091c81c48ff88f223fc09082830852108c0c28a1d20b341644e848ff88f22914519871591fe259a377c7150f4e063c377505b88f2416c2d58a52a0b7403446d5059a09624ea82bc1c71f153b467688952a063294c51a842d13a5237e77089ba8917122c46f457b8af61fc2817ca19142a0e944ae49f7a05e27da815c49f0a0640c22bdc57b10793bc624f8243017e089a389c423084a0d9c77844798e26127c21284290396067481584cf044e02fc82984790ac215944228edb149e41561bc8412908b046c00c8d528fe721bc181883c8e27414c3f982b90ac2109421481cb033a108c3f889eb06ce353c82a87150e260e2c04247f3a0a615842b284250852072c0ce82bb024227ac42290551da61fca422d0530aca15847698844a0ab10942bd505383963d3a828c1c909053f7e21184291fbd413e4d481eb135941364708d0710dd412e0f887cc9da73b4c4b45049924a26a40f689a49f7710a421380711f75263e0c2828103fd25b64b6894302a2262a4c6c98d131e07b449150478a36411631886af18b53d76408874b0a06341c179886f1eba1f32821c2e905fd41064e389f103da24ba81fc1af0366270a201c36b080540f627a84ed0ada132c2b5503b93b2110c5035039893e07fa81bc9c3085a27ca81ac425084e0f141a649c1938210b44f050339eb60ba247fc3a5113123e647c845b11fd40c67ad82e69dc33b844d24dcb893e07f411f824518a120862118425104132560e28c9506d2372a410c81b08b22082817c959074a27ca816c1750f9940ae211842506ce353a814c9d313fa07b449e502793a6283c138896880fb108c212807d00f61202811c42511a940362118425201a233280ac7f1045e1f32806c45911a9400e21688cc83f3108c21481f91fbf07040c24cb78846294c65b88de9a9b26c44998995016a042c6a64fad8ad60da46824f19939628f42168a2c9af3035478c432f9af20cba7d3cf331f070d941c64f4f86ce120a795c24309a5378602b8fdf1bc134961b28d24917322e445f4ec3880232c46fb4ea78fc608bc3df4dd99bb2196a74dcffd0a9d0a0e14182ba9ca311e423d80849bd7150422a4dc588e23eb264ac03f192936e6026805107b1328e27c8ca29b570ec45b047258e4a1c9c0424da380a23d3a640cfa71901360e67184e119fd33d61828cf49af33cac19e46c3814a35646dc4495829a2b82168c3950d86368c16886bb092a33026b8c35f0699357e26d85828907109421184828b1f163c6af84db1ca1357e66084d50b1d35761838e9a9a37129c2c14caf838a0612320c26503c60ba231bc05705220a340e18d988c332d4c0a88ade8a470c3c6574445898616b21d9c4e509b212542448618874f015c01f803d051d0dce02b8e8d01d63934636432980ae01d401f803d00e63e0a02bc26b0a12148c80683730c6e14ac1c883df088a15e402b84a91b0236ac35886af0d5219c432286490cc2338c21783a70752153c2a58329019a043422d86ed07220ecc761833a80af403429180570c82118c46c4641a01a18dc1b9850907be14ac2a58d1b1171015e31b8445201a148c1b984e900ae0e04442405787be0e4437680570cb235c44694445a01a18dc1b983910a46142445a882f1b8a12a46c1864680af12e422240158bae005402b80e28a430f7c6b59014893303c442d43739abe403429186371172357480a86af0cc214247fe8deb0a5a152c22b84991d4e35e4274852110f61ac432085ff115e0c3c2278451066a06341b94deb905e357e80686371172400c6aec83b0a46403431b8ea711723574296845b1abe3dea6aec521110a403431b8ffd1d4e35e428488d30a5a22d43768cd70cb20cd43308d5d089d14868118d790a4213a42048dea97672ecc0cf502588c6116c46743738982027c1b950239136229c31b900d200622e25d3cadb16a205445d34fa990be03c44164ea79d4e3ea431b900d1172400c31b900d204320bc07888609f5335e47e38637201a22e480187e29d4f1fbc6bc8637201a3f1c701c86d01e220ea232c047087110be1958465085d37ae2cf8d01870216ba31bc8970a46222c6c086a918e6338c31b8d7910ba04b467e840109360dac27283950d2e22241808f3d10f1323e0968deb09ca1002343c2f10d0e2246680861a8c3f0c24096836b191e187c32d8890991f19046ce4891880a139464746379116225c2748d791f8e) (ReplayFast.packedGroup 6 0x10942cf8f5f0d321a2c1d18251146628bc056810f0e25065e10283208327046c4f083010326081422e8207129227cc05e8197001e071c10283011f420aec6be830a832f071c7cc858904a1064e51a89e1032e27cc0d383010236011c01b84f5084a318c519867d032616942fa85b90ddf02b405c863582ce26c22fac10f0dde28ba0c9c67d0bea18d42138e5b145a110c0c980131e81065e180811b13c2011c01b84f5093e10940e38197001e16842d286990d1628cc16183a30356169c517810f0b7202b4129825103d208ac7b68d131a99065e0cb8a3490ef06442dc4197838e0c0408d89e1008e17d401b84250d321a2c51982bb074606ac517810f0b7202b4268905710ee35f45168443032e0c1c433487786be006407c4191834e06ac0c889f28d2b1a540b38821929205444d8469582ce26c40a586948ff3392c4d84713808e06ac2dc41918e2628ca060c0c103220a6c3a4897a832306443848a330a9228bc3d6c1271a2506460c887ad1a26272415384f50a0613b4093811f0ada257c14782710ff11eb606080d3040a072451a84cd04a106460698205038228d406084d104a1034e51a87ad1466034c2118425106620d422c84d1106d034e0c880d28f5b108c21281c9099a1d361b3848083230a6c6ab897a81a70a9c21184250c22064414d897b01a60d4433e8a330873133c68240d3946a1d344d882a70c22064414b8a2312be2724138850309da0a3c0868ef70352011c21184250faa201c404821b129202c465384390c2a07a415a80d308b628ca345c423084a0d4433e868b146519f61a8867d06ae40d4516474d854e18440c8829b12f603043a4c11902cd184628184ed03f20a3477f419192be04340d489c902d209c40c885c30c220ac2384c547084610947848a348e0f108c212847d20a2130c11b89f28e0b05440a58a3112921a567b689948d17072426684808c1f0c94516457b83e238da22ec4250852081410681a113c110ce3e1845908ba3352218c7350a361b4a1d9c1bf1e9d097622d845911ad045e219814b029a2502007c00f0602045c3f8825d107a127c281874b060a40cc437425d893e012c027822a822f20f4187800f801e20f2069c4cd022d003e245857b0fe2034c007874f0766097421188cd11c212a411682eb0c361ac4337843109a2236a218c42511aa40344be43b3884a235429b8423119a238428984a90aea034c116800f05d6106c437825b0c361ac435786a90cde1a5463983b30592074c3e6823f11b64034263425d886200740a08ef109ea13b412e85690ad6140428184fb1d0a1eb40918f5b0d062db2218c25d08461094154847d196d0aa627a8423084a13b47d685688283109421481bb033903be48989aa81a70aa40a080ef01a60c720a0c14101a7034c00782f91021050606982a9001e15ec211881108621a2c46687050c1e0502382c423206e23320a0c1411dc11a2e12e850309da10c414746319ed21722307c0b9036a0974211842511aa23343a4874d201a10c422e8d4302223b12219c96f02ae2512069c8e10c1e09ac28b857504ae003c1758423084a2354466886f0952186c17d86b10d5e034c33886091b7e10cc13c83a1113103be24f822501de289a218c49f084a10c2307c2c704d6003c17f82a9093e10941d38431990a326a1d3c49f03f90aa62bd87f0822f01f47c740ef884a10a40df819c801f15ec81180ef001e284a069c811205a2332007c25d14020e9c00780d30c1e40aa069c25d01a628041d387072055034e2818a01084a13b4145828d190a243a007c25d0a0613b4007897901a6355c14640d381a62042007c0d304ba28042818423084a10a427680450536041c4ed819d0342088c0078c85034606fc4a389f10516287405987051036208422e8d4281a70974500842508520aa406989db0342088c0078c85128e27c44e3892f03da022474e40d384ba2804155826b084610a414d897901a603e403f8117030e3bf2069c26b04ba280427a8423085213b406980d51dfa264476a8187143a020c2218a17206a15b4485812d10ed0e9e026804f11e503be12e8423074e10c4010806b0dbe1c240778f1488630e9c7ae88e0874f408c2bd825d093e140c211842909da0a2c0b9874f0fe223341d38457195e2384254843103fe3dd4318822d11b61a2c4bec4af098d0e9e245825d0a0613b41d384f50ad240ac43788e105e21f347e485aa923325cc4c2844312f9244e76589a6921f355c479457b840a10942bd8425085208140d0832113b923ce4bc829b13b5213e040808305851e9e80a88da8e2b1c544d9477586ae0d545224715934e110c4dd42838e2a294a12ec25d05060a0473a428388460a0c466467d86b60d74517447993923c744f043a38252158c1614283850611ac4e0842507460e7422188d488d7109421481bc8747416c212842706be0e041a5439d945a10b44e5425d8506416c23c84f509da1dd412e84d30ace3e6409087a684bb23cc75e889920b616a42a387750506130c2118425139a0d6c6258919138e28640d8842d073a0e8c487884f122611ac2c285370cfa1abc3548c8b1b7e097412b817a9897273482d8283093e13440fd87cd189607bc0f889c29897108c8018926939b127c4e48a150402412c49948f38eea0a0c281842309da23cc1488899205e23344e689c912be))) (q (ReplayFast.packedGroup 6 0x53c49845e984363de449c45e786ee176a2f2c39d08862702168c53304b60b422edc425084e3d522e6c21b014905ee1b3817a88bb068c0da81b7036211744f740898846109404445bf816a3cbc70f8f3e88f30d5c653445d893e108c21489c3131e39d221cc0bd08b910ce23589d681bb03742dc442f88d60d8220dc0cb0b7d0f9e211842507ce120a1fdc38b00f90fa60da81ad0366274475e8a0c87cf40f424043a7817202d449543a3822604144c043618092011c4f1435191722232185c11114150ac65228f1b147908de26885ae832f109440c819704ba118c40e4235839632620cbc425103e20620c9c2fd030905ee2118425087105de1aa8f6a82cb0bc42c140d383d638da066c3612069002e005895f1aae0332067c4f50a02013402883d4819b25ec005895f02861c144d840c186ca208a044c4cb08f9018621284271ae100360dd821918a1002e0448a05021a038401b8503084a13b4006800b132a032c030826b051e038c30885d90bb627cc30286170182252402180b3194e0d4415a8547190a27840ab820912f61c1c33e8a32818302fc005899501960224502806104d6038428184ed051e00342128e55190a278414d897b01821d244d840c1801626540658089140a0184135800d1caa038428184ed051e109464289e1053625ec023810d01c6176c30b82b50a8e17542f2861113e6176401b80b902ca329c1a883e9146228bc08e83c307f50186005899501960224502800d021a00dc213806101c6176430280c1136203344f980b902960534518897b12920de472d8f79017e029c5168205004e012411b80f9194a329c261876f0ee9033604480e10c22002c4ca80cb140a043403080e30bb6185c2ec85ef001a109415a8709028228d4519847909a2118c77340c18112281406680c102822782066c0cd1392002c4ca80cb01122814086806101c617642e589f3126607b406340cd8186108c214818700fe059a063c08b016e0252030c00b132a0224502800d021a038401b84f50a02140c27d8423084a10a421384ed04e2272401f8611030e3b5436f8189052627cc0418a3303d2278449980b7008e3c042e485bd1cd219f45168ee316d9002e005813b1361002e00580b1018d002e0448a05001a108c214800b04d609c44e4803f0dbe06240f4893300c202540438cc701aa1c144bd40618b92173430380ce801b108c21281a3036e06cc51989f3099e1d32005c089140a043406681931446059401b84250852109c0bb85c90c06002c4e4800d0d1e278406982051ece25240a88a3112f63cb472d8a2f145a0d5451a846509a207a4125400d8112038428184ed051e2724502810d13e60e9c499803703da025473286cd001a01842dc400b8112038421184290c2227cc0058189052607a476689e1046608141048d591291002e04480e10c22281408680370a06108c21484ed051a05ec1588e550c2a001400580c9194e25ec33e8933146602540f48cae82f70b5c01f849f084a32144f0829b12f601346bc8227063105de0448a05021a184c2eb82b501c603a41f180c9145e3c8c4bd40cd8112281448d841b0bce17a430281771392033c13580cc819f022450280e10c2227cc0d9810d006e108c2128429084e3b540c48293030e28cc0f489e1010639a41198a2d04120d2c1bb8948819b022450280e10836246c0bb89c90c2227cc0d985e70c2617942ea810d006e038c07482b50562001406480cf019a14b428785bd12f61a4c1f3867d0d3a152a0bbc5e70c26179464585d5021a00dc0d782711eca038c15a82b1000a004406780cd0a5a143c2de817702f61704255866b085d064e0aa80c794623db44a44089946a022406389b102160c2c01b842518c628cc4f981b50172065c24f8423084a04fc49981ff032610cc3e2419183fa0bfa063c13b0615022649981910b8e17d40638949011208d404a40c787460c2c0c885d50096023472589b10216038c06380c9198e25ec03980f88beb02d43fc445d843635621d1c26b1cea27241398a15027e0c2a11ac1e904690c2e18589b10322171c4ca89330746392c4f943a3816e064c780430b932a24cc0c885c71e0607a40c989f3046b071c062825309a228d20cbc04708d627820c9c423085207a40f68e4d13910646235893313c2064c4bd81030322011c01b84f50a0613ec21284ed046a065c0408129024a28bc4d880b50b720d5476d860e846b02fc0618820832f064c4bd86951461064e08d81931446065c4f980c5126608d44a4821b014a009c07c4235832e27cc11a835102363e644f08047006e02bc07e83ef145e043c43b4235818a071c4224197893e08b41858227017e046c37789e1034e065c0238601006e108c21283a31362042c2dc83510cfa08d422e43a38236059a185c30b016e24ca185c9e1034e065c08d80470c0200dc18583a3046a16e40858634846b08b408d804d084610941a8867d1466072c6a78561010a130c01f902904690e8e0c98a2313c2011c01b8423084a0e8c2dc83510cfa11767988a328747127c0878a2f1e460c6433a82bc8617046c03d82c313c2064c511811b006e0c2c519867d0e26043c517856301fa0c841e186aa8617158451a419782362784102819713e608244a480f9004e02fc0524197840a064c51181970616166c51a430b838e38fc4f0803709ea) (q (ReplayFast.packedGroup 6 0x7623781b91f2d006e28a8d411f1900260cd801d00121b9438b803d003601cc03a82c280370e7c0cd80550012006c03a8199074210843a586e50e1614ec12d8303007e0a9c68587390d421584705403f87420024372801d007b1c2c3a2839f007a00fc14482eb11221e2a210c19b00aa00243a5873d063216221d0c19b0e2d0e7e00e803f1ce61cd20cdc39f003905e6559820d172901de0a88a56803b00243728077003a08bc11686f3007e1d1436984a704063fa417d8716803b007439e4077803a1cf43a286f30a2e11cc25a84a719861602038c15502ba2c9a00ec6f300aa1d2c03a8073003a0b140048071003601dc3a285750a2e1b943a0843b08ae05e439a846d0e4a066c39c870b0a5200f412b82ab0842063c5f483a1160d05e63a0843b08ae10ac2e0871708821334218803f02f1110621d845709221c2c30d8d550cad10ee21d87350bd6002400d80750882163c39c444180121b9400d80750882066c26345eb80121b9400d80750a82066c39c84c78e160aac26345c1895200243728dfd00120c24372458f8332114200ec0550e96169c00e44318da6411421844c7831e17aa248c4c7092114366048a7903e22f42263c03d007e09b41378b04892300f401f8bd504e62c4a02ac0550e8910ee01f843a86530bc42c7405580aa0ca4385446d807e11b2239c0090dc90ca619485330a2a0024372872d0de60c4412b8490873f015c38f43298652015c2998515001200f401f86e50e2e0c447ea8c6d0d760bac7b9432984b60c1c299851509221cb213cc2570c2509de3428cbb200d05d625883131b09014e6398c4f1c85002613b81750652002436e81d700aa014c385873d0e2e1d146ae8cbb04f200fc68d82eb04010ca613b817500aa014c369870b04f21d14194853308e509e628a874482eb09dc01f86f3073e05d46fa873482eb1d143698175083a015402982f30c361ac435786a90ce2182462c870b0a3a15dc29982570b820e8413c439f84ee014c00d803f03ae1b7439e839f0e6a393c0fe82eb045a1d1425284b11986186a1cfc03f1be90ca65f38716858314f4238856684ef015413b80530e8a1d042938d730e1d09de0298741075e185c3a2874100a6149c13b841d0aee131c3798c5b05e60aac12b8fce84ef131c02987450e82142c293857700e601d428686af0cc20ca4160839f0eca1c4437e82ab05e609dc2a7439f807e185421d42778c120aac12b839f04ee0e9450146158a1a1abc33087450e82142c029852708ae153430a86f306531d0401f83291ce61d9438880f10e3914363a284c7095a1d04285858305d614343a284c718b61bca263c6d30dba1cf40eb80530e8a1d04285803f0962129c0fe8f07045a0bac68d86b10cde131c22b846308761cd230bc3290e2d1856155870a84eb0aac12b82748653097c1944613883a34d2307c1ef1799181e25385868c0b33f424d8c8e8bef055c59845f5971a09cc5cf45e196d62adc595405380a61d2c02a853b00e601c42f080670b420c040b389df05d61cb438587170726096c09685e98ece10022f0c7310b4e1cf42d385e10e421cb43a284a70d4a3fb4323812d0e2e3ca43858da10e51178601f85e10e5a1d1428a8ea88bc31e243d4851511ea37d43cd445f894e3fb219cc3371885014e3a0805300aa1c5c078870a80b714a422f8ce080a7014c02ac07700e601d4038872480a71d2c18b8de50e8a22e4385872d0de6016c3a040158a163ab2004c2f71789001e19180650c76398c19c400580a6002400380050006015413980151cc1086610c82508a933a0472b8f248467082411940ef8fe2017618687da80b70aac6d2405986ea176a008c3a700b2002c2f480b70bea0d7c030801113ea26a44ba814312b227dc0648e76802317d41af80610bd202bc1d380ad084610940bd80ef00220504643896f128a26d44dd89a70e2a26cc14e83b1135e240c10d8ee11ab207e475e8148802303bc2f480af074e02b4008800d190e2512008c0ef02f617d41af8061074e016402e805b015a002c2a48c87136a269c38a89b306460ec419e85e10c7200442fb454981de0e9c0568c8712dd03be0bd85f506be01841d3814101de181427a84ed0ada15244d54605828205ec1af80610c0e050c3024549884a26d44dd87150a922142303c1430c2103be0a080ef0c0e344a1afc4f50a020d7c1ea4607828205ec040811f1db6184403086050c0e002c281842309da26044c2895112e225dc30186288c0f13b427a856d0c0e183c30989e905362832309c0f511c5183e005842311fe0e947fe89671dde10b4482460794160a6c4f24605801613b427a856d0846109430788ff0c0e18b43028a448c1f140c276828f0846109442088430fee1794764460780160e947fe8eef108d1816216884c8beb02b47e085f48c07002c21689c11d8a0a6c4b845f586ca17a405b80af074e02b44a289a90bea0de41c684d1137917d61d389b686bf0d7c76d45e98bd224d449083a7124a17d409d89228beb055c2f3891c8bd30e9c49285e900b202b47e08921123e032400588f91ced17a61d3814312490e9e05a80b1123a0e9c49085e90296248a2f4cf6d12710e9e05a83a702f624ec058891d001a24a42f38935088617d40258d790bd117d60058423084a00fc3cb842d124d17a605a8923016a0e9c058891d0bd2) (ReplayFast.packedGroup 6 0x5be0b781890ba310a428343f987f21e720d7c1af036e2f3a181c80908b2201a050c3030ba20282499c049008e2cfa490c04700862a4203bc14b00ed247602781bb010917d62fa826f04e22e3a48dcad702a62a52485c90b16f9243e4878b7902ba2c6a489cad516fa055c5a4490f82b6055c5a2433386661722485cb9d02962d2243bc877152622440a9859b15a1215642a8b788c5b18b45718baf02a22d5a199c62f066523a601b88e886bb06dc1ae4907821a042c0818b288eeb012c3ba47978cda1e5c0aa815315192416110831892072acc593815d1731216642c8ab3015e299a47fc8e311eb23d40a8814b155d23d659288f3829a2a7a471cb71157a055c59948d5973a2b540a88b48912305445694017802e04d2074c111020a2bd203ac0e900ea176243bc07102a22d1242cc0b50162297242acb99029a2b42131c07304c5214e11787ec90a31b9c11786d6909b2ebc5c2814d15c521262428deb0109211e2af85ae908707bc04d484183da026a41fc0431535208e05980b714b103de06480f690431f0c11787e6903f158c2d7481d96c6054457847f9903a1fe4542481d82a2055457b481b885a07b43e14479809211e21dbc7c1045e1f9215ac3b7056902560f7809486bb0d7478248199e9203ea3fcc1531511000e2e3800301291fde103820b150d1f5e1e580fe8f67046479b47a9898616aa3cec79d0f5206d40d38bea8f531e745ee81ab17fd1e760d481b703662f8a31ccbed034e3002198c5dd06610f261e486388f370f846cf461b84ce186a390c3930e411e5e58f8b6b02a22a9a345c30f0fb519b6336815b029e0564547466d8bc205340a58a968bef16542fb814b153916565b785f7157514360d781b317a113862868a710d15135e1f085951ba1127625681d10aea0dac26084d7093a196c3588cff09b2373226bc4e109ae3ac22c9c3951a963742164c2f103a612b46af82c888ef169c23b451b90da19b441d42d1825a0b420dcc5030371007600e83930d4a37dc35d86a90b26338c708401d8726361c2c5830106260c346b990171bee14bc35886a90ce2338c66486ed0256209c41c8829105a20d46c58c551c0e00743fa87b508ae146c419462b9bd232c4710432983a60ca2004c04b00110cee191862b0c5e39b419d416d82da060a3c5c0371df10dee05d8f2106f63e121f6c3b101920fb2093c12707e917de0a685f68f132a8c5b3815116350d363d9822f0fad00be192802f06991dd605e80848ecf013c0df808482df05bc0c4451d8a32147440d460f8c1e07ac0f88a768c1f183c537469784b6074c34b476583e210b43e1474d83da29ea3a5c533053d00be017803104d11d2659181511559020e041807f07e916ee216835b0b751d1624684d907fd1d0628b82ef20151cf6186812d1ac9098613081848cf72d847518c228b87116428d444989761122234c50f1d350656155852d0a9d004e22184690cf618cc2e1833b0026065239cc1c503960a3a39ac57311991cc60e381c304051cb60648f0c8e5300d405b8ca688e70bbc23947258846147c28347219ade0ea22c8c3a90b22164c32e8e128e3f070414546678a660ea432e857707260ffc249849719823fc435d43a98d82241c1d486b30b22164c33384d50912160442c43a98d82403c359871f0e421c9465685910b261354244858107522152392c6c11c2d1c8636086668e3f1b0433386c10b261b0435984890e3e38342c8471f8d82336c42943a99092290441f42f78752153c07082a70519060617b81db0302080238ec47508951b665328a81076229fa1d5c51507260eaa063c0b7034e1b6406345ef9e1609cc2f785d901c500260048d248e2f00247ad4711801240aa387c0091ca11c2e0048da288ef002423b470980123f0a383c0091f611c160048d3084c7002413146fd8012348a379c00918ed1bbe0048dd68dcb002470c46dd80122cd2369c00916751ab600486ac8d9b00245b6469980122cb2346c0090d191a560048cc680670024019408580120212348c1ef03d6296a003c353000d1a2e53e81ed17b11a162be8fe28cfb077c2bf8f890456089404686830a063d62335c2f9051518e628084f709fa13bc3ce463580120d94687462d9a3205740aa8b3288cf15d4233443b824a10ea0bbc04902ed18a612f8de08c37141465144658072119230bc51911e90dce01683728c2b145c71e46138a2a3f322f5c5151f0d01d6024807480bb0c5402e43e786ce0f9a0b2c4ad02c90ee625c83b88b9b015c64840e38206038a1cbc0bd0b9900160f8800486830e5c1a045c180ae365a2c7c0571b19152602b8e8c8517015c145429180ae0a42146c057051913fe2988d68899b015c7c044c78a2e1a42248c04f1cf1038e06480e2886b015c21a447f977a30dc0aa8aee88e716cc62e82591d12123c164446f8012127c8194233834e3524119446d89d213bc1ea444182aa054c54e416982d21522147c057051d10ee7768166886302ec6434421823603e407e83cd1cfd10160f780c687432f6c053439f80123cea03ac35700e9037601a80dc86630c8c1a98330860700d405785b085770cdc72341e1801231dc267847e837313fc675419b8236303c02b82ba80eb00e4712407383c2028c04940558c42343432e86b5080a12342c3403d801200f201fc009018a00f663b8d230ad1))))) (q (q (q (ReplayFast.packedGroup 6 0x1441de868508a20bfc131828888a337b418c42b58f52130c11e82b50aae15f409f83f1181e178215ac4c307de051c4af855718d20e34056823d0f5215f409f85630a7e24542cd80e90946255c1358289043a1e7422889211046098456c835b19560ad24abc2d505fe075c18c49519a7225067f98bbc92670de411e4093847a024a48ac5430afa3f122fbc12b0bed0b4618382d08d2f15e47db4305860a1a5a481c4a705490dce17c837283cf023c0f340f7820603da237c50308dd23ce25a8db68467011c119403f86ca00fa073c03701cd037605a80dc8e13151438445bd95a22a4c0ac8aa2800300d42de85c9012e3d44045800115551fce5cb8b4102a22b2a038cfdb00e22a4c0a98ab28abb1574447407380e61a52077c0ef00ba1fca447c3f1181d0fe635a83c506f908f605f8f82835f0fe40d741e7843e079a11dc23d0476021243bc8471779216605f8d58908f2e2c0a58b60805f00bc127406786d23a5423e402f80ce00bc63248419bda0bfa41fc2210d71208e4a88bba8bd30e4c2f446878d0e216240ec84117351e261ad835718711c5e0a68aec8d6f042c0888b128c3317dc5c542db92fa2e6a154c57d04a509c630c8baa84a7141c16d80da82db1adc138406780ce093a093c81d177d02c605880b514bd019e261802f0a760d941fa8129055231d404181270afa1c5c03382531bda04fc0b642a989da1dbc2b4416d8a7600bc0418127025615f406d84a300ae147c0b6891505511c5e29d802f0b42260409383190a7616842be82dd0e2e128a154c4e10f761f2c7f687be833f067c15442b382e20662093c24f0a7600bc2618c751f0616841b283f50246049c0a4857d13020de475f86b509460b541808129056637b410e819f0f6a20ec4178957104d067e4718ba716ea067c14d88f2856714ec70542a9907e238c5d3819f0a1a0acc0a6835315cd094e2be82a91bda094a233c51508cd1ade4c28b0b04da2c0a35ac4ed0a0614043664117822e25b2343c0b9104517d614e829b18390a5e5ab8b41052e2d42248c7c105e620121bac21b187d098635b8229926605340a58a98833f2abc0a88b2483171e240c5814d02962a4a0c5cab302ae2c9a051c21f0d7100be4bd8995092215f42618229005e04ac1b28c750106093c423881f0aa2155c6c98c690602067c09f82610316036c78a87fb0f62028c7f0880e833f15f46f382db05ba3564650832506f9028e42e88970f761a1c447402f84522654248857d098631d41b28847103e16bc4c080831f820fd42ab8d93023a31a40178377033e0c6405186950441067e22784c304a615f467480a50d72067c01489b7030a25444be88210c06179441a402f89860d9463a88470b5e155c63489950452364c18083f5023a124404185511f82207c2be837d00c2128c1ba8319043a1a84192802f04aa0bac2fb86b486eb0b540a4402f805e31a4130434d9cf625d2114c995092215f41ed84c30b36165c4a0812b1c2a31d44c08083049e211c40f8fc104a6155c1ba8379027e31a4130818b0bea036c24f87971e2a08a45e18ea7122a3fb41a645f5825604cc0988cbf1d7600cc193838f0bea21dc1db8ea71a3a10522fac4c30bea240c5e183b71d4e19e41a649c19fda1eea4a0c59b132a31d47e0894093631a9433249af973205645b349a78ff61ffc3fa80f11019265663a84c31f050a2617c831884c30a341308288931f380c44b46958a06140434a498584e209cc1378bc6930301bc03583f4892312444bdc1230d5b0d941fa4491849e124426186ad18ea020c2ab85510ac625240a4897b04a2339c7df8611130125ee356824f129205242ab85510afa40e467280da89231ab4261859b049e020c2b1897b0a06127c81c8f1309220a34091863492f7093c2ab85970d5a15f41b2812707ea327406d81230291252663a8fc08d5b25ec27a89490b4a10942138dbb098631d404182fd0d5a094410d837d1f0525260418c750b3625ec24f84c31db20bf43568251129208aa41fc045107d19b63ce866d0b7926062be80da8d6b245435a497b827e093c2a8857d12f616946f68c9d063125f65a3814b16f525ee63a84c30b3605147c189419d7e0de42f041af835e25045e381b117fd1ad64bd868912fa0b2c68686b50b0e234c15088ca92fb219c150886492f731742d982cb0b0e21b23bac1c90ee925e6103820b1561241e0888ca890a7127c10040e981d2241a00cc8530f91005e00c801692eb3e7c0cc468b860a1a2a138cbc917fa09c458649718fea0bcc3da402f8afa00bc1be4915894e1294465481590ce1164432469b8fba08bc3dc446389861a6c23188148beb17d457c8afb04da2bf2488c5c91ea1243648889151219106e085841a805b00a4016495f806e00ec01a8a608ba33d0c73385d0907f012441f4907920e2bcc0838afa928f251c0a7814b1689251e5bc8153163523164a388c511911f4623187d0835f25040d7495980563e924a8cb8902962d7a495c8df20921f0a3cbc00b040624ac4f889fb0eca270a2f0c7970bc100b601681348d2b037c34a494986ca0de41c6494788c63baa490c045124124ce5548151164119b602289328bc317843368aa102ba2c62448c14b02a62e0a074c10b01d121064488b4686670d6c2168333108125060da81ad03660fe45e941af87f206ba403c0910065) (q (ReplayFast.packedGroup 6 0x3c3d682f907e20fbc09f8381082202f413042438afe223a0b0c03d0702003c00b80e905f20fbc1f88411017a10443d6847e81d315fc5e0403d802e0bec00b800f0a7e00040b0824b1bb6379a00bc03d0a7e01942d385a1001e0fc47af8d1307863c9c1ba83ef06320904121801711fd019600082eb0512224a01ec03d01d20192093ce05104d03a61a080e905d637dc354805305d6049a074c2eb01d223ac203887081d321b445a864b01d1019601e800f07e20fbc44c82eb0e9e22dc470886f00ca04b431587cc824f21b4430819f1ae6216c2978a4110cd01961228247010900f6000889305d6000446c8515007a21a48058836807b000446d400f8476003c7af83c3077614fc2d385a107e2134c2ad847b1d260aa400488fe801f003c00088bc801f003c11d857d0a7e00f42d385a11ebe0b4c1dd8e8309a500f6000889300020f6c46c90051161003e11d857d07e214fc000800f1126169c2d08f5f07760f0c269855b08f63a4c004825311fd003e11d857d07e214fc17583db0676169c2d08f5f06020eec007806509a63a0c12a81270f1a00f2032c71900c90cee00082eb051321a446c88b1025a0e4c761423b82c20a2419d82eb04760e0443c433b82c20a2419d82eb116a37dc3548c4f06973814417433b82c20a24175801d06761bb432e86c11b8e20ea144c89905d622dc47082890bd612a439a43419116217439e889686770e0400e888485130e0444342638b0e1d142c2423b9116067c44b422d856e0212114c39319ee1bb2109c70f09a5067e6668c670b0905a66ba866282c3000417583db0133236444988db013224246b98533109502666fb86a919c622c404c8de9029e19e2086c3931c12315a04cc6a50d761642032c4d3007b0e2c387400f9ad637da003c4a90f8500061758001007a07e400784c30b5e0fc4062836509ea14042268065081236e437e817b084a10a479e868f0db60db400584fb028a04fc0a380a307f203341cb821b000e021c125835b03d204341148099074e172419d89b2821b24b4491891f124e05a4494406585d6000401e81f90f52003a003c0071375003e2618365089a05ec2118425045a3c9c00784b114a640c4032817b08461094276819f00fa01441418798817b012c05e8c9f1a7630fc3ba891d005608ec6e0834b05fe186c341406580ca2432049c14f186d019e25385b6807b3a4c261800106ca11340338f3d0b5600f404989330c59024e261800106ca113474980671e7a00f426185ab027e21da03ec53f07e200fa033c093098600042d5857d00fa019a049c03d1d26130c000813f068234b40fb80678426128a032c4a71986181a01ece93098600041b2844d0786019479e85ab023a013431a81c1078e0f1422980c50de6019c1fe803d079e009c7fa84c30b56029423f406789d6295401e843d118901961e283c3098600041b2844d00ca092c033807d8afa07da033c06504960bec18f406584360df2000c13f00fa130c2d5800109ea1404281814700ca037c04984091b72028a032c07d098616bc0008147028a0fbc1f8881f09da1094033800b00760eb41e180cd04c608f4004836d034605844d489251376254c5d889b3135602dc086806482c3001c005835b074e00ec2118425117605840328a3a800f0e9c005803b12ce28f4085800684c70004261807d0b5613d41e185a5019a01340a3814509da10940338501093e13ec2118429075a0fe43438e6f033a275c113831905f60be40b7892b001600ec21189650216098c1ad8065073a20844fa42638e2e267a033c55f00cd08a6005835b012e17242eb833b140e265c4e58f2512c1067e27a84ed08d615a2049c365093e0e340498fba80fb00040a2807d027e26844de814b130d01f6000807d028a002c01d83ad019a051c4fe8a53137a25a451f80b908ba1e24085806480fb04fc03e40a389ea140427d83d9028e179c35a407d89860004212876f06d201f43b38423192a19a40a38a0f13d6274c4d08969205205a2000c145000101de48785bc800304fc00084c300ee16ba000c4c3000201dc1b4864f00fe12142a2811d1e663e9c1b18cd9033e24cc1ec84fd014632820cfc0770002193c08e819e81d304b439040778002156c2af83f100ee03a4000813f07e200242af819f898623d41a040e98002051c09f855b0aca157c0e281bf01d2223c4f689a312d628444ea893f02d103a6000855f098606fc0e2814712be04fc2b2854701d208a40cf42618bee1d242ca419f8d0e21dc13083c1033d08a6737807b00da156c29f893306ee0f6427e850509461ae439c86d31081062e63e82fd0525049e09685e880ef0f0c1e38a511d8d000613183bd09860d941fe811d02023e9c1b68e59075a04fc2288687050e049c1a08619031608a41448077078206d41ad800088a3130c4998876877b098c15ac4c30b5d098e0a28263056a0f0c2288bbc80cb01242dc80650be618ec1de40078092001a228c2b5078a0f0c1318147075a31142ae8c4d182a1e24228455d82161adc4b5855c88a306d405c804912be16c42dc86330be630f41dec3231cda0cf215ac13f04c6130c15a834190ee24cc47142b584c6130c144814b02a22abc05f89331122267441f428989862c940a6884712662a7a131c1450aae04fc3d4857d056a102479e838309460d0441f82d506fa) (ReplayFast.packedGroup 6 0x3ac17643b990c61f0417888c0873f071c2688f8a83db0e7c05f8698818f002c01d8a1913221c5c49789c713e2276c1ac81ed008e031a140c8530016108c39841cb89ea140427d842309da070c14085d0839319cc1dc81cb001626d41ac8ed112a60fec2a384f509da13440e4813f1e26239415c89b319de0fb44b74673839615841dc83fb093e108c09f81ff0e8a24aa2f2c00b084624bc4e3881b14390ee60e5856107f613d4212842909da04fc1dc80c5038e0e8426881c904a23c4c47282b9037a33bc1af85e5129a22844f38a3a8bcb127c7b68df887730fec0e5813f0ac2127c0ff87450667108c3cb83a7084a19cc1c083330bb60e8c38883b90e6e1cec02785e48ce7108c3cb849f03fe0e9c28185ab06660e8c38882e1062e214439f4333801628644ae892f138e28741d28332877310941d187110e5e033c1c0872b0e460ee439d43fb82921cd427a8423084a13b41fd817b03f211ac55c86db09a20e840e481e905fa19cc3188ed111be1c544764673838e014403085db0ce63cf2318c3a7001600ec21783750b7219542ea88f9123e3cbc49143fb8e6a002c0e585610e920fec4da898b1da226ec49283591e7e117431843fb87f616fe00589651486266c2df893887f7158424f8503084a10a41fd82e9032209ac14081bd0db6016403ac00b007610bc1ba85b90b8e01d404d80dd131901d649388f9123e24d403a893a8e930e9c4d480b7124916fe1d285be87f7166c2d583810821072e27a8423084a13b42b38c890396353c1fd8381108a0d7c2068a4e8e8b10a40e18dd28323127c73a819081df03bc514437586ea002a38bc9ad02262862232c9d308ca27aa1d1c5030522127c0fd82ec86171c5c81f81ad138904261d18108822b045418589b480870124021894a8e6b258c788467389ea13ec3398ef50d691cc64d289ad124a1d944dd4115822a044c4d54349869226da38bd03f13dd04264da810912dd0116023804512e5116e39b874308b61cea387d03120521f0a379d05309a518e6037806d090517762ee89ab020e25ba2eec105022225da24cce7d0bba358214ec3791afe128a14cc49911050a5e14b8299053913ce2be84a2877713cc31c4203877605540a78aae830f080c65e81868beb251c4d78b2680fb01f42fa8ab502ae2ca22fac14d02962a521bbcbf50bea2d5a1bac35306b228e2169c37706ea0b4c5d1461b881a3d84208420b8416186a23cc1ab08f11a1e343848a853b0a745f646b791ba203c155883a832f2824813819689d702c42758a6a8d570d541ac8c3882e305c47dc463b917e18ec40246878a4e4062341c50507a9082e103820a8cf32fbc601820915b9006600c88d68cd313a427783d2897b1f6472987ec86ef044c1bb43f19062230c45584bd10f90fbe1f883ef0109082e1058ac48c97076436e463b855620c2315c86b0556209a007c00f110508ce05982328c372f7c56746199dd2235a227c12907e9005665980150d3a12347c8433588ae0cd422788668bef233c0c787ea832b14440ca44c7898e1f8a13bc5270a1609da2f9cea7116117a61ca8393111116f63ff8895055620aa2ddc22f0fbd14e6401882f055622ca13cc53904f116de2568bf68b6322247d488a481e320bc44580f11165165611787e08ab7015c2ad455d9c3a1bca2a5c50b0a95156e116856a860f0c1c4174557931e237228cc5150a2e1ffa289c4f90ad509260ef8248876f0edc45e439d98360e745aa40a1808602821cec29b17e50836105820d17c10d8e1b1839d17590d261a4899a89e706a40d98be489d702c40578abc802706ac0094495918a231c81288d6890b140c7ef829083933e2c82b81c90ad9114e4c5815b12890a261448896858b1cc4101828505890fe61fc83c702b22a72228c4ed09ea15b2049c0931779037e73d82d903ca037c0194407976e053c61843f982b60f1a1e7c0c3190d0d8e1ce8362878f2b845c1815716a90d260a5898280573d1c0158348878b0d6c1a98c40877b0ef40a78494877b2e0c0aa8aac873b0e744488b2287772dc455e815b175d0e8626885aa873b053c0a58b54872f2b845aa815117590dde084811516510dd6088810516990d061a08bd70e9a30121b1cb6f02b22cc21aec4eb09e615b21a0c34114ea07c45e5434183de07ac536433b822a0d72169c107165d0b2628a85130a2e204a003c4ad000d0aa6154888907c62292154c3e107ba2252144c7bb05e22172129cc5d0b660b22116c2b90459091e7d5828a848b1c3c2b3424387160e2404241b1836216ea11ec80305e61efa11dc5190f85084e460886305de20120b7cabb02ba2cc20b0c9d313d6409c8188f1c81d31fdc58482091511033605f83a0814704a4668409996b22d8c2218b40805b00b44ac80d5100d01f658e8aa502a22da2032c0b9016a29da00bc00b06b60d4c51e400f90520aac3fe40018002003c2d3823a801f003c0a2813f002e00f6026804b022d005e000800f09da0fc41c5807d04250006032800f07b60bac00082fb05f2140429f842309f613b40b78099093e140c0a38145027e0ba470d824b007a166c6dc80a3019a005a01ecf270d563e0c11e83c300d21b3200bc00b007627e44e78965147626dc49c81ad021601241a9901c801f00f400b853f001e169c07485a0817b0e4c679400f802e05842ab8243007a))) (q (ReplayFast.packedGroup 6 0x7b411b839f010e045c0f6871102f600f411b8185090a01cc7ba83810632186a0c2ceff030907b6043814708d6045c0fc817b00b200f42118425046e40c4769828311d906a60e38e4083232494491891f074e106a0c2cf130201045e06283650df9042601e84f509f63cd46d48e330d69021e0c88143010d025e01e8423084a1f0c12e87d10f9d021e0c8803d018206443a481a9093e07fc388803d001600ec2118429084e042402c837503da045408b85af09860a040c4818518fa09ac07581a306c200cc2dc80870b8e025c49b893b067624b2140c49f03fe002c01d84230f2e0c2c2f281b10f8633540248f1883db06440d48711027a042402c83750e92127c0ff800b0076108c75e842f00c21e5c1f485e503620d7c0d584c30472335430081130b8e266420289368213127c0ff813d007a140c2118429195e414c1d98108818f0bb406341c985520d02030c49f03f6108c03041a9828e06460c881a9039240e404ac503084610a404a8188839306a40c88711093e140c211829103f607220d5c03d0b5d045e01e8423084a134c08b4191832200f40d481ab035206440f68281027e0c0a140c191007a08960948efa83db00f41af81ab9b52064a0d4c03d03220da46d48482832306440d487110356127c0ff8503084610a41e7828d03120f9c0e441cb807a0af20d5c1910e22127c2818423085206ac14681ff03123c540f641ab835606a40c8849f03fe1d14199828083570f9c0d4c1ab03221c4401e8425084611f43798f4f038a3c54281828d03d906460d483ed00b20dd40a287490e6a04fc01e800b0076127c28184231c7616bc1748381071601d4181818b0f3a0d8411285b90b8e0fd40548453029e05544a140758e921cd424f8423039606440fe892b04d610cc03a4303893e140c0fe830287eb24c479f899287db06a41f3c03d01110c0e147803d093e140c71d9042835306a40d5c4d300e506a602c81450e9200f4212842308fa1cd47a781c503460ecc261800b00760dd41b089fd205233520cbc03d0a060a3c0cb4117892a3fda039c03d1da601cc50440dd838e00f427a85010a0613ec2768e3f1c661b32039c03d084610944788072812b1d141464073807a108c21288ee807b00f47498073007a11447a983e680e70f3c01e403f9436002c2118a4d12721d944e7403d812a00fc039803d07da157c06e804f0282014400b800b0076010402680110bba16e42ea81a90096045a0d4c051009e01342818423084a18441478f150de21c0438186031232283450e872d12cd037601e8303024600fc04a80730a06037414581c10c6905060a081b7035627620a0ca0d035227a206ec303007a320c04a803f0282011477f83ed0abe1b6c2ee807305023c4c24f8503027a0b9c176800b143a24bc4c8835b01b90c0e01f8095007a0fb42af807309a21c4430888531e2a140c1478302822f04f408b43ed812a13d4276803f02f615a21d1c71105d90e7e75e81bd90a6040201fc095085210940de84ed007a158c0e38565025213d4062803f02521c2c21282830e7504060058423143e294c49e876513a50256039803d0a8e127c28184290e9207fc080839f0abe0254135828d12fe0a2c09e89d71ba601b407586990bce005c1b083a306c2005c4eb8749001600ec21283f5120e27bc506892d20760fb21fac4251352249438a83ed83de1f121d1c00b007626b44838a00812b00f41cf855f00e6127c0ff8503084610a40c487970bca0e8c09e8094874701cc080803d073e157c214849f03fe108c0c48f150f2e179417686f50e210e7e0398101093e07fc27a8503084610a42768569195e0a2c1d1813d073d0e8e281828b093e07fc78a84e10f610406039849f03fe00f42b1856502010c0e211842510160bb41818a1c873f0b9c1a4c2ed143d07263cb82ed0bc906c60f581ef124d04063a2835e80e7051c01e84f509da07241b28001020205ec062856909a2113409f808313020fd4128811d00e504062128427007a00046dd83650392151c005803b073e157c00b813f0e920d24017808313020fd40c98101023a3b6476f86950cda021c2e480970361064e27a850109f6108c21484ed032617421cfc03d00020d24632839f027e366c08b439f86f210321a4c03d000204fc1b283f5073e047482a83488363249c0d8893a8223042c088895a873f13d427d83f51302047435a435f893e07f4211870e839300f41b28001089d034e4de89690836268201ec03d027a034a01ec03d03921144281828d1daa3c541f3817b00da1c440f6c49f03f60e8c82087b0839304fc069c03d08a2127c28180d305ce0f9c0bd81bf038a07fc084c0c705160bb2021c043001a0d82069c147029200f4228800b0a060f9c0bd81a3038a1ce43a480d3136a254c4c58ed11b860d6437c80e681a7114481e849f07ce07140bd81fd0a061ce427684f50ad616fc24f850305fe3f2c2d5403d839204f401e4061934a237c82787c2807b01840e48ebd028e214c01e856108460e7c3cb85e5093e140c04ac2e705d901860e481471d7a214c01e856108460e7c3cb85e507d21d24212842904d603ac0de8d570212002c01d8429084e0d7c022806106ea16e408b85c71916012c0198087012a249c0698928807b072475e814710a6127c28182e7024213d4276856702f611ac063803d03da) (q (ReplayFast.packedGroup 6 0x6dc4898b4916fa056460684311802305414d8be504463de20dbc05f02762e720b1c26f1e8a1cb2094c3790199042e08c8e9080bf017c0af890b11aa3db460a40e182521594327405f982a058c1928c13066e0f2c608835500920ccc08589ff01c22df409e8b1100be3db456a8155181a354c09f8c01181209bc0db83bb0a1a17c410e80c6836f00dc47483e3120d017e1928c13066e0f2c60880e116fa04f4588803702c60d54024810b00be1b8a0b1c0b514f1017e1928337075a0f340b18c01077606dc2868c17086a15ac60988b900bd058e1998d5281c30c9419b83cb18220f341d68333029a053c56a8c0d1aa60cec12e8c1306aa0124070833d02c6262420d433d98260d5406580e113120faa19dcc0103460eec286816b033a088c6b3433781fe0cce06a8b7d029a2b541bc80d516fa053456a80271e950c9675f8c14821704140858b4904bb355c58840cf84ba3082014c32500520bec73d8329019d0cae05a80af15750ca613381311a050c9617d81db197a393a159ccd9018e3234159429d86020a72188c0011a210616565829b153d02f628a80bc82e308fc0eb857d0b120614113817103390c2e2ba85b683e712b469f85f903e502f61b580bc860f03ac07f43038642315217fc3dd05050ac619082e4853b04ac3904299862214cc7ec4293861a014e177805308e61aa435d8c60851f35fc06342838cba16d43268ecf082e052c67842818e321d1c17886d682f325e40bc425d8762307a124c86105e21efa11cd01f10dd088617987cc842b23f443a801b1049024e0498b8a84070cdc2c941fd80ae3dfa0fcc30710c107de09e867483eb03c443041eda00220ba0e6c2f90b8105d628a8175105d006e096851504b20bbc2c1801b0d52126c7f541cb8a7e1b7407741bd905e063c3f141b181ea20ea0d7c249018d06b605f8d388007000c27941ab80060a720cdc0031eb1065e0018eb8805b000c0164193800620fa0c8c00303ed062e00188188313000c4824185800608820bdc0030335058600184208283000c0fa40cd8006033208ac0030d0904460018c0e81b7000c06d41098006205a048c003012104060018fd081f7000c7b740ef8006163a075c0031cfd039e0018dec81bb000c35c40d380063272067c0031769031e00184a28183000c28340a3861e20f204bc25705e6119a04ac29910510226191833c810f03fc07e802700f2029a03ac7e3062220ba039c1551695018661f805980060852023c313107501162ca87bc8087010c1de8b6f02b62aea021c3bd175900fe2788512807b0c4c3ec403b8602080a00bc12b07f1004e72284cc8023133c2ae400d86b20f12005c4ad065100161ab80128007000c01e806b00de0ff400180cf007a18e4028804d08461094395845b0561000e0068003007a08dc52740038006050c0028043007a000c24f814703fe0304006813d0e22108c21485af0016374c0c4807f01d61a641c085e71eae03ec4a685b08017127c0ff803e800b00f4044849f0006051c0ff8429084632bc01e842508fa1c4409e85030de60a2c1d980c1018d000e0028003007a002c0a28017046e004200bc03d109e1a32005c17b000b001424f8503084607fc02c80950f2e0a441d185e4800b0514001c003000a04240bd801102f6002c01d89bd12d2294c49e83a702160d6c0de8eff1fbe09ac0f48e650e2611ac4f540118c2206f2002c00303f2140c008828f000a05ec212842905fe11bc3478109001600ec4de8a5313d605841d3811106b6322c3894011800a000c0fc800d02f604fc06e846b0db613d42d2803d001616a44de8a5313d6045c1d3835b008e3b4c0694005800607e400581e9000a05ec08481971b9626f45299027074e04441ad8464800b07a400181f9001a00f427a85010a0613ec21284ed000a04fc17e846b01463ecc47b86db0e6a00447798045064a005c32a86311249001601e82fd1dc9000e005803b093e108c02c807303fe1d2404a80610f2e17940d887c3000a0d6c22e8097085a130c49389550472042c30080031db900160d8800b13a2259c49d8e35035a0014085878b0656397a039c073085201d4211818904d601640c589d703261d2409f800d008606ac01e8da90702176c00b83610b7e262c4a989b51da2039a039c043007a16a403a8073027e003402c81ab09ea140c211892b051e0bfc6f38425085206840e6800d09ea140428184fb09da0e041218d330d9a04742df407580e604fc2808059008606ac27a849f09f6108c27681e905fa07f42e88293035e1d2401e8da9070204542ed801706c2195447c819080e70034021803d09ea16a42d281cb05f201cc235803d1c7e127c2808ea30632089c2f38da91f7901ce27a800d0a02016409f84fb0d6a179c1ec803d03960be4127807480b300f40448043949e0036043800d028605140848e4b0c22214c0bd8100801b01cc043817b007a140c08480ef0182051c09e8a490e2200347ef828b069100360bd8059002e010c789826b0a921a640068141001600ec4de8a0f074e241a084c03d046d03be03980870c2205ec0de813f00e6021c3088503051e03bc17f846f0212021c03986110a060a3c01e8a0f1da616f2077c073010e18440cb813f09ea140c681823f030a16840774185810e01cc3088197047e04fc2818d03063101ce043817b007a) (ReplayFast.packedGroup 6 0x1b5c75984151a061cac1ed81a28047007c006858b0b5201ac025804d1d2223fa010c02100460094006804f00960c04115805c804b008c010800d0e321c341d78743030a009417e81ff001a1c3438c83af0e86061439d858b009e012c1d08037063a08aa01bc70d009e0c6c6d386e680471c34010800d0b16008c0eb831b00ba07a402780410096013429986c50dce1c6425f8cdf04b600dc35f86bd030a17fc684860d0e76111c0c7844906ae2fd465c8ac7167a1d2c2d580b3036a041c2618cd4806f01ac027804d00da16a416183768047008c3868021001a009614086d70e32188c39d4023804200340c2870d0e320ebc3a14021803e19d46f1830103be00343a386e70e5e12fc7f28726803f04ac00f800d0e5e1c84393401f801a0c4c386400d8e9e0034011802500d601a4010801f00960134037838d01d6166c09a81670bc10096035806900a1008e006802300da00dc12f82f9004a134426585a703fa374c01fc1db03fd00de3a3802509a2339401283810e1a169c08087430a5a00fc3978257006e119c393403f8df61bdc370849d0d9d00de17986d6804b01b4080806900de0e34069824d01d6166c025806b009a059c03888511bb500360358069009601bc01b874f0afa00341c680c7039e009401f8755013e1bac34f805182ce06dc082403f9bd601a4037838d0ae607c42bc803f0ee61dac3a887691b0212e41b584a90d0100fe034806f071a15cc01f80990a7637ac025803700a21d643af81dd095219946938fec80a301a4037838d0ae6012c01b8051009e01343768eaf0cb6196432e8ce307b61aac1f286450d66198c23684190ace057c37f805f01421b2c3d2879f0d2e1fcc25582328143057c0258037009e013428a83ab1b9a08cc3f9403f8f2a00fc3ab4099881a319201fc7850f1e185c446402580de00342be80c7039e37ac035835107fa009437f805f007e026405087610ea2135c3b840a1809600dc028804f009a052c5ae8bf918863abc61d8a810412069c1a9875301e6028204cc0510ec61e1c3bb875507ba0ce201fc06b00de0ff46f5804b006e014402685431ec20f541c7803f0eaa027c078821c807f00fc0ee87511ffe1d6a01fc04b006e0144027804d19fe196c32e8ce30d66198c20c841502be044c35580990ee61dac363803f0d2d02660af804b006e013c0268d290f561b24743803f8fe612b4119402580d201bc1c6857d00d6012c026806d09a6344c0d78250801b0e047938deb0afa01ac0348021004a01b403789810736031c04c803f06a2212414280af001a1e8201fc57d0042008c29d87250a3e168416c803f087e09f413440af81322604028804f050a10dc5f88351001a239a04cc98100de0144027806d09020a1404c8793023e2fc43d04099930200343c8877904ba1e3a006c4a7009600dc028804f009a00343be87610eee02640ab8fec801b012c01b8051009a1b6401a80af1ea2172400687870ed626c4635400d80a2013c02687a301322fc410f800d08c23dc2142c98100a2013c3ca87a50f061dcc1ee8bf084bb116410f4251836e23fa10fc051009e01346238bf10762026210ec6eb062e1c6a0f8c41d083e1e620eec7550ebe1a943a841b78042007c09a41a5827a17820d1c051009a13e434141858a7a11520a5cffd07ba1e0208fc77f07ba1db2082c04b009a178447f82610b4e38ea07dc4b3099102165d28b4f02962dfa004ce0719b206fc04284e7023a00241be40859c0e0da466c81bf0a8a115407d8383010903ee1df875d070213f42778e0719b2121c1be80c7043e0aca07bc24b0f4e017a075c04b00a20df2072c0c703ba192a070c801105a0aac45240d181a203843fe40d18ff60bb4175836b01a23dd467e8d2f0fa9034640780d11015038640787fb0a321ffc0708d070c3a1fd2070c381101e146440590070d5215f43fd82ed01ce0afc3ea40d1894e184c3ff40198032017a062c28f01f6029a058cd951c56150c075408981aa365201bc03715be04fc01b8adf028a013447f40399786017a01bc037157a050c5458a5f007209ac0444039809a2a7c0278acb00c62b0c01c86de811301445738ae5009a2a7c07185d30c66022424c8aea81130144573804d153e040c0648e7700a22b9c1a980e115b6013c56580d113022bc41d684430111018e0f885ee80732b940268a9f0206032401b8abd01c22b6c0288ae700de10ac01c83a515d639642b2843680730cc4072403780a22b9c011806d006e00e456181830dbe07a42158a5f1d1e2a2c572832300c601445738ae506a6013454f80e115b601ac0378651074a2bac068843707f900e6572804f1596069401c804d153e04140288ae7050e0d4c52f80b103e216e42f785c715163c0c09e8aae806f02c4135804d153e03dc54580e30bb2175401b810500a22b9c0278acb050e11e4578811f0b72013c0628aca823f0144573835315c903de13580e115b6013c5658285158602c452f81f10af617b42e4809a81c3013c02681850e1903160d181a700be0314267894f1f16039c12840d1874a0384575405f836e017c5ce80d10216244c05d811f02cd034602f8b9d028a2c4402f8b9d021606dc4898b4908623004604872d0ba6177c10e80f7075a017c5ce810b169206dc5be8c15122602ec79c816718260204068837b1821087602f8b9d0216)))) (q (q (ReplayFast.packedGroup 6 0x4860c988cc822b092c2f9805e820b198430486571f26044a07dc535040502ce37680b281d70c2441340cf86a60c8c1974095812a21e202ac5850b0e136426d848f00aa0b3a060c11500bd02b61058678814712f401bc0fb02ed005e00b83c7006e2ab202cc2f9026e0162048c0cf169d01ce0aa814f154501966058ad302aa2e6a030c91b02a201ca02cc25f0c6d01260be88928023024405180110b5a0122008c06500b2024400880a300c21a845dd89b90282064405684e909f210f40d48ba917262e9474b826d02d102b611b859e814729a4195805900ca26e4051853b0b4a05040c8821b020a0802051c06507420122030ca690656024403280ad0376086202cca69065601944dc805904960e04030409180ca13445de405994d20cac03289b900b1004603289b9002101be2fb88368083015c13d80c0807b0c54051401f807a1fc2009c0eb024201bc04880410afe00d40098941033600ac01f8a8300be007c0f787bc81d7030c7488c8701d5048e0d888a682430244001840e817f15fc05f810901b901be001806e8123000c2bf8091018d01be03785a88133374c148409183be0c8404880991b7a097c090813702461732090cdbd012233bc0ef810500de0482091c1c3051904862d4862c81f70834564820715a5024605381df0122041407d80eb024a046c31640fb9b12029e2bf80c6811b3db40468f4707a1024603c825f00ae15fc26884cb01d60484148838101f631fc17380910642029c113816b190a012c6ea40fb80fe076c0f18dd280df01bc076c2b901d703b42e0406f81320adc020847b0ade169c2e0813d1b15010612f8041051a03ac03785650ac6134a037c25f00820894146404184be048c03780411df501be07d806e808301042a8855509a501060fb825f0246015c02086ac81f7071c38f403b80762132072c12b06023592059c4a706d612cc48180fb1ba20dc41b78415083206d4059835701c907861c1837f0141061e75d818683bb14f4642416982d218620ecc13d0b81073e6d782f483971acc29583e1050505960e982f1025a31ec30282cf0cba136c3598164838b04b471181bf98f61aa46718604823f164435d8c5d0752197408f41b78a620e546ba86a90b0e12242468d628073092c01c41b3905e03d444d417797e6302c1048ae08103015c0404115808a228a089c51104e9003627e800c806300c41a140b18afa02c2082c4a1020900260048ea081f3381c66c81bf068e00241be82230332151466980791e3d035e09082c4817304cc01940b5852e0dda044c08905c6099c6ca406d81f203f41cc80d7022901265de80b5150500d60368adf006a2d4c024827080db30b451081288093055c0364035985a042c01a83f3006a3b040a4403587860f2c6138d57017229f461583550092288401a81b715be3d446128fd30b9218bc0e54035975630ac60c8b150226017c01a81b30e523db42ec8fd31cba2e0205ccd57038900d656f8bab183205341388c2d1702035469e8c2b1756017c01a81b301721f5c6138177122101b609d8b8080230044073806c83970c8c1a9832c838b046c677814883831fe457f41b780b23de20d7c1b91a8d069e5328a5f02a229aa005c30d0015064e0c983811132069c6c088e0834f221c0d1c6a919c61bb20c9c1a3032600a443741a381ee064c43780290346221c408889911c212a411085ea834723842bc842b113214741c988110346316c35786b10ce2069c8238457107a09e467d41a78b86389c42b41a38afe039c3e640f78b5603da0c9c2c71132064c2528811003623820c9c917095208520c5c59b180d0616261824b00be05f62dd87ba81bf0f7442e40af870e0282040c0df010202ba0b8c1d902f905a6231880c829726fc1d44135817e064a041cdc50a7a11c402b82c10ad20f040418c7505721c2a08fce0109ca0c346d9411d85e2074c0f941178b120c643bd847b08e205c2083c24b00bd00261a3800880cb01945cd80b714d1041605f80dc81e704740c540158a160052072c1130ca5003600680e481e300340e540eb801a045a06fc00d0ab5036600683ee8023003400840af801a0912050c00d045902660068242805b0034016406f801a18d2036c00d03c101ae0068cdc80d3003423b405d801a1c1a028c00d0dc9012e00686dc808300343694033801a00ca001c0030096166c2cb8041009b003417c86288097012c2d28de70afa000c2d38051009a38e464380dd018e0b741304051809a012c6f385a50afa0e0414781cd018e0b740a18260809b012c0778d5701b2354c0e6404b800616646be85410a8613dc2be838107120d3c00684cb00ae031c1938c6903ca078c1b9803280070be4006825f0006012c7b0854300ae01443774003801a097c02b804d0a861b4c001404d8702013430d85a2809b00341c084d306ce0e2c12f8057002601346498e7100ba08d4193800305ba037a02ec00d04be0a3414581c501da090a026c4f70082167a025c04b001a097c6a3804d1efa3e8c7cc828b0382090a026c04d00a315f4027c2dd018d013602085a280973d7c020c381081900de0ae8b22804b1294150402382d21052010c4a91c61007e6248dab188900363a38021001a007c37a87410e19007e011818500421ccc37a873b0e32003429784b70a2e007c2c686bb0d8216cc2da8c5b0e5e) (q (ReplayFast.packedGroup 6 0xdc2048123094e17840d981050b5e04ac117800d00522702031c17902a605541038a90807b081401d8f790b49009e032810b00ca0514082803d004e0194102859b038e062c7a9813b02860d3473d8183168e2c3c5f08a7700c62f32032c105004e166c10281f9004e15fc032806d85aa031a032cd570292009c028c57f009d009e028802700ca01c403983c907e6035409983cb027e02d2013c051040a009c2fa813f00a2081401385f500761694036819705c101b62bf82df018d009e0138f3d013202a4278807900d9009e07e80ff00f2009a028c20500a202ec0a286c280a304ec03b8145011100f601d805704be0be40838de300a216941f98111007a03b474841119eda01c2083c10500ae08142bf859b0b5e03b40888b47020e07e640e885905b5041e076816701762b4c0ab813b16f5041608382050042034c12581f90072017c1178045020a1ed20fccf2703f208141258021094e045402f869b037618fc6ce415d840a21ec152815d08ae06340de8dc1115d07e645a88851e1e225a083c205020e034c1db4107840a034c08341f79076402441541b1910a31c446e41ab825a06aa0c3cd7d030d047e186811e81db0be407641ab98f60b342478c80830331a42e8410d8afa06aa010c021112502e675d8f6303620d1409880b880df0c5c17d85f2804323640108869116204b400d816503ed008603787eb03f2228c46c85150042220479488db021a22c2010c8d91162184c25687c7005201bc3f588d90a2a35f40c08301062e231c41b802111b501be46c88b100de220430b849d1bbd01be45888d90d4a1aec6ff88db0bfa0e4c10281f9114614542ba8f2708123cf406985af060203e43e388cf106e01bc2568dcd03a212ec7f686af041e04ac02e8e271dad07e645e83dd11b222c435286471b3e20da0fbcfed10161f1c2548d91118d006e096801b05de0964247848d059e345c7c641c785f6071a075cb3d04122a5a052c68b01d61f62013c0270149048609088b683e7098c44541f1971605645b040b7816e210a0f0c5270aee0e441da8f95052a1a4a0e6c7c510120bcc46941a3834637da0e3d013007d06ee66585b31cd633fa0dac5850b0e13546bb418f81a2200a0b0c3930d4d057631e85fb096a027c65a415197222ce40a88ac081eb332c2d9826280e721540398b6710aa01cc0ad8ab28163124446040a38ab20582048c045178617cc74c8ece807b01646f1403b8a760d4401d80b1012200f429d80a301ea1ed2020c041107503d62a184f901ea0bac6a3818f1892167461982e31b5a2d740a9815d17723adc575418f89f2351c2a185970b3230c41718dad16b6054c0ae8bb71d6e2ba207ac5410a76149427480f505f220e441d88350fea316c35886af0ce21984629854b1f5e20ca07ac0350b2e30a2058c091007613e4707859d0b32312401e853b01470f8441c40918a76150c127403b8a76150c127803b007a14ec2a180910b3203d46768c490cf63b0475183dd039a16f2048c0910a7600ec68085a2812313e46ee803b0162028c0988133031e02442a0853b0a8613dc15e884f05f20d3c05acebb064e00ca048c0a30a8202440d0813f1d75024627c8099007600f42a0853b0a8602d404880030b5d063e01d853b046e168a051c03b09f20b8c0a2836281230af40518ea5012102c62a184f909d202c403683f300f2386c054804282270be4009403b8b2e167401d803d0a8613e47078ddd081a0e04125805f1bb604160c88048807704142cb859d0a8613e42748113016201b407f83f300f2009c70d80a50075044e08981050b2e167401e85410a7613e405a8c850cd61adc07a8b50822704142cb859d0a7613e415e8d7d05f2351c0098038820b00f429d8543020a166408983e111b9044e1278c48820b14ec46e803d07c200f429d854309d203d408980b107e6366c0824113849e2d6a082c407170d026604c8d4505d100f62a0853b0a86149427c84e9036a20b445088a50a1606ec3de803d0fc2351c1758d3f0d5e182433082f901c22004271854d02263e4c44f403d836a150c0dd87bd0a7622942858541114220b4274803d05d634fc35886af1a123dec44f810505f2200201ec5430a7606ec0da8205007a071c2a1882d0a8222840c7820509f2165c2cc82e1055e0c3c5f941c78f7a00d41798013100106ee2a18541114220b427c81db03761f840c782fb1b1e16742cc8bb317f506ee27c83171c1d06d62a188a6807b16bc01e4015872a33fc32c8649002a391c15d8334836319047ce82e505c60794133870883372e2c5b0815715dd04a62d48034815f25c441d409983be35fa020c7d9105220bc24e87b4801b00342d580af082100361e7859b056e1584006804102520be42828dbd1d7604f404c41298ab2154c2cd857d01b60ae4036857d025217820cbc08f1e9901062ac857d0aa603bc0cb8041033506a67f68048801b0bf40d4800d03c210320d4c59b1afa15642be8553032e066e13f80db029102be1c280ae832715d46e440df90be037c4314191a012356c1eb417d86d6316c35886a91b060c2a0bbc23911c105ae2d580388033092c00c411b82360442040c53f00020202060c52908d100f612580c0803f00f400f41698642042418e414183f222da092c12d057e1aa480384d909b637c4200406180c22ca455a815d1741) (ReplayFast.packedGroup 6 0xf406c405580c60124005404f9b022334035804f089641346d88810809f05dc71787cc8093012439e804f024e1aec07a82eb00fe0bb2024c86f02ca1f34024805505d637ba02ac12d037e0152038c07106020c4c03e8cf9010a04ac0698cc90cba1acc05781b4810b3e741758835033e06dc80d809880fb1aec1fb80f502560bac7ce407183be164435d83f7037203d40959010809f013c0ef8de501ca19d2027c73d104e14cc6b9885c8017018c45b88b506961af435d860d0b6601f4401808510c20c340058253115e1efc038804f031a20bc67a889a810b018c45b834b0d7616cc45a80d30f7e12b4743888a80fb22d4149886118b61efc17d807e801712dc186800b0526336c3df88030d7602b46da4065914e0f7444b404f85fa075c02481fb02fe35ec06a80d9009e067418e8088809f015c04e807100ca0284063404182660794158403b88fe00fc2084027804e04ec1768e7b1f3e009c7a98199030623ec00782bd02be02c4071803b101e1f2c020804f1c523ce430784090391013e02781eb016d013e05d8abf02ae2cda020cd570f6605b434881ef041229ca01dc02702be02c411e803b101a3ad43ff403b82be0bcc3e48eb50f75009e17680271f3e0af4007803b1aae052201dc07d021a0212013c00f01ba0bb40278ebb0076169407082bd004e068402081cd0a46038e3ea87ef05e61eba070c2ed001a00fa06ec1af05d9013e17686e9009d006600684450026038405c82770031035e2be80e6818f15b40ee824681772dcc21d8b64816f2ddc5a181571599023e177818e8057023c06340178cb21abc6fb81f2800b005c1b180bb016e3f0464385a90f52151c0308e8b06ba037405f80c71f36033407381e7005628ac1b6839d17e630bc0028c34816f07c461b409b881e016607583968027076c17d802918fe0ca40768d5304d607a41638013056a00d417a86270b9618942eb8f7d016e10e402c809a816f00d406b805f016e298c0718a64813713ac04d81a681db00a47be82fb03b1004e17d801300510236209808d01d711040b7408d88260e5a019c0eb006631940b4403381d60dfc0768d51128221dc0468033026903b62be8135128103ae6808d1f007e03ac00687a881d70f3c075818904c103ae2a9855901b503a661b815b15dd00de6f488968067103c528403189ca095426f82f6805f076c6c7829d05cd003e29c800f006200ca007c539001e16f435b89a7003618aa007c02f01d2003418b8037007e003a01bc53906da00da017c0e90b7a1adc79e8539001e068c175802f035e00de014803681d3122c2de86b70a721a1c6b9400d89860032070c4c302d5006626180188043044c01040d59a560082040c0810041034626181148027004c01040c9822e008205cc4c301ed020e04180208007000c01040b585820082059c38b004102b638e8020814f31bc01040a39e56008204ec33f004102666e280208123134c010406980d20082044cd6d004101fe7ba802080f73f2401040799ebe008203bca37004101ce2c4802080e3085c010406f813a0082035c47500410196238802080c7169c010406189960082025c4c30495012611f8020807f0e04010403d8482008201cc389004100de25e86b7001e010424e87b105561f22019c0e10d6e18ec07a8647006620343cd87f480670e542ba85171b621aa4671867f092e072c7558838806300bc35b80e1006220343fa850b0c761e6c32385b3005237343d84031805e00a435b82f30f920aac057402f8d6e0344177862a801b040400687ef005e003401084a70fc61f7430987de805f00343f7802f0b5e00343f187df001a1f943ec8021094e0e4c8048fed03221abc09587e100ba3cf420480f90faa064c3f4402f801a0084069824b0072017c1db87d9005e3c9c0228191030900be1258021022a00e402f84a70d36184c0c2400d840a0034069824a804f04c475d8133006600ec01880b9081900360068205038e0084013822f0f7e003410283b702be00bc3328418805f2f0c3528048801b0084013822f020a0814006859b0b5e00bc01b8ce51786129c01e803f025606a43df403f8f6a2f0c1db80211cf60b9c3df81e5094e1eec743819107261abc022806b01e21f140c987b0807b15fc0364037801a0b64053402f8042009c1178205005e097c01b80d317861ee43d88a4b0f7d00de0108027045e034c3e0402f8042009c117800d040a00bc01f8bc30f721eec25386130f7d00be16b82eb004208bc1028d0317861ee43dd84a70bd601ba006c03b0b4a003401381050afe16bc051802f006e38b4677807f030d00de010822f040a0edc5e187bf1aae36b42e08f3d0f62292c3dc402f85d6008408285af0a8e08bc102803b0afe0bec1db8bc30da21b543df85750c0e03d4354863f0cca1a2467180b30f7210243de802f072a19fc09584971bc60c1c3da87b10a123aaa017c0211786129c048400d840a0034017819903423d8c03d8c971eed003601e802700c60034017c26503c6373a006c03d0bc2003409f80ac801b00f42f08133004e03ac01b81050b5e151c0108231045e00ec2bf82c7001a103402580f1034a070408180c902c6073c03082730ac215640a881c30301003601e85e1004e03ac01b81050b5e151c0108231081200bc00682d300c2058c09e80e8801b0084013803d01d6))) (q (ReplayFast.packedGroup 6 0xc5c45a8579112e1f2c46588850fde1bb41b58dd88007001c45a8007112e005c003800911ba14b4001800f003219743768067110900663518468802f001c2ab8007116a001c004886d04b601e4031806910e604b400b82ed051237a4041839302c219640e980190fa5005e096825b001201cc18080070596188432e8036802b00240318016800f002400a835100c6001c00bc0d30191001e004801506a201a40038067111a005c01080b110fa17ac4554017802a0ee44318009002a0d440398301035622ac00ac06700120054031801b00d2005c0648007004a09241448fed0c2604b442d40258012009403180350166020200dc009002a01a4164801700e60c04017801b004e016c42d402f8012018c034858b019200f40178860804f023c0d5401b80a2218200bc009002a018c039830100d2034c18b80210592005c03b801b10fe1ff443d87b9105214dc04b401b800e006c00384c1013e009c01488af0f7e22b40de81d10cee17ec10840278aea0e4c1b586ed0bd6196c32c80af039a107c713830b0f61006e3f180e30bd5005e43c888b0ffe1eec0be87de802b002400a8003002e006c00a889501a6009c0d188b2802f002400a80d30006005c013c2eb004d005e00a800901a600c400d8003002e068c41740178a5a003c23486430cc200a400b4031802a006c445850b01a61eec2568dcd093a3ac40dd86a90fbe1374272860b19c63f1c18b867d08060634415800f0546056414f401b90f2220c00a887b00123ff4352869d1052000c0ca87fc802b025400a83ad003600c40229021111501162858009008a21747fe86170d4a068c11480bd0ff61a7417582ed04de01fc06087db019e335a018c3ad03ea00c402b800900f601ac30b86130d4a3484256869d1a2a029c29487c480d70a2403e403180d600c4036407d838a2172036c61f10b900c628585751ffa1bb41c986170d4a068c66b82290cb21a7417580cf0c8a00c46f9406b8fb6071417887af0fbe364430b87e680b7217430b8864803722cc44a886b06d633f432e86b302ca006c40687c91b0236444644015802a21ac00a840d00b62034459801b1129016e452824f0afa015c45982a9025a03ec5c388d10a82036a00ac0150b62135c02b888b113614844568d911e2e016c00b40158a160054035852b07c2023c00b8661001e153a035c0151136023c71186a919c617a467f401590c2005442f4067801200fa02dc24911690096004802500f1014645a84c71005011604781c48083030c008800900f2059c08c8033827605a40024011808a00240088079007e22347eb800900f224041f84011821200240228079002200fc0208321015600cc0464011802201160048025807e1032008c00900f2009416382eb008a014402d8011027e051c5b78b0114d2043c065808b1e7e17242e285d70bc6397409783dd003a22a202dc13f0afe02fc03683bc80a315fc09f8b8700da101a022c8a711c222d40328395176e04fc0238b870752193427f4033810e0fcc0214029847a22d2012c009007e366c2068949004a31d42bf8951018a0982012c57f001203cc2068c7512920094130810901510096031840d00a20d8c69c809a803308ec6df400d8726052a004c019001a0024014888b02ea22da00cc019001205040048019116e00a4445851503d9006601280290012222c28a857d0032039c017c7bf055a20ba012c0290012222c28a8019094e1f8c25a81d5004a1efc75380d11fde047415a86b102e614ec66284570b9e22b4184845911e622ba012c01900121f8c01484a71fd20c244018009111622ac01490090d6616d4358866f0d520bf40b880091b2222b43f184a7004a31ac457889b1fba057200cc86100130024017806710c50026022802f0032124c25884af00ce216c02d886f10ce1aa467183ff0cfe0e3c42f84090011006601480190066016c35985b5083100ce01980678052006608480188067057c0228029005e129c42d805b0d621aa4359866f19c6313c2da84c5082a115c1ed80671bd234a406f814f10d6381c2c8881510de147c2be8f3d0812344408d803280cf00bc42e405b805e00a4804885c808b00a401784a706da0114309800d10b900be014812d00ce117c092816511321f7c06b87ba805322d401488a700d623844608e9f0d8214c417f8896805300bc01487cb00d62384258883b18f21aec62e88b5060a21b403588e100b6225c390866702560174407402f80d6011c4704029916a225c03588e1023e21b417d802f04be01ac470811f005221b2035c897116a0034436812d1bd2197c32e8d0d0d6601ac3e5830503ed01ae45a8897001a21b40968de90cbe34342be80e710da22d4096851b0fdd016e02d800d0aad016e02d806b114d016e44b88dd118223842938ffb0d7a1984670805b08ae234c70381b1116901ae47088dd112e0f7c1d6850f056a3a7c12786bd0d76291c32486610b6607840fb405f8f6603a2025c14d026a2bba022c04510f2221c6b98533105101162538ccf0c26226200cc00d0f52006403e804b0172061402f8067202e04ac022805d00d501f6006807c80d70034035807d860604ac033845f113101ae3d481851f6a1ea405c81851bfe038c00e403d85da0484031807900e60c040d588270ff621943db8257208e185401f8457054e103404880a30ade) (q (ReplayFast.packedGroup 5 0x2c006802100990036004800f000e0004018800b0fc6003400180d30f7e12b440180290a2e0a644174007801a001c002800301a6003c00080310b221aec1fb86a501ea04ac3dd82f300ba1ffa006c007000600040188005001e22d41d4865d001a203c02e812b006d0036007883b000e22d43338896800f003c0238009000200c4002853f00060c04026800f000e01c400f40078012002c03a400380ce001c02b800100620014001800d005a0c42006c003000200b40064003803200cc00380010062001429f8563056e009c512817b07a60e64001400d800e015c0008031000a14fc2b68549194a000e00c8033004e000c7fc813b072d001e006800710c100360068007001e0c340298802801b22d4003c009001e001c00a873d014a00343ed4007807a003a002c00f000e00144538065116a39242988022800b001400880090002015401840058012019c0158011005e0294512828f007200147a987050276000a008c067000200c401580410021003e01a8043003a003c069801b1b9a1aa46718009002e1bb401f8012801f002401a801d000200c400a80250076003c15f86a88087007428a8016801b14646fd86bb0b6616142c0808f091a2184006885c807b047c4364001801200fc0138000805b0024030400580b200b402140038006001201dc003009d00d600188b68067000c515401f8006007a018c0030b5100be001831e8057000c205402780061042012c00310dd007600188e08037000c3e6401780062262000c017003600747498001004a355c7918148804b000c00b800900de00740668e9302d2016200ec017003600240378039019a00740858003001205a401d401d8cd202d42b8401b8006006c019801b002e002403780cd1281006e001810b002e002403780cd002200b40b48042802f000c2088025003606b400b401b804a00740d6801a804b000c00e85a9082211fc0018168803b000c2d48411003a2a0c5778f531ea217242eb810b03362d8409c813702522c5c6cc872d184500860018320803b000c2d4841114a200ac7f3401b800616a42088b8b14a2012c5de401980060c7200bc0030b520014049805f1715005600180488027000c443400f80061fc2003c3510012151c00188c31156003c460800701a6004c058801d1119004e0108007800e22ac431889d05a220c2007c8bf111a001c460800f002a034c0588012802b084c009c01d1155003e00788ab07263804431400f8a7e034c077805d071e04ac45585150f8234dc20040079186000e0038897001e000c003801511b9003e00185470026001c7014003800e20ec0038009002e000c034807300ce) (ReplayFast.packedGroup 0 0x4800100620014001853f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22628 : (runProg 6 (evenMask 217) (s22628,get4 s22628 0) p22628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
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
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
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
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h91 h96 h102 h104 h110 h112 h119
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u110 (R u104 (R u102 Z1952 102) 104) 110)
  have u98 := (R u110 (R u104 (R u102 Z1961 102) 104) 110)
  have u118 := (R u110 (R u104 (R u102 Z1964 102) 104) 110)
  have u70 := (R u110 (R u104 (R u102 Z1965 102) 104) 110)
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u102 (R u78 Z2383 78) 102) 110)
  have u106 := (R u110 (R u102 (R u78 Z2392 78) 102) 110)
  have u126 := (R u110 (R u102 (R u78 Z2394 78) 102) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22628 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5343 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1127 u70 70) u118 118),Z6494,(R (R Z1127 u70 70) u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7642 u64 64),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3546⟩,⟨⟨(R u68 Z172 68),(R (R Z5604 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1325,(R (R Z6877 u64 64) u70 70),Z1325,Z1325⟩,Z2715,Z3801⟩,⟨⟨Z546,(R (R Z5789 u109 109) u112 112),Z546,Z546⟩,⟨Z1553,(R Z7079 u47 47),Z1553,Z1553⟩,(R u121 Z2942 121),Z4292⟩,⟨⟨Z908,Z6214,Z908,Z908⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z7361 u64 64),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R (R Z3179 u46 46) u64 64),Z4612⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5411,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1169,(R Z6568 u64 64),Z1169,Z1169⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7724 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3595⟩,⟨⟨Z304,(R (R Z5620 u32 32) u96 96),Z304,Z304⟩,⟨Z1364,Z6917,Z1364,Z1364⟩,(R u117 Z2750 117),Z3861⟩,⟨⟨(R u68 Z586 68),(R Z5962 u70 70),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z7180 u98 98),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,(R u121 Z2976 121),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R Z969 u91 91),(R Z6290 u64 64),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2145,Z7435,Z2145,Z2145⟩,(R Z3259 u119 119),Z4696⟩⟩,⟨⟨⟨Z88,(R (R Z5467 u91 91) u106 106),Z88,Z88⟩,⟨Z1215,(R Z6652 u64 64),Z1215,Z1215⟩,⟨Z2613,Z7825,Z2613,Z2613⟩,Z3684⟩,⟨⟨(R u68 Z377 68),(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1444 u91 91),Z6950,(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R u53 Z2822 53),Z3885⟩,⟨⟨(R u78 Z690 78),Z6034,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1802,(R Z7226 u64 64),Z1802,Z1802⟩,(R u121 Z3036 121),(R (R Z4458 u32 32) u96 96)⟩,⟨⟨(R u68 Z1008 68),Z6350,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2220,Z7490,Z2220,Z2220⟩,Z3357,(R (R (R Z5120 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 Z1270 121),(R (R Z6740 u70 70) u98 98),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2673,Z3756⟩,⟨⟨Z440,(R (R (R Z5652 u32 32) u96 96) u126 126),Z440,Z440⟩,⟨Z1495,(R Z7006 u47 47),Z1495,Z1495⟩,(R u57 Z2926 57),Z4192⟩,⟨⟨(R u15 Z765 15),Z6142,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1853 68),(R (R Z7291 u47 47) u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z3096,(R Z4556 u106 106)⟩,⟨⟨(R u117 Z1065 117),(R Z6418 u98 98),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2248,(R Z7575 u47 47),Z2248,Z2248⟩,Z3430,(R (R Z5238 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5347 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1135,Z6513,Z1135,Z1135⟩,⟨Z2444,(R Z7651 u64 64),Z2444,Z2444⟩,Z3566⟩,⟨⟨(R u1 Z176 1),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1335,Z6892,Z1335,Z1335⟩,(R u53 Z2721 53),Z3827⟩,⟨⟨(R u4 Z555 4),(R (R Z5819 u109 109) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u15 Z1567 15),Z7098,(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2946,Z4312⟩,⟨⟨Z915,(R Z6232 u64 64),Z915,Z915⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z7395 u47 47),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,(R Z3183 u46 46),(R Z4634 u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1179 u119 119),(R Z6598 u64 64),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7760 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3613⟩,⟨⟨(R Z332 u79 79),(R (R Z5624 u32 32) u96 96),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1396,(R Z6924 u98 98),Z1396,Z1396⟩,(R u53 Z2758 53),Z3873⟩,⟨⟨(R u68 Z592 68),(R Z5978 u70 70),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1720,Z7191,Z1720,Z1720⟩,(R u57 Z3001 57),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R u4 Z978 4),Z6302,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2159 u46 46),(R Z7450 u47 47),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R (R Z3313 u96 96) u112 112) u126 126),(R Z4714 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5479 u91 91) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1229 u96 96),(R Z6686 u64 64),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2639,(R (R Z7847 u47 47) u64 64),Z2639,Z2639⟩,Z3719⟩,⟨⟨(R u1 Z389 1),(R (R Z5640 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1469,(R Z6968 u47 47),Z1469,Z1469⟩,(R (R Z2883 u40 40) u64 64),Z3962⟩,⟨⟨(R u78 (R Z699 u70 70) 78),(R Z6070 u98 98),(R u78 (R Z699 u70 70) 78),(R u78 (R Z699 u70 70) 78)⟩,⟨Z1813,(R Z7237 u64 64),Z1813,Z1813⟩,Z3072,(R (R Z4465 u32 32) u96 96)⟩,⟨⟨(R u68 Z1015 68),(R Z6370 u98 98),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2228,Z7502,Z2228,Z2228⟩,Z3375,(R (R Z5124 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5517 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1282 u91 91),(R (R Z6790 u47 47) u70 70),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2691,Z3763⟩,⟨⟨(R Z466 u14 14),(R Z5758 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1499,(R Z7028 u47 47),Z1499,Z1499⟩,(R u121 Z2930 121),Z4220⟩,⟨⟨(R u1 Z814 1),(R Z6166 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1864 68),Z7296,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z3100,(R Z4568 u106 106)⟩,⟨⟨Z1076,Z6442,Z1076,Z1076⟩,⟨Z2259,(R Z7580 u98 98),Z2259,Z2259⟩,Z3472,(R (R Z5242 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5351 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1155,(R Z6532 u64 64),Z1155,Z1155⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),(R Z7672 u64 64),(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,Z3581⟩,⟨⟨(R u65 Z218 65),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1339,Z6904,Z1339,Z1339⟩,(R u53 Z2726 53),Z3833⟩,⟨⟨(R u4 Z563 4),(R Z5860 u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1571,(R Z7117 u64 64),Z1571,Z1571⟩,(R u57 Z2950 57),(R Z4346 u91 91)⟩,⟨⟨Z938,Z6254,Z938,Z938⟩,⟨(R u57 Z2086 57),Z7402,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3234 u47 47) u64 64),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1189,(R (R Z6618 u47 47) u98 98),Z1189,Z1189⟩,⟨Z2582,(R Z7788 u47 47),Z2582,Z2582⟩,Z3641⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1415 u32 32),Z6933,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u53 Z2808 53),Z3877⟩,⟨⟨(R u78 Z631 78),(R Z5994 u70 70),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1736,(R Z7199 u47 47),Z1736,Z1736⟩,(R u57 Z3011 57),(R (R (R Z4442 u32 32) u96 96) u112 112)⟩,⟨⟨(R u4 Z986 4),(R Z6318 u98 98),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2198,(R Z7461 u98 98),Z2198,Z2198⟩,Z3321,(R (R Z5075 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5500 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1233 u96 96),(R (R Z6708 u47 47) u64 64),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R Z2661 u119 119),Z3727⟩,⟨⟨(R u1 Z398 1),(R (R Z5644 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1473,Z6973,Z1473,Z1473⟩,(R u104 Z2905 104),(R (R Z4137 u32 32) u96 96)⟩,⟨⟨(R u15 Z710 15),Z6102,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1818,(R Z7247 u64 64),Z1818,Z1818⟩,Z3084,(R Z4516 u106 106)⟩,⟨⟨(R u53 Z1027 53),Z6394,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2237,(R Z7511 u64 64),Z2237,Z2237⟩,Z3382,Z5184⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5549 u106 106) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1302,(R (R Z6805 u64 64) u70 70),Z1302,Z1302⟩,Z2697,Z3780⟩,⟨⟨Z493,(R Z5776 u106 106),Z493,Z493⟩,⟨Z1509,(R Z7036 u64 64),Z1509,Z1509⟩,(R u121 Z2934 121),(R Z4256 u91 91)⟩,⟨⟨(R u65 Z849 65),Z6178,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z7306 u64 64),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,Z3104,(R Z4580 u106 106)⟩,⟨⟨Z1093,Z6454,Z1093,Z1093⟩,⟨Z2278,(R Z7597 u98 98),Z2278,Z2278⟩,Z3495,(R (R Z5246 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5405,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1161,Z6550,Z1161,Z1161⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R Z7696 u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,Z3589⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R (R (R Z5616 u32 32) u96 96) u106 106),(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨Z1347,(R Z6909 u98 98),Z1347,Z1347⟩,(R u53 Z2732 53),Z3854⟩,⟨⟨(R u68 Z577 68),Z5915,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z7173,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,(R u57 Z2954 57),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R Z964 u91 91),Z6274,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u121 Z2125 121),Z7425,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3244,Z4676⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1208 u32 32),Z6634,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2608 u118 118),(R (R Z7802 u64 64) u98 98),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3649⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1436,(R Z6938 u98 98),Z1436,Z1436⟩,(R u53 Z2818 53),Z3881⟩,⟨⟨(R u78 Z681 78),(R (R Z6018 u47 47) u70 70),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1787,Z7206,Z1787,Z1787⟩,(R u57 Z3015 57),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R u68 Z999 68),(R Z6340 u47 47),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2215 u47 47),(R Z7482 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3351,(R (R Z5116 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5506 u91 91) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u57 Z1242 57),(R Z6716 u70 70),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2667,Z3737⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5648 u32 32) u96 96) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1484,(R Z6989 u47 47),Z1484,Z1484⟩,(R u57 Z2917 57),Z4146⟩,⟨⟨(R u15 Z717 15),Z6122,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1833 4),(R Z7277 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z3091,Z4532⟩,⟨⟨(R u117 Z1056 117),Z6406,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2241,(R Z7530 u64 64),Z2241,Z2241⟩,Z3417,(R (R (R Z5209 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1313,(R (R Z6828 u64 64) u70 70),Z1313,Z1313⟩,Z2709,Z3791⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5782 u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u78 Z1532 78),Z7068,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u121 Z2938 121),(R Z4275 u106 106)⟩,⟨⟨Z887,Z6194,Z887,Z887⟩,⟨(R u104 Z2012 104),Z7334,(R u104 Z2012 104),(R u104 Z2012 104)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4596 u112 112)⟩,⟨⟨Z1113,(R Z6482 u47 47),Z1113,Z1113⟩,⟨(R Z2292 u106 106),(R Z7626 u64 64),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3534,(R Z5324 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1128 u70 70) u118 118),(R Z6501 u98 98),(R (R Z1128 u70 70) u118 118),(R (R Z1128 u70 70) u118 118)⟩,⟨(R (R Z2319 u46 46) u47 47),Z7643,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3547⟩,⟨⟨(R u68 Z173 68),(R (R Z5605 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1326,(R (R (R Z6882 u47 47) u64 64) u70 70),Z1326,Z1326⟩,Z2716,Z3803⟩,⟨⟨(R u4 Z548 4),Z5802,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1564,Z7083,Z1564,Z1564⟩,(R u121 Z2943 121),Z4296⟩,⟨⟨Z911,(R Z6222 u47 47),Z911,Z911⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z7367 u47 47),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R Z3180 u64 64),(R Z4616 u126 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5412,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1172,(R Z6570 u98 98),Z1172,Z1172⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7731 u47 47) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3596⟩,⟨⟨Z323,(R (R Z5621 u32 32) u96 96),Z323,Z323⟩,⟨Z1365,Z6920,Z1365,Z1365⟩,(R (R (R u117 (R Z2752 u101 101) 117) u118 118) u119 119),Z3863⟩,⟨⟨(R u68 Z587 68),(R Z5966 u70 70),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u1 Z1663 1),(R Z7185 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2981 121),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨Z970,(R Z6292 u64 64),Z970,Z970⟩,⟨Z2150,Z7439,Z2150,Z2150⟩,(R Z3261 u119 119),(R Z4702 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5468 u91 91) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1218,(R Z6678 u47 47),Z1218,Z1218⟩,⟨Z2623,(R Z7826 u64 64),Z2623,Z2623⟩,Z3686⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z6958 u64 64),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,Z2859,Z3886⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z6038,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1803,Z7227,Z1803,Z1803⟩,(R u121 Z3037 121),(R (R Z4460 u32 32) u96 96)⟩,⟨⟨(R u68 Z1010 68),Z6354,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2222,Z7492,Z2222,Z2222⟩,Z3359,(R (R Z5121 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1271 121),(R (R Z6747 u64 64) u70 70),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2677,Z3758⟩,⟨⟨(R Z461 u14 14),(R Z5755 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1496,(R Z7008 u64 64),Z1496,Z1496⟩,(R u57 Z2927 57),(R Z4196 u91 91)⟩,⟨⟨(R u15 Z767 15),Z6150,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1854 68),(R Z7292 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3097,(R (R Z4560 u106 106) u109 109)⟩,⟨⟨(R u117 Z1067 117),Z6422,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2254,Z7576,Z2254,Z2254⟩,Z3441,(R (R (R Z5239 u32 32) u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5348 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1137,Z6514,Z1137,Z1137⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7657 u47 47),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3574⟩,⟨⟨(R u1 Z180 1),(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1336,(R Z6900 u64 64),Z1336,Z1336⟩,(R u53 Z2722 53),Z3828⟩,⟨⟨(R u4 Z557 4),(R Z5836 u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1568,Z7107,Z1568,Z1568⟩,(R u57 Z2947 57),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨Z916,Z6234,Z916,Z916⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z7396 u47 47) u64 64),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,Z3211,(R (R Z4642 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1181 u119 119),(R Z6600 u64 64),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨Z2560,(R Z7762 u64 64),Z2560,Z2560⟩,Z3620⟩,⟨⟨(R Z333 u79 79),(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1398,Z6925,Z1398,Z1398⟩,(R u53 Z2760 53),Z3874⟩,⟨⟨Z599,(R Z5982 u70 70),Z599,Z599⟩,⟨Z1726,Z7193,Z1726,Z1726⟩,(R u57 Z3002 57),(R (R Z4436 u32 32) u96 96)⟩,⟨⟨(R u4 Z980 4),Z6306,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2161 u46 46),(R Z7452 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z4724 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5490 u91 91) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1230 u96 96),(R Z6688 u64 64),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2649,(R Z7848 u64 64),Z2649,Z2649⟩,Z3721⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5641 u32 32) u96 96) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1470,(R Z6970 u64 64),Z1470,Z1470⟩,(R u104 Z2902 104),(R Z3966 u126 126)⟩,⟨⟨(R u15 Z706 15),Z6074,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1814,Z7239,Z1814,Z1814⟩,(R Z3073 u64 64),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨(R u68 Z1016 68),Z6374,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2233,Z7507,Z2233,Z2233⟩,Z3376,(R (R (R Z5125 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5518 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1288,(R (R Z6792 u64 64) u70 70),Z1288,Z1288⟩,Z2692,Z3775⟩,⟨⟨(R u78 Z472 78),(R (R (R Z5766 u106 106) u109 109) u126 126),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1500,(R Z7030 u64 64),Z1500,Z1500⟩,(R u121 Z2931 121),(R Z4224 u109 109)⟩,⟨⟨(R u65 Z840 65),(R Z6168 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1885 53),Z7298,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3101,(R Z4572 u106 106)⟩,⟨⟨Z1087,(R Z6446 u64 64),Z1087,Z1087⟩,⟨Z2264,Z7586,Z2264,Z2264⟩,Z3489,(R (R Z5243 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5376 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1157,Z6534,Z1157,Z1157⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z7681 u64 64),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3583⟩,⟨⟨(R (R Z225 u70 70) u101 101),(R (R (R Z5613 u32 32) u96 96) u106 106),(R (R Z225 u70 70) u101 101),(R (R Z225 u70 70) u101 101)⟩,⟨Z1340,Z6905,Z1340,Z1340⟩,(R u53 Z2728 53),Z3835⟩,⟨⟨(R u4 Z564 4),(R Z5862 u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u15 Z1572 15),(R Z7127 u64 64),(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u57 Z2951 57),(R Z4366 u91 91)⟩,⟨⟨Z940,Z6258,Z940,Z940⟩,⟨(R u57 Z2089 57),(R Z7408 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3235 u47 47) u64 64),(R Z4660 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1203 u32 32),(R Z6622 u98 98),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2585,(R Z7790 u64 64),Z2585,Z2585⟩,Z3642⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1419 u32 32),Z6934,(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u53 Z2809 53),Z3878⟩,⟨⟨(R u78 Z633 78),(R (R Z5998 u70 70) u98 98),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1738 u38 38),(R Z7201 u64 64),(R Z1738 u38 38),(R Z1738 u38 38)⟩,(R u57 Z3012 57),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩,⟨⟨(R u4 Z987 4),Z6322,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2210 u47 47),(R Z7466 u98 98),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3331,(R Z5078 u106 106)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z5501 u91 91) u126 126),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R Z1234 u96 96),(R Z6710 u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2663,Z3729⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5645 u32 32) u96 96) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1474,(R Z6979 u47 47),Z1474,Z1474⟩,(R (R Z2907 u118 118) u119 119),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R u15 Z711 15),Z6110,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1822 4),(R Z7256 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z3085,Z4520⟩,⟨⟨(R u53 Z1032 53),(R Z6398 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2238,Z7520,Z2238,Z2238⟩,Z3412,(R Z5185 u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5564 u109 109) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1305,(R Z6807 u70 70),Z1305,Z1305⟩,Z2698,Z3784⟩,⟨⟨(R u15 Z500 15),(R Z5778 u106 106),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1518,Z7038,Z1518,Z1518⟩,(R u121 Z2935 121),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨Z864,Z6182,Z864,Z864⟩,⟨(R Z2003 u47 47),Z7309,(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z3105,(R (R Z4584 u106 106) u126 126)⟩,⟨⟨Z1098,(R Z6462 u98 98),Z1098,Z1098⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z7602 u47 47),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,Z3498,(R Z5276 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5407,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1163,(R Z6558 u47 47),Z1163,Z1163⟩,⟨Z2507,(R Z7702 u47 47),Z2507,Z2507⟩,Z3591⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R (R (R Z5617 u32 32) u96 96) u109 109),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1349,Z6910,Z1349,Z1349⟩,(R u53 Z2735 53),Z3858⟩,⟨⟨(R u68 Z580 68),(R Z5923 u98 98),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1601 u91 91) u96 96),Z7176,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u57 Z2955 57),(R Z4392 u109 109)⟩,⟨⟨Z966,(R Z6282 u47 47),Z966,Z966⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z7431 u47 47),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,Z3247,Z4678⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1209,(R Z6642 u47 47),Z1209,Z1209⟩,⟨(R (R Z2609 u98 98) u118 118),(R (R Z7811 u64 64) u98 98),(R (R Z2609 u98 98) u118 118),(R (R Z2609 u98 98) u118 118)⟩,Z3651⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6943 u47 47),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u53 Z2819 53),Z3882⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z6022 u70 70),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1788,Z7208,Z1788,Z1788⟩,(R u121 Z3026 121),(R (R Z4452 u32 32) u96 96)⟩,⟨⟨(R u68 Z1002 68),Z6342,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2216,(R Z7486 u47 47),Z2216,Z2216⟩,Z3352,(R (R (R Z5117 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5510 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u57 Z1248 57),(R Z6717 u70 70),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2668,Z3738⟩,⟨⟨(R u65 Z430 65),(R (R Z5649 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,(R Z6991 u64 64),Z1485,Z1485⟩,(R u57 Z2918 57),(R Z4158 u109 109)⟩,⟨⟨(R u15 Z719 15),Z6126,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1834 4),(R Z7284 u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z3092,Z4544⟩,⟨⟨(R u117 Z1058 117),Z6410,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2242,(R Z7538 u64 64),Z2242,Z2242⟩,Z3418,(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1315,(R Z6843 u70 70),Z1315,Z1315⟩,Z2710,Z3793⟩,⟨⟨(R Z543 u91 91),(R Z5783 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u78 Z1534 78),Z7071,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u121 Z2939 121),(R Z4284 u109 109)⟩,⟨⟨Z888,(R Z6202 u98 98),Z888,Z888⟩,⟨Z2021,(R Z7340 u47 47),Z2021,Z2021⟩,(R u57 (R u53 Z3123 53) 57),Z4599⟩,⟨⟨(R Z1124 u118 118),Z6486,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2293 u112 112),(R (R Z7631 u47 47) u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3536,(R (R Z5327 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1129,(R Z6502 u98 98),Z1129,Z1129⟩,⟨(R Z2320 u46 46),Z7647,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3548⟩,⟨⟨(R u68 Z174 68),(R (R (R Z5606 u32 32) u96 96) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1328,Z6884,Z1328,Z1328⟩,Z2717,Z3806⟩,⟨⟨(R u4 Z551 4),Z5804,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u15 Z1565 15),(R Z7094 u64 64),(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u121 Z2944 121),Z4309⟩,⟨⟨Z913,Z6226,Z913,Z913⟩,⟨(R u104 Z2062 104),(R Z7369 u64 64),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R (R Z3181 u46 46) u64 64),(R (R Z4624 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5414,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1177 u119 119),(R Z6592 u47 47),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7747 u64 64) u98 98),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3601⟩,⟨⟨(R Z328 u79 79),(R (R Z5622 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1367,Z6921,Z1367,Z1367⟩,(R u53 Z2754 53),Z3866⟩,⟨⟨(R u68 Z589 68),(R Z5970 u70 70),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1700 65),(R Z7187 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2999,(R (R (R Z4430 u32 32) u96 96) u106 106)⟩,⟨⟨(R u4 Z973 4),Z6294,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2151,(R Z7441 u47 47),Z2151,Z2151⟩,(R Z3263 u119 119),(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5472 u91 91) u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1221,Z6682,Z1221,Z1221⟩,⟨Z2634,(R (R Z7831 u47 47) u64 64),Z2634,Z2634⟩,Z3710⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z5638 u32 32) u96 96),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R Z1446 u96 96),Z6961,(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R (R Z2880 u40 40) u64 64),(R (R Z3922 u32 32) u96 96)⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z6042,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1805,Z7229,Z1805,Z1805⟩,(R u121 Z3039 121),(R (R (R Z4462 u32 32) u96 96) u126 126)⟩,⟨⟨(R u68 Z1012 68),Z6358,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2224,(R Z7500 u64 64),Z2224,Z2224⟩,Z3372,(R (R Z5122 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5515 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1279 121),(R (R Z6763 u64 64) u70 70),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2680,Z3759⟩,⟨⟨(R Z462 u14 14),(R Z5756 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1497,(R (R Z7015 u64 64) u98 98),Z1497,Z1497⟩,(R u57 Z2928 57),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z6158 u47 47),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z7293,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,Z3098,(R Z4566 u106 106)⟩,⟨⟨(R u117 Z1069 117),Z6430,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2255,(R Z7577 u64 64),Z2255,Z2255⟩,Z3470,(R (R (R Z5240 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5349 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1146,Z6526,Z1146,Z1146⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),(R Z7659 u64 64),(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,Z3575⟩,⟨⟨(R u65 Z212 65),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1337,Z6901,Z1337,Z1337⟩,(R u53 Z2724 53),Z3829⟩,⟨⟨(R u4 Z560 4),(R Z5855 u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1569 15),Z7108,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u57 Z2948 57),(R (R (R Z4320 u32 32) u91 91) u96 96)⟩,⟨⟨Z917,Z6238,Z917,Z917⟩,⟨(R (R u104 Z2081 104) u112 112),Z7400,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,(R (R Z3232 u47 47) u64 64),(R (R Z4644 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,(R Z6602 u98 98),Z1182,Z1182⟩,⟨Z2576,(R (R Z7767 u47 47) u64 64),Z2576,Z2576⟩,Z3633⟩,⟨⟨Z334,(R (R (R Z5626 u32 32) u96 96) u109 109),Z334,Z334⟩,⟨Z1403,(R Z6929 u47 47),Z1403,Z1403⟩,(R u53 Z2762 53),Z3875⟩,⟨⟨(R u15 Z615 15),(R Z5986 u70 70),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1734 u38 38),(R Z7194 u98 98),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z3003 57),(R (R (R Z4438 u32 32) u96 96) u109 109)⟩,⟨⟨(R u4 Z982 4),Z6310,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2189,(R Z7458 u47 47),Z2189,Z2189⟩,(R (R Z3315 u96 96) u112 112),(R Z4730 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5494 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1231,(R Z6702 u47 47),Z1231,Z1231⟩,⟨Z2659,(R (R Z7852 u47 47) u64 64),Z2659,Z2659⟩,Z3722⟩,⟨⟨(R u1 Z395 1),(R (R Z5642 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1471,Z6971,Z1471,Z1471⟩,Z2903,Z4127⟩,⟨⟨(R u15 Z707 15),(R Z6098 u64 64),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1815,Z7243,Z1815,Z1815⟩,(R Z3074 u64 64),(R (R Z4467 u32 32) u96 96)⟩,⟨⟨Z1018,Z6382,Z1018,Z1018⟩,⟨Z2234,(R Z7509 u47 47),Z2234,Z2234⟩,Z3378,(R (R Z5126 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5519 u32 32) u96 96) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1299,(R Z6801 u70 70),Z1299,Z1299⟩,Z2693,Z3776⟩,⟨⟨(R u78 Z478 78),(R Z5774 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1505,(R Z7034 u47 47),Z1505,Z1505⟩,(R u121 Z2932 121),(R Z4246 u126 126)⟩,⟨⟨(R u65 Z843 65),Z6170,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,(R Z7299 u98 98),Z1977,Z1977⟩,Z3102,(R Z4576 u106 106)⟩,⟨⟨Z1088,(R Z6448 u64 64),Z1088,Z1088⟩,⟨Z2266,(R Z7587 u64 64),Z2266,Z2266⟩,Z3491,(R (R Z5244 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5403,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1158,(R Z6538 u98 98),Z1158,Z1158⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R Z7686 u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64)⟩,Z3585⟩,⟨⟨(R Z249 u14 14),(R (R (R Z5614 u32 32) u96 96) u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1344,Z6906,Z1344,Z1344⟩,(R u53 Z2729 53),Z3837⟩,⟨⟨(R u4 Z566 4),(R Z5866 u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1573 15),(R Z7136 u64 64),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u57 Z2952 57),(R Z4368 u91 91)⟩,⟨⟨Z941,(R Z6262 u98 98),Z941,Z941⟩,⟨(R u57 Z2095 57),Z7411,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3237 u47 47),(R (R Z4668 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1205,(R (R Z6626 u64 64) u98 98),Z1205,Z1205⟩,⟨Z2601,(R Z7794 u47 47),Z2601,Z2601⟩,Z3644⟩,⟨⟨(R u4 Z345 4),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1420 u32 32),Z6935,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u53 Z2810 53),Z3879⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z6002 u70 70),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1765,Z7202,Z1765,Z1765⟩,(R u57 Z3013 57),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R u4 Z989 4),Z6330,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2212 u47 47),Z7472,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3337,(R (R (R Z5089 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5504 u91 91) u126 126),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1235,(R Z6712 u64 64),Z1235,Z1235⟩,(R Z2665 u119 119),Z3733⟩,⟨⟨(R u65 Z424 65),(R (R Z5646 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1475,(R Z6981 u64 64),Z1475,Z1475⟩,(R u57 Z2914 57),(R (R Z4139 u32 32) u96 96)⟩,⟨⟨(R u15 Z713 15),Z6114,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1827 4),(R Z7262 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z3086,(R Z4524 u109 109)⟩,⟨⟨(R u53 Z1038 53),(R Z6400 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2239,(R Z7521 u64 64),Z2239,Z2239⟩,Z3413,(R (R Z5195 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5583,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1310,(R Z6824 u70 70),Z1310,Z1310⟩,Z2703,Z3786⟩,⟨⟨(R u15 Z512 15),(R Z5779 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z7042,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u121 Z2936 121),(R (R Z4264 u32 32) u96 96)⟩,⟨⟨Z882,Z6186,Z882,Z882⟩,⟨(R u104 Z2008 104),(R Z7331 u64 64),(R u104 Z2008 104),(R u104 Z2008 104)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4586 u106 106)⟩,⟨⟨Z1103,Z6466,Z1103,Z1103⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7604 u64 64),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3500,(R (R (R Z5314 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5408,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1166,Z6562,Z1166,Z1166⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7704 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3593⟩,⟨⟨Z281,(R (R (R Z5618 u32 32) u96 96) u112 112),Z281,Z281⟩,⟨Z1358,(R Z6914 u47 47),Z1358,Z1358⟩,(R u53 Z2736 53),Z3859⟩,⟨⟨(R u68 Z581 68),(R Z5954 u70 70),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z7177,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,(R u57 Z2956 57),Z4398⟩,⟨⟨(R Z967 u91 91),(R Z6284 u47 47),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2138,(R Z7433 u64 64),Z2138,Z2138⟩,Z3256,Z4683⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1211,Z6646,Z1211,Z1211⟩,⟨(R Z2610 u98 98),(R (R (R Z7816 u47 47) u64 64) u98 98),(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3680⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z6945 u64 64),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,(R u53 Z2820 53),Z3883⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z6026 u64 64) u70 70),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1789,Z7218,Z1789,Z1789⟩,(R u121 Z3027 121),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨(R u68 Z1004 68),(R Z6346 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2217,(R (R Z7487 u47 47) u64 64),Z2217,Z2217⟩,Z3353,(R (R Z5118 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u57 Z1250 57),(R Z6719 u70 70),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2669,Z3739⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5650 u32 32) u96 96) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,Z6992,Z1487,Z1487⟩,(R u57 Z2921 57),(R Z4182 u126 126)⟩,⟨⟨(R u15 Z722 15),Z6130,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1838 4),(R Z7286 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z3094,(R Z4546 u126 126)⟩,⟨⟨(R u117 Z1059 117),Z6414,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2243,Z7567,Z2243,Z2243⟩,Z3420,(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1316,(R (R Z6847 u64 64) u70 70),Z1316,Z1316⟩,Z2713,Z3794⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5785 u106 106),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u78 Z1543 78),Z7072,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u121 Z2940 121),Z4290⟩,⟨⟨Z895,Z6206,Z895,Z895⟩,⟨(R (R Z2029 u101 101) u119 119),(R Z7342 u64 64),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,(R u121 (R u117 Z3142 117) 121),Z4604⟩,⟨⟨(R (R Z1125 u70 70) u118 118),(R Z6490 u64 64),(R (R Z1125 u70 70) u118 118),(R (R Z1125 u70 70) u118 118)⟩,⟨(R (R Z2294 u106 106) u112 112),Z7633,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,Z3538,(R (R Z5341 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5346 u32 32) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1134,Z6506,Z1134,Z1134⟩,⟨(R Z2321 u47 47),(R Z7649 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3550⟩,⟨⟨Z175,(R (R Z5607 u32 32) u96 96),Z175,Z175⟩,⟨Z1329,Z6888,Z1329,Z1329⟩,Z2718,Z3823⟩,⟨⟨(R u4 Z554 4),Z5811,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1566,Z7096,Z1566,Z1566⟩,(R u121 Z2945 121),Z4310⟩,⟨⟨Z914,(R Z6230 u64 64),Z914,Z914⟩,⟨(R u104 Z2066 104),(R Z7389 u47 47),(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R (R Z3182 u46 46) u64 64),(R Z4632 u109 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1178 u119 119),Z6594,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7753 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3602⟩,⟨⟨(R Z329 u79 79),(R (R (R Z5623 u32 32) u96 96) u126 126),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1394,Z6923,Z1394,Z1394⟩,(R u53 Z2755 53),Z3868⟩,⟨⟨(R u68 Z590 68),(R Z5974 u70 70),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1706 u98 98) u101 101),Z7190,(R (R Z1706 u98 98) u101 101),(R (R Z1706 u98 98) u101 101)⟩,(R u57 Z3000 57),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩,⟨⟨(R u4 Z976 4),Z6298,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2157 u46 46),(R Z7443 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3295,Z4708⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5478 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1224,(R Z6685 u64 64),Z1224,Z1224⟩,⟨Z2635,(R Z7832 u64 64),Z2635,Z2635⟩,Z3718⟩,⟨⟨Z387,(R (R Z5639 u32 32) u96 96),Z387,Z387⟩,⟨Z1447,Z6962,Z1447,Z1447⟩,(R Z2881 u64 64),(R Z3934 u106 106)⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z6062,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1808,(R Z7235 u47 47),Z1808,Z1808⟩,Z3052,(R (R (R Z4464 u32 32) u96 96) u126 126)⟩,⟨⟨(R u68 Z1013 68),Z6362,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2225,Z7501,Z2225,Z2225⟩,Z3373,(R (R Z5123 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5516 u32 32) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u121 Z1280 121),(R Z6781 u70 70),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2689,Z3762⟩,⟨⟨Z464,(R Z5757 u106 106),Z464,Z464⟩,⟨Z1498,(R Z7021 u64 64),Z1498,Z1498⟩,(R u57 Z2929 57),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z6162,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z7295,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,Z3099,(R Z4567 u106 106)⟩,⟨⟨Z1070,(R Z6438 u47 47),Z1070,Z1070⟩,⟨Z2256,Z7579,Z2256,Z2256⟩,Z3471,(R (R Z5241 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5350 u32 32) u96 96) u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1151,(R Z6530 u64 64),Z1151,Z1151⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R Z7666 u64 64) u98 98),(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,Z3577⟩,⟨⟨(R u65 Z213 65),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1338,Z6902,Z1338,Z1338⟩,(R u53 Z2725 53),Z3830⟩,⟨⟨(R u4 Z561 4),Z5856,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u15 Z1570 15),(R Z7115 u47 47),(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u57 Z2949 57),(R (R Z4338 u91 91) u109 109)⟩,⟨⟨Z935,Z6246,Z935,Z935⟩,⟨Z2083,Z7401,Z2083,Z2083⟩,(R Z3233 u64 64),(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1186,(R Z6610 u98 98),Z1186,Z1186⟩,⟨Z2581,(R Z7779 u47 47),Z2581,Z2581⟩,Z3635⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1404,(R Z6931 u64 64),Z1404,Z1404⟩,(R u53 Z2807 53),Z3876⟩,⟨⟨(R Z624 u14 14),(R Z5990 u70 70),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R Z1735 u38 38),Z7197,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z3010 57),(R (R (R Z4440 u32 32) u96 96) u109 109)⟩,⟨⟨(R u4 Z984 4),Z6314,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2193,(R Z7460 u64 64),Z2193,Z2193⟩,(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R Z5060 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5498 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1232 u96 96),(R (R Z6706 u47 47) u64 64),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2660 u119 119),Z3726⟩,⟨⟨(R u1 Z396 1),(R (R Z5643 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1472,Z6972,Z1472,Z1472⟩,(R u104 Z2904 104),Z4128⟩,⟨⟨(R u15 Z708 15),(R Z6100 u64 64),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1816,(R Z7245 u47 47),Z1816,Z1816⟩,(R Z3075 u64 64),(R (R Z4468 u32 32) u96 96)⟩,⟨⟨Z1023,(R Z6390 u47 47),Z1023,Z1023⟩,⟨Z2236,Z7510,Z2236,Z2236⟩,Z3380,Z5183⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5520 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1300,(R (R Z6803 u47 47) u70 70),Z1300,Z1300⟩,Z2694,Z3778⟩,⟨⟨(R Z490 u106 106),(R Z5775 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1507,(R (R Z7035 u47 47) u64 64),Z1507,Z1507⟩,(R u121 Z2933 121),Z4252⟩,⟨⟨(R u65 Z845 65),Z6174,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z7304 u47 47),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,Z3103,(R Z4579 u106 106)⟩,⟨⟨Z1090,Z6450,Z1090,Z1090⟩,⟨Z2276,Z7588,Z2276,Z2276⟩,Z3493,(R (R (R Z5245 u32 32) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5404,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1160,Z6542,Z1160,Z1160⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7687 u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3586⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1346,Z6908,Z1346,Z1346⟩,(R u53 Z2731 53),Z3839⟩,⟨⟨(R u68 Z574 68),(R Z5871 u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1594,(R (R Z7171 u47 47) u64 64),Z1594,Z1594⟩,(R u57 Z2953 57),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨Z942,Z6266,Z942,Z942⟩,⟨(R u121 Z2123 121),(R Z7422 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3243,Z4674⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1207 u32 32),(R (R Z6628 u64 64) u98 98),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2607 u98 98) u118 118),(R (R Z7795 u47 47) u64 64),(R (R Z2607 u98 98) u118 118),(R (R Z2607 u98 98) u118 118)⟩,Z3645⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1435,Z6937,Z1435,Z1435⟩,(R u53 Z2817 53),Z3880⟩,⟨⟨(R u78 Z679 78),(R Z6010 u70 70),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1782,Z7204,Z1782,Z1782⟩,(R u57 Z3014 57),(R (R Z4448 u32 32) u96 96)⟩,⟨⟨(R u4 Z990 4),(R Z6338 u47 47),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2213,(R Z7480 u47 47),Z2213,Z2213⟩,Z3341,(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5505 u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u57 Z1239 57),(R Z6715 u70 70),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2666,Z3735⟩,⟨⟨(R u65 Z427 65),(R (R Z5647 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1476,Z6983,Z1476,Z1476⟩,(R u57 Z2916 57),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨(R u15 Z716 15),Z6118,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1828 4),(R Z7264 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z3090,(R Z4528 u112 112)⟩,⟨⟨(R u117 Z1053 117),Z6402,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2240,Z7526,Z2240,Z2240⟩,Z3415,(R Z5198 u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5585,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1311,(R (R Z6826 u47 47) u70 70),Z1311,Z1311⟩,Z2706,Z3789⟩,⟨⟨Z517,(R Z5780 u106 106),Z517,Z517⟩,⟨Z1531,Z7044,Z1531,Z1531⟩,(R u121 Z2937 121),Z4272⟩,⟨⟨Z885,Z6190,Z885,Z885⟩,⟨(R u104 Z2010 104),Z7332,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4592 u109 109)⟩,⟨⟨Z1104,Z6474,Z1104,Z1104⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z7611 u64 64) u98 98),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3505,(R (R Z5317 u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5409,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,(R Z6566 u64 64),Z1167,Z1167⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7715 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3594⟩,⟨⟨(R u15 Z301 15),(R (R Z5619 u32 32) u96 96),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1363,(R Z6916 u64 64),Z1363,Z1363⟩,(R u117 Z2748 117),Z3860⟩,⟨⟨(R u68 Z583 68),(R Z5958 u70 70),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1603 u79 79) u96 96),Z7179,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u121 Z2974 121),(R Z4414 u126 126)⟩,⟨⟨(R Z968 u91 91),Z6286,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2140,Z7434,Z2140,Z2140⟩,(R Z3258 u119 119),(R Z4688 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5462 u91 91) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1212,(R Z6650 u64 64),Z1212,Z1212⟩,⟨(R (R Z2611 u98 98) u118 118),(R (R Z7817 u64 64) u98 98),(R (R Z2611 u98 98) u118 118),(R (R Z2611 u98 98) u118 118)⟩,Z3682⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R (R Z1443 u91 91) u96 96),Z6948,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,(R u53 Z2821 53),Z3884⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z6028 u64 64) u70 70),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1799,Z7220,Z1799,Z1799⟩,(R u121 Z3028 121),(R (R Z4456 u32 32) u96 96)⟩,⟨⟨(R u68 Z1006 68),(R Z6348 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2219,(R Z7488 u64 64),Z2219,Z2219⟩,Z3355,(R (R (R Z5119 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5512 u32 32) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1268 121),(R (R Z6730 u64 64) u70 70),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2671,Z3741⟩,⟨⟨Z436,(R (R Z5651 u32 32) u96 96),Z436,Z436⟩,⟨Z1490,(R Z7000 u64 64),Z1490,Z1490⟩,(R u57 Z2922 57),Z4186⟩,⟨⟨Z758,(R Z6138 u98 98),Z758,Z758⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z7290 u47 47),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,Z3095,(R Z4548 u126 126)⟩,⟨⟨(R u117 Z1064 117),Z6416,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2245,Z7568,Z2245,Z2245⟩,Z3422,(R (R (R Z5237 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5603 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1317,(R (R Z6868 u64 64) u70 70),Z1317,Z1317⟩,Z2714,Z3799⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z5787 u106 106),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1548 u96 96) u126 126),Z7073,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,(R u121 Z2941 121),Z4291⟩,⟨⟨Z901,Z6213,Z901,Z901⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z7350 u47 47),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,(R u121 (R u117 Z3149 117) 121),Z4608⟩,⟨⟨(R (R Z1126 u70 70) u118 118),(R Z6492 u64 64),(R (R Z1126 u70 70) u118 118),(R (R Z1126 u70 70) u118 118)⟩,⟨(R (R Z2316 u46 46) u47 47),Z7641,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3540,(R (R (R Z5342 u32 32) u96 96) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22628 ok22628)
