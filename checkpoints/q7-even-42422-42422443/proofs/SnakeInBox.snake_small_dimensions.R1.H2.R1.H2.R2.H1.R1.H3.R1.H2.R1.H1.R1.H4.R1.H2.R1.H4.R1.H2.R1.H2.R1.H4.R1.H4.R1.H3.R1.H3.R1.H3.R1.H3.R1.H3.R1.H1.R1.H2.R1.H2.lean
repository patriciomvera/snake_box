import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s31357 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3350935) (lf 846766894060372004) (lf 155659)) (node (lf 8412526040113757855876) (lf 9371783753541599313964) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564270279) (lf 9371954907919625748556) (lf 14564270279) (lf 14564270279)) (node (lf 134705543946405) (lf 1044959921408114758) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1812062219) (lf 3506547) (lf 1044953867785846872) (lf 1812062219)) (node (lf 103915728511117) (lf 9150548926545760272430) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071971074416656582) (lf 119861129461846) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7315497005) (lf 738667311011233804) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 837769595174993974) (lf 12013723795) (lf 12013723795)) (node (lf 12685058197) (lf 9150566944242804670516) (lf 12685058197) (lf 12685058197)) (node (lf 118761685926086) (lf 1022405085738827788) (lf 118761685926086) (lf 118761685926086)) (node (lf 8523800631) (lf 693635710636474388) (lf 8523800631) (lf 8523800631))) (node (node (lf 6241345557) (lf 1135026961791287386) (lf 6241345557) (lf 6241345557)) (node (lf 69823216705583) (lf 8265060181606887161914) (lf 69823216705583) (lf 69823216705583)) (node (lf 139103053766861) (lf 1022435873004388378) (lf 139103053766861) (lf 139103053766861)) (node (lf 3244301) (lf 936831192174034966) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3244369) (lf 91265773846566) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1144008871808499756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 8265105228598277226574) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1044962122311188646) (lf 1044959922884509788) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 112711552835723) (lf 3539325) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510375) (lf 138550143057966) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085573325) (lf 9298276023513268551766) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911023) (lf 8117414146134136815628) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256632912558071889926) (lf 12482723847) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1499289) (lf 837769591886659638) (lf 1499289) (lf 1499289)) (node (lf 123709622509721) (lf 1022398488803180558) (lf 123709622509721) (lf 123709622509721)) (node (lf 1007675) (lf 7231862348601457147924) (lf 1007675) (lf 1007675))) (node (node (lf 10478164998019837231116) (lf 1144039658738401380) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 42336097181763) (lf 8412679170193105797178) (lf 42336097181763) (lf 42336097181763)) (node (lf 12913153249393756520526) (lf 1022438072430329888) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3178785) (lf 990876586725834778) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1171591) (lf 3391835) (lf 8560262124484747264048) (lf 1171591)) (node (lf 15637815465) (lf 138550008840236) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947084) (lf 9371972923417646891086) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020816129425576) (lf 7231790286609372577804) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13892968591) (lf 918828890909671468) (lf 13892968591) (lf 13892968591)) (node (lf 11879686313) (lf 8264979113515059462196) (lf 11879686313) (lf 11879686313)) (node (lf 6107619411) (lf 9372063002007264231514) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 990868890144440332) (lf 2007251) (lf 2007251))) (node (node (lf 2214797333) (lf 13825515598) (lf 2214797333) (lf 2214797333)) (node (lf 103916399648923) (lf 113261912113206) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357895706) (lf 846758100450377748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800639) (lf 7969840197942238478356) (lf 8523800639) (lf 8523800639))) (node (node (lf 1319057) (lf 17046757502) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 126456320278586) (lf 1630279) (lf 1630279)) (node (lf 53332555735073) (lf 1022424878693253158) (lf 53332555735073) (lf 53332555735073)) (node (lf 3375405) (lf 792721501656055840) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384583) (lf 3408231) (lf 114355518177342) (lf 1384583)) (node (lf 1417261) (lf 9297978763947629002798) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 1144034160575987796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 7969687071156861091852) (lf 1941707) (lf 1941707))) (node (node (lf 14026940559) (lf 837768490630152197) (lf 14026940559) (lf 14026940559)) (node (lf 12550856883) (lf 113261777895476) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726246480931749908) (lf 9372063007504822370404) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852564565) (lf 8117288046444081840142) (lf 7852564565) (lf 7852564565))) (node (node (lf 6107127819) (lf 1026938371845161046) (lf 6107127819) (lf 6107127819)) (node (lf 68723570810925) (lf 123157516910646) (lf 68723570810925) (lf 68723570810925)) (node (lf 6241869909) (lf 1022425977131155478) (lf 6241869909) (lf 6241869909)) (node (lf 3195139) (lf 8117540251321749930004) (lf 3195139) (lf 3195139))) (node (node (lf 55528894275619) (lf 9371756731943835041836) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466154191170060422) (lf 13690896460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 827491) (lf 103360737558588) (lf 827491) (lf 827491)) (node (lf 3506485) (lf 8560172043696106668064) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 7969840206738331500580) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 112161729380396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012101) (lf 136353133035596) (lf 15638012101) (lf 15638012101)) (node (lf 9003056068993060733092) (lf 1022438075651555408) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 9298140893534214635566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074416623758) (lf 8412724221582542372950) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16980484301) (lf 6936768482219049484300) (lf 16980484301) (lf 16980484301))) (node (node (lf 7748434236364146507923) (lf 12214902838) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 9298167918430513791028) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211594469526) (lf 846753702403866636) (lf 118211594469526) (lf 118211594469526)) (node (lf 2039929) (lf 8559982885914686996500) (lf 2039929) (lf 2039929))) (node (node (lf 2214764557) (lf 1035951068658057312) (lf 2214764557) (lf 2214764557)) (node (lf 1548449) (lf 9371864826031473524794) (lf 1548449) (lf 1548449)) (node (lf 138553297944780) (lf 1022407286104293408) (lf 138553297944780) (lf 138553297944780)) (node (lf 3244303) (lf 7969714100451206758426) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106501) (lf 3391829) (lf 846773491130138672) (lf 106501)) (node (lf 7046766631) (lf 9298122878036193493036) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 9150548944137946316878) (lf 13758980235) (lf 13758980235)) (node (lf 57731273498665) (lf 6124958620587021942796) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 792729753094504590) (lf 9372080992216517935150) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 123709085556937) (lf 123159932829786) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144045712428351662) (lf 936825693676224524) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10256777044238822162438) (lf 112159112200268) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2039989) (lf 102266795671606) (lf 2039989) (lf 2039989)) (node (lf 136904298930329) (lf 1022413881966198798) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056379) (lf 7969741118750436147220) (lf 2056379) (lf 2056379))) (node (node (lf 10805764239) (lf 1144040758115811430) (lf 10805764239) (lf 10805764239)) (node (lf 55530505183301) (lf 9371909862027747311674) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690051153) (lf 1022413883442593828) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326241) (lf 738678303980027936) (lf 3326241) (lf 3326241)))) (node (node (node (lf 139271) (lf 3539291) (lf 103360401752124) (lf 139271)) (node (lf 3959791659) (lf 9372080991117006307372) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301387) (lf 139651802185806) (lf 121510062301387) (lf 121510062301387)) (node (lf 1117020815994978472) (lf 666609716973174796) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 2214731791) (lf 1008900880973791237) (lf 2214731791) (lf 2214731791)) (node (lf 3691421747) (lf 9371783757939645825076) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 126458870415456) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 6493920524759159963662) (lf 1859795) (lf 1859795))) (node (node (lf 1253527) (lf 1144027563976278094) (lf 1253527) (lf 1253527)) (node (lf 1126003273486450842) (lf 1026920777310175286) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 121510733373595) (lf 124804502372372) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457101795695841518534718) (lf 882786895388983316) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1335331) (lf 6862972516317008347180) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 9372062984415078187066) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510288929) (lf 1022438072832983078) (lf 6510288929) (lf 6510288929)) (node (lf 3359023) (lf 7674692299359418548256) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1384581) (lf 3228009) (lf 127550328913982) (lf 1384581)) (node (lf 33538393350157) (lf 9150422825756193669166) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 1144037459110920276) (lf 1695823) (lf 1695823)) (node (lf 1958091) (lf 6493974566855176880140) (lf 1958091) (lf 1958091))) (node (node (lf 11879587985) (lf 918833289090400308) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 1008905279020630068) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 139653412798566) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712114405) (lf 8117315068041846112270) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698111123) (lf 1117010364392734806) (lf 14698111123) (lf 14698111123)) (node (lf 12685107373) (lf 9371972910223507357750) (lf 12685107373) (lf 12685107373)) (node (lf 53332555767885) (lf 1022438071759241238) (lf 53332555767885) (lf 53332555767885)) (node (lf 3416479) (lf 8560280123490093989908) (lf 3416479) (lf 3416479))) (node (node (lf 88255274378863047984037892) (lf 7896026213243641315372) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 8265105227498765598796) (lf 4899528773) (lf 4899528773)) (node (lf 1876195) (lf 124808529051710) (lf 1876195) (lf 1876195)) (node (lf 3424567) (lf 936836689732173856) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 8117450188125295378468) (lf 1597573)) (node (lf 100617059360931) (lf 8043708252224643252268) (lf 100617059360931) (lf 100617059360931)) (node (lf 1663051) (lf 9372081008709192351820) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 990910671921840216) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13624369291) (lf 3187075) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 9298167915131978907694) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412365) (lf 125358687682646) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735143) (lf 8117360102938608271372) (lf 8523735143) (lf 8523735143))) (node (node (lf 5704458261) (lf 1135007170716205110) (lf 5704458261) (lf 5704458261)) (node (lf 34638307581975) (lf 126455917625396) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 1022425976460066828) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466164312) (lf 720657308400746516) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6241394701) (lf 1144037459715145824) (lf 6241394701) (lf 6241394701)) (node (lf 4765294659) (lf 963872580610719802) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701915) (lf 1022420480244023328) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 6936714446720102334490) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3539285) (lf 7969840213335401267248) (lf 1155205)) (node (lf 11342766245) (lf 9371927868729675431980) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 8412697195586731589710) (lf 14698504387) (lf 14698504387)) (node (lf 13282196222757233557544) (lf 7969633027961332547596) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 9961593089371192508422) (lf 3178881) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071952929991475342) (lf 8412535051706494795828) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1008921229322190992) (lf 125358956118106) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974947) (lf 1044912086343729164) (lf 974947) (lf 974947))) (node (node (lf 12282159251) (lf 13691297868) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 7600977392753112088630) (lf 1531963) (lf 1531963)) (node (lf 1117012018962432152) (lf 1044959917650018318) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 139104127525053) (lf 7674638249566820237332) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10738679958) (lf 16644104312) (lf 10738679958) (lf 10738679958)) (node (lf 97926681115941660810297348) (lf 8412724206189379584058) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338137) (lf 1022431475628900388) (lf 6510338137) (lf 6510338137)) (node (lf 3309861) (lf 7231871362397781671968) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335889) (lf 3318163) (lf 8117540273311982485564) (lf 335889)) (node (lf 11611234467) (lf 9150395804158429397038) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 1035945568885194836) (lf 121510062301381) (lf 121510062301381)) (node (lf 909387) (lf 6936651388628737638412) (lf 909387) (lf 909387))) (node (node (lf 3288473613) (lf 1116987274514333740) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 8043699249423435006004) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 139653010145376) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 675618015739559950) (lf 2007157) (lf 2007157))) (node (node (lf 14563877013) (lf 125353251864660) (lf 14563877013) (lf 14563877013)) (node (lf 1548349) (lf 8265105215404137693238) (lf 1548349) (lf 1548349)) (node (lf 9224362949183415074970) (lf 1022435872601735188) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114808558) (lf 81370169196564) (lf 17114808558) (lf 17114808558))) (node (node (lf 11476967587) (lf 9371729710346070769708) (lf 11476967587) (lf 11476967587)) (node (lf 118211393167559) (lf 8043708269816829296716) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709890896033) (lf 1022438073504071728) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244337) (lf 882793492458749984) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646737) (lf 3506539) (lf 8117504250012521594950) (lf 1646737)) (node (lf 90673421238059478307651620) (lf 8043708253324154880046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232104501263) (lf 16643981396) (lf 52232104501263) (lf 52232104501263)) (node (lf 1663147) (lf 7674566187574735667212) (lf 1663147) (lf 1663147))) (node (node (lf 1204243) (lf 1008905281503756340) (lf 1204243) (lf 1204243)) (node (lf 11363716799950764785700) (lf 1135006070466052148) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 103367511432038939215151174) (lf 139654620758136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443547829) (lf 8117360104038119899150) (lf 16443547829) (lf 16443547829))) (node (node (lf 120409073868939) (lf 1144031962022789206) (lf 120409073868939) (lf 120409073868939)) (node (lf 139100906021037) (lf 138550679928886) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321741) (lf 1022407285701640218) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 720658407912374294) (lf 3178761) (lf 3178761))) (node (node (lf 125905692565667) (lf 7527109346167288709164) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416069) (lf 9371909871923351961676) (lf 5436416069) (lf 5436416069)) (node (lf 1876069) (lf 127558583386174) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 8560262115688654241824) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 8117360117232259432486) (lf 1597575)) (node (lf 6715398561535624495238) (lf 963864884029325356) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5167996939) (lf 13825114190) (lf 5167996939) (lf 5167996939)) (node (lf 128108608413863) (lf 118755510960216) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5167489035) (lf 3416479) (lf 5167489035) (lf 5167489035)) (node (lf 34637904994319) (lf 126455514972206) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396644407632502292496) (lf 9298194958719975735382) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523735087) (lf 7231970430594467725324) (lf 8523735087) (lf 8523735087))) (node (node (lf 810731505810817156) (lf 981886982274367546) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282290327) (lf 9298276004821570879540) (lf 12282290327) (lf 12282290327)) (node (lf 103972048106303450790821912) (lf 1022438071088152588) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905574121688) (lf 720657310548230164) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 6241624085) (lf 15301927012) (lf 6241624085) (lf 6241624085)) (node (lf 13624729795) (lf 1135009369000935482) (lf 13624729795) (lf 13624729795)) (node (lf 52232909938767) (lf 1022424878290599968) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326231) (lf 7969840201240773361690) (lf 3326231) (lf 3326231)))) (node (node (node (lf 122887) (lf 3178841) (lf 1044931877553029168) (lf 122887)) (node (lf 11879653541) (lf 125355869110316) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 9371927887421373104206) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915945) (lf 6051198665889813790732) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13892722831) (lf 819749699107340332) (lf 13892722831) (lf 13892722831)) (node (lf 1369121227708629008) (lf 7527109350565335220276) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 5839167571) (lf 136354072559706) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 8117459182130410602508) (lf 811059) (lf 811059))) (node (node (lf 7896026202252887867526) (lf 963883578881130574) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550665754) (lf 112162400469046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52233044189211) (lf 1022407285298987028) (lf 52233044189211) (lf 52233044189211)) (node (lf 1139548160517701820) (lf 8560081965106489327636) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1318945) (lf 16912539772) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 8486529196882861523002) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338081) (lf 1044959919126413348) (lf 6510338081) (lf 6510338081)) (node (lf 3227943) (lf 792721499508572192) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598057) (lf 3424613) (lf 107758448312382) (lf 598057)) (node (lf 12550791339) (lf 8412535048407959912494) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 1008926169741606996) (lf 121510062301325) (lf 121510062301325)) (node (lf 614443) (lf 6051225687487578062860) (lf 614443) (lf 614443))) (node (node (lf 5436219409) (lf 11678031918) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 927840484922605620) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 9150621013826612281444) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131061) (lf 720654009865863182) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 981902375437156438) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 119858981978166) (lf 4094124077) (lf 4094124077)) (node (lf 53332555817037) (lf 1044959918052671508) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389599329) (lf 8117459186528457113620) (lf 8389599329) (lf 8389599329))) (node (node (lf 8338730055520019054755) (lf 8043591158634331406380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 9371873843126332932172) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709823844512) (lf 1022431477239513148) (lf 123709823844512) (lf 123709823844512)) (node (lf 3375413) (lf 990879885126254624) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7379454317793767374980) (lf 3359091) (lf 972891875030270032) (lf 7379454317793767374980)) (node (lf 103915460059301) (lf 9371873826633658515502) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967751) (lf 1144050653250650196) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315693645) (lf 8560009903114404757516) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094675) (lf 1116991672560844852) (lf 10403094675) (lf 10403094675)) (node (lf 11363716799950764670996) (lf 9298122882434240004148) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 119311441748167) (lf 1022398488668962828) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 8560172033800502018062) (lf 8121147479) (lf 8121147479))) (node (node (lf 4093911067) (lf 14630821978) (lf 4093911067) (lf 4093911067)) (node (lf 139100905971885) (lf 7600977394952135344186) (lf 139100905971885) (lf 139100905971885)) (node (lf 8389369941) (lf 1022420479841370138) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 738672806421889046) (lf 3293449) (lf 3293449))) (node (node (lf 6641602578041397330052) (lf 8264979109117012951084) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047094345) (lf 9371927886321861476428) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076771388835266596) (lf 1022431477910601798) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522875) (lf 6936723459416915230756) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286731) (lf 3547567) (lf 7231970443788607258660) (lf 286731)) (node (lf 1368103) (lf 7600977387255553949740) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 125358016593996) (lf 15638012103) (lf 15638012103)) (node (lf 9003074085041039229124) (lf 972891875365814352) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9597722763) (lf 3539315) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 9298122879135705120814) (lf 103915460010125) (lf 103915460010125)) (node (lf 936862535504150670) (lf 9150566962934502342742) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16980484325) (lf 6936723446222775697420) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161207443) (lf 918834388467810358) (lf 14161207443) (lf 14161207443)) (node (lf 16443220149) (lf 9298140896832749518900) (lf 16443220149) (lf 16443220149)) (node (lf 118761685926038) (lf 1022407284762116108) (lf 118761685926038) (lf 118761685926038)) (node (lf 7986798679) (lf 7969687075554907602964) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093861901) (lf 1144034161046044762) (lf 4093861901) (lf 4093861901)) (node (lf 69823216672815) (lf 8412634134196832010298) (lf 69823216672815) (lf 69823216672815)) (node (lf 139103322218701) (lf 1022438072027676698) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326221) (lf 1044917583902130198) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3260753) (lf 1044926379994890278) (lf 1597587)) (node (lf 1384489) (lf 8265105209906579554348) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 8412679181188222074958) (lf 13893214411) (lf 13893214411)) (node (lf 1071983720075411622) (lf 127558583386206) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524510351) (lf 139649654702126) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858316945) (lf 9372062999808240975958) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718415) (lf 846753702068322316) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256777027746147745798) (lf 12483354682) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 2039991) (lf 7896044233139708969014) (lf 2039991) (lf 2039991)) (node (lf 136903762043081) (lf 1022399588314824718) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072827) (lf 8117306064141126238228) (lf 2072827) (lf 2072827))) (node (node (lf 10478164998020239884300) (lf 15436128358) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 55530236715075) (lf 117660227125306) (lf 55530236715075) (lf 55530236715075)) (node (lf 12913288357932669026390) (lf 124805307940896) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3244321) (lf 6125057710773940551712) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1237127) (lf 3440987) (lf 882808885621538876) (lf 1237127)) (node (lf 1908905) (lf 139649520484396) (lf 1908905) (lf 1908905)) (node (lf 100344827939107644646129676) (lf 126457662455886) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1049465172316979368) (lf 7305577262904345001996) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7600842263877932630150) (lf 94566926155820) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879686289) (lf 8412553066105004310580) (lf 11879686289) (lf 11879686289)) (node (lf 5839151171) (lf 9372081016405773746266) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 8560280119092047478796) (lf 2007219) (lf 2007219))) (node (node (lf 5972893717) (lf 13825531982) (lf 5972893717) (lf 5972893717)) (node (lf 103916399583387) (lf 9371873831031705026614) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584816600607743361050) (lf 1022420479438716948) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523735135) (lf 8117414150532183326740) (lf 8523735135) (lf 8523735135))) (node (node (lf 15100813457) (lf 1135043454465704056) (lf 15100813457) (lf 15100813457)) (node (lf 47834057990211) (lf 136351925076026) (lf 47834057990211) (lf 47834057990211)) (node (lf 6510321697) (lf 1022425978204897318) (lf 6510321697) (lf 6510321697)) (node (lf 3440941) (lf 8560081971703559094304) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646727) (lf 3424615) (lf 1044949469739221054) (lf 1646727)) (node (lf 24741897609229) (lf 8264979110216524578862) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 1026943867054456916) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941675) (lf 8117261023746805940236) (lf 1941675) (lf 1941675))) (node (node (lf 10805715085) (lf 837768495663366196) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 9150512901047276126260) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400518164) (lf 9372081021903331885156) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852564533) (lf 8560009904213916385294) (lf 7852564533) (lf 7852564533))) (node (node (lf 6107389979) (lf 1035945571099918422) (lf 6107389979) (lf 6107389979)) (node (lf 8389107765) (lf 9371954895824997842998) (lf 8389107765) (lf 8389107765)) (node (lf 68725718605901) (lf 1022431474689376278) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227907) (lf 972858889681436692) (lf 3227907) (lf 3227907))) (node (node (lf 55528894308389) (lf 6863008545114027376684) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489772093574) (lf 1135019264605585484) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 843875) (lf 1044959920737026108) (lf 843875) (lf 843875)) (node (lf 3522869) (lf 8117459193125526880288) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 846766896207855652) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 9371864818334892130348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564335817) (lf 138552156323916) (lf 14564335817) (lf 14564335817)) (node (lf 9003074083391570215076) (lf 114355853836368) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 9371927869829187059758) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071970524325265550) (lf 123159664394326) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980484269) (lf 792710504392294412) (lf 16980484269) (lf 16980484269))) (node (node (lf 1220629) (lf 12214919222) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 9371954894725486215220) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 1022420478901846028) (lf 1777753) (lf 1777753)) (node (lf 8121147481) (lf 6125039689778361270292) (lf 8121147481) (lf 8121147481))) (node (node (lf 4093911061) (lf 15033475168) (lf 4093911061) (lf 4093911061)) (node (lf 1450145) (lf 7896134307331279798330) (lf 1450145) (lf 1450145)) (node (lf 138553499295948) (lf 1022408385615937568) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260687) (lf 8117288053041151606810) (lf 3260687) (lf 3260687)))) (node (node (node (lf 172037) (lf 3424597) (lf 7231970450385677025328) (lf 172037)) (node (lf 3288670245) (lf 119858310889516) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 9298122896727891165262) (lf 13893198019) (lf 13893198019)) (node (lf 66527500738633) (lf 6493893502061884063756) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918828891648401540) (lf 3473791) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1071953480082866342) (lf 6863008549512073887796) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 123709085556881) (lf 9298167939321234718810) (lf 123709085556881) (lf 123709085556881)) (node (lf 958563) (lf 972854491232059404) (lf 958563) (lf 958563))) (node (node (lf 118207768879251) (lf 1008918473160097797) (lf 118207768879251) (lf 118207768879251)) (node (lf 2039977) (lf 9150422830154240180278) (lf 2039977) (lf 2039977)) (node (lf 1117015867454570696) (lf 1022425976594284558) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2072701) (lf 8117315071340380995604) (lf 2072701) (lf 2072701))) (node (node (lf 10403111055) (lf 16643981317) (lf 10403111055) (lf 10403111055)) (node (lf 55531042086981) (lf 119859250413626) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338141) (lf 1022420480512458788) (lf 6510338141) (lf 6510338141)) (node (lf 3178789) (lf 8560027928508030550048) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598023) (lf 3162463) (lf 1044938474622795836) (lf 598023)) (node (lf 3959808043) (lf 6862999539014284247086) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 9372062995410194464846) (lf 114912724082829) (lf 114912724082829)) (node (lf 893027) (lf 8559955859918876213260) (lf 893027) (lf 893027))) (node (node (lf 3288473615) (lf 1008900883457245228) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 7600977391653600460852) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 9371981940512506298464) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 666610814337318926) (lf 1859763) (lf 1859763))) (node (node (lf 14563877015) (lf 119855693643860) (lf 14563877015) (lf 14563877015)) (node (lf 1126003273486385306) (lf 12214501430) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1126020867820241098) (lf 1022425976996937748) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17114808558) (lf 936830091722735636) (lf 17114808558) (lf 17114808558))) (node (node (lf 2617548835) (lf 7527055302971760164908) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 9372080998813587701818) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510223393) (lf 124805710594086) (lf 6510223393) (lf 6510223393)) (node (lf 3457327) (lf 7969840204539308245024) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646725) (lf 3309929) (lf 8560181070686570725444) (lf 1646725)) (node (lf 33538124849165) (lf 9297996778346138517550) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784583) (lf 15301640276) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958059) (lf 6936696424625011425292) (lf 1958059) (lf 1958059))) (node (node (lf 14027071633) (lf 98964972666932) (lf 14027071633) (lf 14027071633)) (node (lf 6863008549520194945170) (lf 1026919677798547508) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775720983) (lf 9298276032309361573990) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712114357) (lf 6936768483318561112078) (lf 16712114357) (lf 16712114357))) (node (node (lf 12550627467) (lf 1135024762163740677) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 126456051843126) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057749) (lf 124804636852246) (lf 68725987057749) (lf 68725987057749)) (node (lf 3449251) (lf 1044916484390502420) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414891845003001860) (lf 8043600165833586163756) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416071) (lf 117661435084876) (lf 5436416071) (lf 5436416071)) (node (lf 1892579) (lf 124809065988158) (lf 1892579) (lf 1892579)) (node (lf 3473719) (lf 8560226086891635212320) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 1044925280483524644) (lf 1138823)) (node (lf 127005338427555) (lf 113261241024556) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302231115) (lf 963883575726997582) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563847118798886) (lf 1022438076188426328) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 9371954891426951331886) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292552) (lf 9298185951520720978006) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7449927759) (lf 792710506539778060) (lf 7449927759) (lf 7449927759))) (node (node (lf 5704687637) (lf 918836583665713157) (lf 5704687637) (lf 5704687637)) (node (lf 11437512784544503578662) (lf 136351522422836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 1022431474018287628) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114409) (lf 7231844334202947633172) (lf 16712114409) (lf 16712114409))) (node (node (lf 6241624097) (lf 1035953267547095140) (lf 6241624097) (lf 6241624097)) (node (lf 13356277955) (lf 1008908577555513402) (lf 13356277955) (lf 13356277955)) (node (lf 53332690001999) (lf 1130506871300915232) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227927) (lf 8117306067439661121562) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1220741) (lf 3408215) (lf 846773493277622320) (lf 1220741)) (node (lf 11879653543) (lf 123156845821996) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 119860592590926) (lf 14698504331) (lf 14698504331)) (node (lf 136904835916005) (lf 8117206980551277395980) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81605370723237347941498886) (lf 3244417) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1450033) (lf 100067638165556) (lf 1450033) (lf 1450033)) (node (lf 1008921229322158224) (lf 9150612001129799385178) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974931) (lf 7674728317161321299980) (lf 974931) (lf 974931))) (node (node (lf 14429642899) (lf 1117004866700378188) (lf 14429642899) (lf 14429642899)) (node (lf 34638710399003) (lf 918834385179476022) (lf 34638710399003) (lf 34638710399003)) (node (lf 9150593986187843141784) (lf 1022399588717477908) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1139548161054703836) (lf 7969786154746709934100) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10738679950) (lf 16912449541) (lf 10738679950) (lf 10738679950)) (node (lf 125907840311491) (lf 123157785346106) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018337) (lf 1022435873675477028) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326245) (lf 7969741125347505913888) (lf 3326245) (lf 3326245)))) (node (node (node (lf 598033) (lf 3514795) (lf 972880879913992252) (lf 598033)) (node (lf 12550774955) (lf 9371756733043346669614) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 14362001492) (lf 130306155323589) (lf 130306155323589)) (node (lf 909355) (lf 675616914080448524) (lf 909355) (lf 909355))) (node (node (lf 5435957261) (lf 1135001673023848492) (lf 5435957261) (lf 5435957261)) (node (lf 3691405347) (lf 8412634130898297126964) (lf 3691405347) (lf 3691405347)) (node (lf 51133264076869) (lf 9372063005305799114848) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389599349) (lf 6051252710184853962766) (lf 8389599349) (lf 8389599349))) (node (node (lf 1319065) (lf 1089620) (lf 1319065) (lf 1319065)) (node (lf 33539064504365) (lf 117659958689846) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126020317460381850) (lf 990873288526495764) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8523849849) (lf 1044916484390240276) (lf 8523849849) (lf 8523849849))) (node (node (lf 12013838499) (lf 6862999537914772619308) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 8265069198701746569292) (lf 127007486189767) (lf 127007486189767)) (node (lf 123709622460577) (lf 124806381682736) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260721) (lf 891800691847708704) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1384601) (lf 3539307) (lf 8117540278809540624454) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 8265069182209072152622) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465414) (lf 16912449620) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023323630321834) (lf 7969714092754625363980) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1543675923) (lf 1026919680013271092) (lf 1543675923) (lf 1543675923)) (node (lf 11363716799950764785684) (lf 1144013269855010868) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 103367511432038939215151126) (lf 139654889193596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135043461982748852) (lf 8560081961807954444302) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 981886983751221386) (lf 1008926172224684122) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685058221) (lf 139650191573046) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 1022408385213284378) (lf 8389402717) (lf 8389402717)) (node (lf 3211529) (lf 7674566193072293806102) (lf 3211529) (lf 3211529))) (node (node (lf 125906229436579) (lf 7600896322462261133356) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286981) (lf 8412697194487219961932) (lf 5973286981) (lf 5973286981)) (node (lf 57731139018789) (lf 1022431477776384068) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 990879885260718112) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 8560081975002093977638) (lf 1204363)) (node (lf 8486285992611741450374) (lf 981879282807242796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107553867) (lf 1117005965339295822) (lf 6107553867) (lf 6107553867)) (node (lf 131407143297191) (lf 1044959922616074328) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5167521805) (lf 3441021) (lf 5167521805) (lf 5167521805)) (node (lf 34637770711055) (lf 9298194936729743179822) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396644407632502259728) (lf 136353804124246) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7449731119) (lf 7305757406889440149516) (lf 7449731119) (lf 7449731119))) (node (node (lf 98966046916740) (lf 1026922978548154426) (lf 98966046916740) (lf 98966046916740)) (node (lf 100617260679318) (lf 9372062981116543303732) (lf 100617260679318) (lf 100617260679318)) (node (lf 103972048137830297584074776) (lf 76972458491916) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1024123) (lf 8560009907512451268628) (lf 1024123) (lf 1024123))) (node (node (lf 6241624077) (lf 1117018060839911524) (lf 6241624077) (lf 6241624077)) (node (lf 14161600707) (lf 1144016568389894202) (lf 14161600707) (lf 14161600707)) (node (lf 69825364451415) (lf 1022425977802244128) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375389) (lf 8117414153830718210074) (lf 3375389) (lf 3375389)))) (node (node (node (lf 188423) (lf 3227993) (lf 8117459201921619902512) (lf 188423)) (node (lf 1384613) (lf 126455380754476) (lf 1384613) (lf 1384613)) (node (lf 51132458639373) (lf 9371954909019137376334) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835899593) (lf 6493920523659648335884) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113811198713999) (lf 837764092583575557) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702701) (lf 837768492375031860) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 138553095848026) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 8117504218126684389388) (lf 679987) (lf 679987))) (node (node (lf 1677910037) (lf 963883579015348302) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550600218) (lf 9371864823832450269238) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909905995) (lf 1022408384810631188) (lf 52232909905995) (lf 52232909905995)) (node (lf 9335178535360133824700) (lf 846758097967349780) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1297089471455625232) (lf 17046683653) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026930679425286276) (lf 125356808634426) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332555800657) (lf 1022413883576811558) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260711) (lf 7674638256163890004000) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605869320014184452) (lf 3457381) (lf 1044942872669356094) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 8486322024702932336686) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 1026940568519524436) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133264657432618) (lf 6936669403027247153164) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9731956877) (lf 1135002772669693998) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 7896134304032744914996) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400632900) (lf 136354743648356) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566565) (lf 7231844330904412749838) (lf 8389566565) (lf 8389566565))) (node (node (lf 3959644179) (lf 1008923973201428566) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860077) (lf 9298140897932261146678) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321755) (lf 1022401787874983958) (lf 6510321755) (lf 6510321755)) (node (lf 211114689232992) (lf 7969930269934786052116) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 1351717) (lf 8264952087519248678956) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 981896874993287244) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709823778976) (lf 972880880249536572) (lf 123709823778976) (lf 123709823778976)) (node (lf 3391797) (lf 87967238963232) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138699) (lf 3391859) (lf 990906273539784784) (lf 1138699)) (node (lf 103915460059277) (lf 11677630510) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858267791) (lf 1144052852273938516) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693613) (lf 6936714439023520940044) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013707411) (lf 1135006071070359604) (lf 12013707411) (lf 12013707411)) (node (lf 12685058227) (lf 9371909858729212428340) (lf 12685058227) (lf 12685058227)) (node (lf 119311441748119) (lf 1022399588180606988) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 8559964871516177481748) (lf 8121147447) (lf 8121147447))) (node (node (lf 6241394715) (lf 14630469639) (lf 6241394715) (lf 6241394715)) (node (lf 1135011022429913260) (lf 918836584202731578) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8389369933) (lf 124804905025562) (lf 8389369933) (lf 8389369933)) (node (lf 3326217) (lf 7305658333195195957270) (lf 3326217) (lf 3326217))) (node (node (lf 8412490009117514285188) (lf 102266124582956) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047159881) (lf 8412724216084984234060) (lf 7047159881) (lf 7047159881)) (node (lf 134705812644037) (lf 1022435875957178438) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162431) (lf 7969741127546529169444) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 548875) (lf 3195205) (lf 7305757420083579682852) (lf 548875)) (node (lf 56628540153895) (lf 918828887621337132) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 9371972922318135263308) (lf 14027399365) (lf 14027399365)) (node (lf 9003074085041039229092) (lf 1022435876628267088) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10403029131) (lf 3252619) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884133) (lf 8265123225404600696878) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781587041621250719886) (lf 9298140915524447191126) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906676941) (lf 747674508118507532) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 981884783251111990) (lf 12013756563) (lf 12013756563)) (node (lf 12148056213) (lf 9371927873127721943092) (lf 12148056213) (lf 12148056213)) (node (lf 972895731106496662) (lf 1022408384273760268) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798647) (lf 8117261028144852451348) (lf 7986798647) (lf 7986798647))) (node (node (lf 6241345549) (lf 1144034161180262490) (lf 6241345549) (lf 6241345549)) (node (lf 1432213954964701238) (lf 112162668904506) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 123160135155916) (lf 124804905287706) (lf 123160135155916) (lf 123160135155916)) (node (lf 3162383) (lf 6936696432321592819738) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3342673) (lf 891803991993270310) (lf 1597603)) (node (lf 2751782949) (lf 117659287601196) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 8486466157483194499150) (lf 13758980291) (lf 13758980291)) (node (lf 1908841) (lf 5903597691702104670220) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 3383707) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524477583) (lf 9298276001523035996206) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573321) (lf 9372081014206750490710) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718383) (lf 8560136003903971360780) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517546404981246148614) (lf 1116994971095728186) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482921) (lf 8264979114614571089974) (lf 1482921) (lf 1482921)) (node (lf 136903762043033) (lf 1022407284896333838) (lf 136903762043033) (lf 136903762043033)) (node (lf 2089211) (lf 738671709057744916) (lf 2089211) (lf 2089211))) (node (node (lf 10805797015) (lf 15436144742) (lf 10805797015) (lf 10805797015)) (node (lf 55530505150531) (lf 9150548933142830039098) (lf 55530505150531) (lf 55530505150531)) (node (lf 1843297) (lf 1044959918857977888) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 6493992592248802672672) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3473755) (lf 972880879511126076) (lf 1368199)) (node (lf 1400875) (lf 9298276000423524368428) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 136353267253326) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150634525732254580904) (lf 7969660049559096819724) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1187857) (lf 94567060373548) (lf 1187857) (lf 1187857)) (node (lf 797232803100295312) (lf 102266661453876) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698602707) (lf 125359358771296) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 5903624714399380570126) (lf 2056419) (lf 2056419))) (node (node (lf 5972959257) (lf 1117005965339246597) (lf 5972959257) (lf 5972959257)) (node (lf 102816351084699) (lf 963870381587464246) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825607806998102042) (lf 1130506870495608852) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523735103) (lf 846758100114833428) (lf 8523735103) (lf 8523735103))) (node (node (lf 1843361) (lf 1144050653720461432) (lf 1843361) (lf 1843361)) (node (lf 56630687948871) (lf 138550948364346) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510288977) (lf 1022431475763118118) (lf 6510288977) (lf 6510288977)) (node (lf 3457325) (lf 846764695037116448) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187973) (lf 3457383) (lf 990910671452045374) (lf 1187973)) (node (lf 33538393350181) (lf 8412553062806469427246) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 15033172052) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958115) (lf 693631314737446924) (lf 1958115) (lf 1958115))) (node (node (lf 11879456909) (lf 918833285130780677) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 9371873829932193398836) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 136354877866086) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 6936714440123032567822) (lf 7852433461) (lf 7852433461))) (node (node (lf 50031738707979) (lf 14362386518) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107757) (lf 125356540198966) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 1130517865746268182) (lf 6241869901) (lf 6241869901)) (node (lf 3260675) (lf 8560262109091584475156) (lf 3260675) (lf 3260675))) (node (node (lf 55528894341157) (lf 7527091331768779194412) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 1144026463994544204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811075) (lf 124807723647038) (lf 811075) (lf 811075)) (node (lf 3359031) (lf 7969930276531855818784) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 90166262218788) (lf 1204357)) (node (lf 100617059377319) (lf 927836086876094508) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638077641) (lf 139651667968076) (lf 15638077641) (lf 15638077641)) (node (lf 1892455) (lf 124808529166416) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 123156980039726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 9371954913417183887446) (lf 1712209) (lf 1712209)) (node (lf 15906480301) (lf 7674638245168773726220) (lf 15906480301) (lf 15906480301))) (node (node (lf 3556941843) (lf 1116992772072472630) (lf 3556941843) (lf 3556941843)) (node (lf 9002857884217955877012) (lf 125356405981236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 1130506869958737932) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131113) (lf 6493974571253223391252) (lf 8121131113) (lf 8121131113))) (node (node (lf 6241394709) (lf 15033491552) (lf 6241394709) (lf 6241394709)) (node (lf 12617908384) (lf 113262180548666) (lf 12617908384) (lf 12617908384)) (node (lf 53332690034775) (lf 1022413883174158368) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 720660609083113498) (lf 3326223) (lf 3326223)))) (node (node (node (lf 303109) (lf 3473749) (lf 7305757426680649449520) (lf 303109)) (node (lf 7046766629) (lf 9150566939844758159404) (lf 7046766629) (lf 7046766629)) (node (lf 14698537163) (lf 9371909873022863589454) (lf 14698537163) (lf 14698537163)) (node (lf 13282128667113555558440) (lf 6936615359831718608908) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 1071953480082866318) (lf 7527091336166825705524) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1008921229322191048) (lf 9371954915616207143002) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958547) (lf 990868890009976844) (lf 958547) (lf 958547))) (node (node (lf 12282175639) (lf 1026932874152804428) (lf 12282175639) (lf 12282175639)) (node (lf 2039961) (lf 9297996782744185028662) (lf 2039961) (lf 2039961)) (node (lf 1008925627905540248) (lf 1022431474152505358) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 114852565098911132447113276) (lf 6936768486617095995412) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 87971266216078) (lf 16644087928) (lf 87971266216078) (lf 87971266216078)) (node (lf 97926090784102505085681668) (lf 9298140900131284402234) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690051105) (lf 124805576114212) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195173) (lf 6494001599448057430048) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598021) (lf 3244383) (lf 7969930291925018607676) (lf 598021)) (node (lf 90067113590792198824411146) (lf 810743596075876398) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849541) (lf 981902372551442516) (lf 121509793849541) (lf 121509793849541)) (node (lf 893003) (lf 5903633720499123699724) (lf 893003) (lf 893003))) (node (node (lf 5435957263) (lf 1026915281966759980) (lf 5435957263) (lf 5435957263)) (node (lf 3557187619) (lf 918833285667848244) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 136354475212896) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 7969660050658608447502) (lf 1728691) (lf 1728691))) (node (node (lf 10805780629) (lf 123154228576340) (lf 10805780629) (lf 10805780629)) (node (lf 9224218816401005428890) (lf 1135007169977679926) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126020867820241050) (lf 1022431474555158548) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2089210) (lf 972858889278570516) (lf 2089210) (lf 2089210))) (node (node (lf 3422904355) (lf 783720898799976492) (lf 3422904355) (lf 3422904355)) (node (lf 118210990497987) (lf 927853679062138956) (lf 118210990497987) (lf 118210990497987)) (node (lf 123709890961617) (lf 1044959919260631078) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178801) (lf 8117414157129253093408) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1253521) (lf 3359083) (lf 8117504248913009967172) (lf 1253521)) (node (lf 59926403915789) (lf 9298077843139431333934) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523106831) (lf 1144039658134208596) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859787) (lf 720652910354235404) (lf 1859787) (lf 1859787))) (node (node (lf 14027202705) (lf 98965106884660) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 12080283700) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 9372063008604333998182) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 7674638246268285353998) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111115) (lf 1135024762768031830) (lf 14698111115) (lf 14698111115)) (node (lf 103916399665325) (lf 9371981917422762115126) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510321749) (lf 1044959918186889238) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 6051252714582900473878) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414894044227608580) (lf 100067101294636) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973286983) (lf 9150548943038434689100) (lf 5973286983) (lf 5973286983)) (node (lf 1859779) (lf 124809334456382) (lf 1859779) (lf 1859779)) (node (lf 3506487) (lf 8117540257918819696672) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 6936768496512700645414) (lf 1204359)) (node (lf 127005875298467) (lf 9150512896649229615148) (lf 127005875298467) (lf 127005875298467)) (node (lf 5167996995) (lf 981897974504915022) (lf 5167996995) (lf 5167996995)) (node (lf 108203214782563297027211302) (lf 118753900347480) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 8486529190285791756334) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553310987325458780586000) (lf 9371972927815693402198) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449927727) (lf 8560081960708442816524) (lf 7449927727) (lf 7449927727))) (node (node (lf 810731505810817156) (lf 918836587491065914) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544503578646) (lf 138550545711156) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882121) (lf 972854491970469900) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712114393) (lf 7969714097152671875092) (lf 16712114393) (lf 16712114393))) (node (node (lf 4093812749) (lf 1035953267681312868) (lf 4093812749) (lf 4093812749)) (node (lf 13624713411) (lf 1026922976333430842) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701911) (lf 124805307678752) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 7231970438291049119770) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1351813) (lf 3424599) (lf 8560136023695180660784) (lf 1351813)) (node (lf 1384615) (lf 9298167914032467279916) (lf 1384615) (lf 1384615)) (node (lf 1679437) (lf 9150566958536455831630) (lf 1679437) (lf 1679437)) (node (lf 128108608659657) (lf 5682263784414951669772) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9961593105863934074886) (lf 810742494416699397) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11215841098488869093392) (lf 9297978767246163886132) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1008921229187940496) (lf 9298185953719744233562) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974899) (lf 8117450174931155845132) (lf 974899) (lf 974899))) (node (node (lf 118209782145171) (lf 1135019265209892940) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576115755) (lf 7896125297933001785398) (lf 34638576115755) (lf 34638576115755)) (node (lf 1117015867454455960) (lf 1022401787740766228) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1139548161054703804) (lf 8117360107336654782484) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10738647182) (lf 16912523388) (lf 10738647182) (lf 10738647182)) (node (lf 125907840344261) (lf 9298167921729048674362) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338129) (lf 1022438072698765348) (lf 6510338129) (lf 6510338129)) (node (lf 3162407) (lf 8117315077937450762272) (lf 3162407) (lf 3162407)))) (node (node (node (lf 335897) (lf 3375461) (lf 990895278423507004) (lf 335897)) (node (lf 11611234443) (lf 819750795330633774) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 1117010363385823316) (lf 114912724033677) (lf 114912724033677)) (node (lf 811083) (lf 8559964867118130970636) (lf 811083) (lf 811083))) (node (node (lf 3288604689) (lf 1144008872278605868) (lf 3288604689) (lf 3288604689)) (node (lf 3691405331) (lf 112162266251316) (lf 3691405331) (lf 3691405331)) (node (lf 48933972254741) (lf 9372081019704308629600) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131109) (lf 6125039686479826386958) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563942553) (lf 136348368306260) (lf 14563942553) (lf 14563942553)) (node (lf 4094124085) (lf 9150548930943806783542) (lf 4094124085) (lf 4094124085)) (node (lf 1810525) (lf 1022438071625023508) (lf 1810525) (lf 1810525)) (node (lf 8523849825) (lf 8117450179329202356244) (lf 8523849825) (lf 8523849825))) (node (node (lf 11476983971) (lf 7527082324569524437036) (lf 11476983971) (lf 11476983971)) (node (lf 118211393151171) (lf 113263388508236) (lf 118211393151171) (lf 118211393151171)) (node (lf 123709823844560) (lf 1044959919931719728) (lf 123709823844560) (lf 123709823844560)) (node (lf 3309873) (lf 936836688792502304) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646745) (lf 3285391) (lf 990900775981645894) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 113261375242286) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644899552838074382) (lf 17046683732) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 8117288045344570212364) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 1035926879268028468) (lf 1812127763) (lf 1812127763)) (node (lf 11363716796102272647188) (lf 8265105214304626065460) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 103367511405016791359471638) (lf 9372081032898448162936) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523817079) (lf 990869989521604622) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214813717) (lf 1026940570734198874) (lf 2214813717) (lf 2214813717)) (node (lf 16980091061) (lf 9372062982216054931510) (lf 16980091061) (lf 16980091061)) (node (lf 68725718556749) (lf 1022413882771505178) (lf 68725718556749) (lf 68725718556749)) (node (lf 3227913) (lf 8560009908611962896406) (lf 3227913) (lf 3227913))) (node (node (lf 125905692598437) (lf 837764094328520748) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028805) (lf 119860458373196) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076773038304280644) (lf 124807723860036) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473723) (lf 8560280130087163756576) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 7969840207837843128358) (lf 1335435)) (node (lf 8486322021408760414342) (lf 11543412780) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107521091) (lf 1144027563506171982) (lf 6107521091) (lf 6107521091)) (node (lf 1071984270166999238) (lf 120952923603036) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 5167751181) (lf 3473789) (lf 5167751181) (lf 5167751181)) (node (lf 91277957943850287122169894) (lf 9371981913024715604014) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396644407632368042000) (lf 138552827412566) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718439) (lf 7674692288364302270476) (lf 17114718439) (lf 17114718439))) (node (node (lf 98966248267908) (lf 12482723845) (lf 98966248267908) (lf 98966248267908)) (node (lf 1499317) (lf 9372080995515052818484) (lf 1499317) (lf 1499317)) (node (lf 123709622509769) (lf 124803965763596) (lf 123709622509769) (lf 123709622509769)) (node (lf 1040507) (lf 6936714443421567451156) (lf 1040507) (lf 1040507))) (node (node (lf 10478164998020239933460) (lf 1135032459349426276) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 8338874188302428700867) (lf 8043744288718243676218) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451407) (lf 1022431475360464928) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440925) (lf 846761398649716762) (lf 3440925) (lf 3440925)))) (node (node (node (lf 319495) (lf 3277145) (lf 936845485825196080) (lf 319495)) (node (lf 15637749925) (lf 9371981911925203976236) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947140) (lf 125358150811726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899561) (lf 6936642381429482881036) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11745222795) (lf 837764097616855084) (lf 11745222795) (lf 11745222795)) (node (lf 11879702697) (lf 7896044232040197341236) (lf 11879702697) (lf 11879702697)) (node (lf 5704933443) (lf 139652607492186) (lf 5704933443) (lf 5704933443)) (node (lf 111830139851395718072385586) (lf 936825694615896076) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797335) (lf 981897977390645326) (lf 2214797335) (lf 2214797335)) (node (lf 94905178115550791936065562) (lf 7896134305132256542774) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357961290) (lf 747678910258659348) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2089087) (lf 7231970434992514236436) (lf 2089087) (lf 2089087))) (node (node (lf 1319065) (lf 17046741118) (lf 1319065) (lf 1319065)) (node (lf 1026932878448541828) (lf 9298185936127558189114) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510321753) (lf 1022420480646676518) (lf 6510321753) (lf 6510321753)) (node (lf 3309863) (lf 7969786161343779700768) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187975) (lf 3506533) (lf 108857959956542) (lf 1187975)) (node (lf 12550758563) (lf 100067235512366) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629957) (lf 14630469716) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958125) (lf 693631312589963276) (lf 1958125) (lf 1958125))) (node (node (lf 10805715087) (lf 1144009971924451374) (lf 10805715087) (lf 10805715087)) (node (lf 12148170915) (lf 8043708256622689763380) (lf 12148170915) (lf 12148170915)) (node (lf 102762089264516544363790356) (lf 138553766936676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566549) (lf 7674566188674247294990) (lf 8389566549) (lf 8389566549))) (node (node (lf 6107127827) (lf 1008923973335646294) (lf 6107127827) (lf 6107127827)) (node (lf 8389107771) (lf 9371927874227233570870) (lf 8389107771) (lf 8389107771)) (node (lf 51133398294605) (lf 1022407285433204758) (lf 51133398294605) (lf 51133398294605)) (node (lf 211114555015264) (lf 8117504222524730900500) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 29140078338083) (lf 98967589650476) (lf 29140078338083) (lf 29140078338083)) (node (lf 7896134315035445444742) (lf 1008918473160163404) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709555343520) (lf 1022435875286089788) (lf 123709555343520) (lf 123709555343520)) (node (lf 3424565) (lf 1044923081460006944) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1006739467) (lf 3424627) (lf 1044949469739335760) (lf 1006739467)) (node (lf 103915728511141) (lf 8265105211006091182126) (lf 103915728511141) (lf 103915728511141)) (node (lf 113813078204559) (lf 8265123247394833252438) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501005) (lf 7674584201973245181964) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161191059) (lf 1135006071204577332) (lf 14161191059) (lf 14161191059)) (node (lf 103915996995749) (lf 8412697181293080428596) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441649815) (lf 1022401787203895308) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 5903651739295679725588) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111373) (lf 14630838362) (lf 1812111373) (lf 1812111373)) (node (lf 34638576148527) (lf 7896125300132025040954) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890977997) (lf 1022425977399590938) (lf 123709890977997) (lf 123709890977997)) (node (lf 3178765) (lf 6936768487716607623190) (lf 3178765) (lf 3178765))) (node (node (lf 8412526037914533249156) (lf 9150422824656682041388) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 123158993305676) (lf 13490512069) (lf 13490512069)) (node (lf 134705812644005) (lf 1022438074980466758) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244351) (lf 6936768495413189017636) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 286739) (lf 3260741) (lf 7674692301558441803812) (lf 286739)) (node (lf 56628540203047) (lf 8043699245025388494892) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270277) (lf 126457528238156) (lf 14564270277) (lf 14564270277)) (node (lf 8707908163813707907236) (lf 990906273875329104) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 119858445107246) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071971074416656526) (lf 9371927891819419615318) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 15906676909) (lf 8117315066942334484492) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 1026920779524898870) (lf 14161240211) (lf 14161240211)) (node (lf 16443154581) (lf 123157382692916) (lf 16443154581) (lf 16443154581)) (node (lf 118761685827734) (lf 1022413881831981068) (lf 118761685827734) (lf 118761685827734)) (node (lf 7986667575) (lf 693635712783958036) (lf 7986667575) (lf 7986667575))) (node (node (lf 6241624091) (lf 1026943869269082208) (lf 6241624091) (lf 6241624091)) (node (lf 1548465) (lf 9298077849736501100602) (lf 1548465) (lf 1548465)) (node (lf 138553499295962) (lf 1044959918455324698) (lf 138553499295962) (lf 138553499295962)) (node (lf 3211535) (lf 720660606935629850) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 8560262118987189125158) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 9150548925446248644652) (lf 3288670247) (lf 3288670247)) (node (lf 14698520779) (lf 117661569302606) (lf 14698520779) (lf 14698520779)) (node (lf 66527500755045) (lf 6051171644292049518604) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918813498284261508) (lf 3408255) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403519221903) (lf 9372062977818008420398) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085573265) (lf 8412724223781565628506) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040714415) (lf 882782497342472204) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256777044238889312262) (lf 1135009369605242938) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1482905) (lf 8412553067204515938358) (lf 1482905) (lf 1482905)) (node (lf 136904298930377) (lf 1022408384407977998) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056411) (lf 747678906165018644) (lf 2056411) (lf 2056411))) (node (node (lf 10805797007) (lf 1135033558995271782) (lf 10805797007) (lf 10805797007)) (node (lf 46734412161093) (lf 9298122885732774887482) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690051161) (lf 1022408385884373028) (lf 53332690051161) (lf 53332690051161)) (node (lf 3293473) (lf 6936714450018637217824) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1630343) (lf 3490139) (lf 990895278289043516) (lf 1630343)) (node (lf 3154485291) (lf 9372062976718496792620) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082885) (lf 138552290541646) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117020816129196200) (lf 8117234002149041668108) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1140973581) (lf 981879285692973100) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 9297996781644673400884) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 9371972933313251541088) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 6124985643284297842702) (lf 2056403) (lf 2056403))) (node (node (lf 10268893333) (lf 1117005965339246599) (lf 10268893333) (lf 10268893333)) (node (lf 1126003273486450858) (lf 1008906378532257846) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 121510733439131) (lf 81370504740884) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523604031) (lf 8560136008302017871892) (lf 8523604031) (lf 8523604031))) (node (node (lf 15100813457) (lf 6715398563727063498796) (lf 15100813457) (lf 15100813457)) (node (lf 98530627489893313900199942) (lf 139650460008506) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332287299617) (lf 1022435873809694758) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506477) (lf 7231970441589584003104) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1253509) (lf 3178857) (lf 120952588042302) (lf 1253509)) (node (lf 26941055082509) (lf 102266258800686) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 1135030259721961556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056431) (lf 8559982881516640485388) (lf 2056431) (lf 2056431))) (node (node (lf 14026940557) (lf 918833288956182580) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 981883680853753908) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587207) (lf 138553901154406) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980582645) (lf 7969741115451901263886) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627475) (lf 14362402902) (lf 12550627475) (lf 12550627475)) (node (lf 12685107381) (lf 9298185933928534933558) (lf 12685107381) (lf 12685107381)) (node (lf 8389369947) (lf 1022435872735952918) (lf 8389369947) (lf 8389369947)) (node (lf 3293443) (lf 990873288190951444) (lf 3293443) (lf 3293443))) (node (node (lf 88253503491431971867082756) (lf 819749695819005996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 8043744298613848326220) (lf 1646665) (lf 1646665)) (node (lf 811043) (lf 124807857881150) (lf 811043) (lf 811043)) (node (lf 3408183) (lf 8117504229121800667168) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1044925280483262500) (lf 1335429)) (node (lf 127005338443943) (lf 7896134299634698403884) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638143177) (lf 9372062994310682837068) (lf 15638143177) (lf 15638143177)) (node (lf 57731273252903) (lf 1044959922079203408) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476885643) (lf 3506553) (lf 11476885643) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 9150593962542034059310) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523156041) (lf 8486529212276024311894) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 7969786150348663422988) (lf 1957999) (lf 1957999))) (node (node (lf 3556974613) (lf 1135007170581987382) (lf 3556974613) (lf 3556974613)) (node (lf 1499191) (lf 9371972909123995729972) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 124803965501452) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121032793) (lf 6936696429023057936404) (lf 8121032793) (lf 8121032793))) (node (node (lf 4093911053) (lf 1144037459580928096) (lf 4093911053) (lf 4093911053)) (node (lf 1597507) (lf 9298086856935755857978) (lf 1597507) (lf 1597507)) (node (lf 53332690034767) (lf 846764697520144416) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162391) (lf 8560009910810986151962) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3490133) (lf 7674692308155511570480) (lf 565253)) (node (lf 7046832169) (lf 9298140892434703007788) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 8265123242996786741326) (lf 13893197963) (lf 13893197963)) (node (lf 13282196222757367775272) (lf 639588117061419020) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9961448974183116652550) (lf 3539327) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1071953480082833550) (lf 819754093865517108) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 941365585509941392) (lf 8486529214475047567450) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958515) (lf 76972122685452) (lf 958515) (lf 958515))) (node (node (lf 14429659287) (lf 1035940073407561804) (lf 14429659287) (lf 14429659287)) (node (lf 1116992775226982552) (lf 9371783759039157452854) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 1117015867454570648) (lf 1022435872199081998) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 139104664395965) (lf 792714902438805524) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 87971266216078) (lf 16643981319) (lf 87971266216078) (lf 87971266216078)) (node (lf 97926681079912863791333380) (lf 9371927876426256826426) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018385) (lf 1022424878559035428) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227941) (lf 747685503234785312) (lf 3227941) (lf 3227941)))) (node (node (node (lf 204817) (lf 3277151) (lf 936852082894962748) (lf 204817)) (node (lf 11745468587) (lf 98967723868206) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849485) (lf 1026938369496236116) (lf 121509793849485) (lf 121509793849485)) (node (lf 892971) (lf 6493929530858903093260) (lf 892971) (lf 892971))) (node (node (lf 2214731789) (lf 11543814188) (lf 2214731789) (lf 2214731789)) (node (lf 3557187603) (lf 7896125296833490157620) (lf 3557187603) (lf 3557187603)) (node (lf 981902380672499858) (lf 138553498501216) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1126034062429536434) (lf 8117234003248553295886) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1253525) (lf 123154362794068) (lf 1253525) (lf 1253525)) (node (lf 1126002723126591642) (lf 1144014369366638646) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1126020867820175514) (lf 972858890016981012) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17114808558) (lf 990873288056487956) (lf 17114808558) (lf 17114808558))) (node (node (lf 11208532131) (lf 95669054717996) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 7896134317226884448332) (lf 127007083520195) (lf 127007083520195)) (node (lf 123709890961569) (lf 1022431476434206768) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211569) (lf 846764697184600096) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384593) (lf 3457387) (lf 990899676470018116) (lf 1384593)) (node (lf 90671650296583557193433100) (lf 9371864819434403758126) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232238784527) (lf 15435874388) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859755) (lf 7231844329804901122060) (lf 1859755) (lf 1859755))) (node (node (lf 7674638256168252850316) (lf 1008905279020367877) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538661720085) (lf 1116991671688134708) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641372183) (lf 138555109113976) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549813) (lf 7969786151448175050766) (lf 16980549813) (lf 16980549813))) (node (node (lf 14698373275) (lf 1135024762902249558) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021045) (lf 136351656640566) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725987057741) (lf 1022405086678351898) (lf 68725987057741) (lf 68725987057741)) (node (lf 3383707) (lf 6493974572352735019030) (lf 3383707) (lf 3383707))) (node (node (lf 125905424130211) (lf 9371765739143089799212) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047028807) (lf 9298122895628379537484) (lf 7047028807) (lf 7047028807)) (node (lf 1859747) (lf 6644547646) (lf 1859747) (lf 1859747)) (node (lf 3359035) (lf 972865486751203360) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3440973) (lf 7969786164642314584102) (lf 1335431)) (node (lf 127005875364007) (lf 9371873825534146887724) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107537483) (lf 1026933971449708622) (lf 6107537483) (lf 6107537483)) (node (lf 131407277777095) (lf 124809066037336) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3020005387) (lf 3391869) (lf 3020005387) (lf 3020005387)) (node (lf 26941189316623) (lf 9371972905825460846638) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396576851988690042896) (lf 126458199326806) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523735119) (lf 846753699920838668) (lf 8523735119) (lf 8523735119))) (node (node (lf 83572884127876) (lf 102263507550266) (lf 83572884127876) (lf 83572884127876)) (node (lf 93696104730988573316399126) (lf 139650057355316) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769429) (lf 1022435872064864268) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712016089) (lf 8117288049742616723476) (lf 16712016089) (lf 16712016089))) (node (node (lf 6241296397) (lf 15301910628) (lf 6241296397) (lf 6241296397)) (node (lf 14161584323) (lf 12482936890) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701903) (lf 137999447212064) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293463) (lf 7674692296060883664922) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1613957) (lf 3490135) (lf 990888681219276848) (lf 1613957)) (node (lf 15637749927) (lf 9371954890327439704108) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 9298140911126400680014) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915977) (lf 5903624713299868942348) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11745239183) (lf 810742499852582956) (lf 11745239183) (lf 11745239183)) (node (lf 1369121227842846736) (lf 9371765743541136310324) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1728595) (lf 126458467762266) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 882782499087351820) (lf 811091) (lf 811091))) (node (node (lf 14429905047) (lf 113258623828046) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665770) (lf 8412634131997808754742) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 1022405086275698708) (lf 1794139) (lf 1794139)) (node (lf 1139548161054572732) (lf 792714904586289172) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10335993998) (lf 16912449543) (lf 10335993998) (lf 10335993998)) (node (lf 918844288368394372) (lf 9371954898024021098554) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332689952801) (lf 124805576376356) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 8560036935707285307424) (lf 3211559) (lf 3211559)))) (node (node (node (lf 598041) (lf 3391845) (lf 990899676335603774) (lf 598041)) (node (lf 11745452195) (lf 8264961095818015064110) (lf 11745452195) (lf 11745452195)) (node (lf 130306960662733) (lf 1144031961552699476) (lf 130306960662733) (lf 130306960662733)) (node (lf 811051) (lf 5903651734897633214476) (lf 811051) (lf 811051))) (node (node (lf 5436088337) (lf 1008901983103090734) (lf 5436088337) (lf 5436088337)) (node (lf 3959840803) (lf 9371864822732938641460) (lf 3959840803) (lf 3959840803)) (node (lf 51132995510293) (lf 126459138850916) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131093) (lf 6493974567954688507918) (lf 8121131093) (lf 8121131093))) (node (node (lf 1777817) (lf 139646903238740) (lf 1777817) (lf 1777817)) (node (lf 68723570860085) (lf 9298122883533751631926) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555817045) (lf 124804502634516) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523817057) (lf 882786897133862932) (lf 8523817057) (lf 8523817057))) (node (node (lf 12013854883) (lf 7600869300864496861228) (lf 12013854883) (lf 12013854883)) (node (lf 127007486173379) (lf 9150512914241415659596) (lf 127007486173379) (lf 127007486173379)) (node (lf 1013430876934635680) (lf 1022425979681292348) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326257) (lf 972865486348337184) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1646761) (lf 3482023) (lf 8117540284307098763344) (lf 1646761)) (node (lf 90673421238059478307602444) (lf 9298086850338686091310) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858300615) (lf 1135043453861691476) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501029) (lf 720652912501719052) (lf 8389501029) (lf 8389501029))) (node (node (lf 10134659219) (lf 12080685108) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 117659824472116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038389123694614) (lf 1022395190134030348) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147495) (lf 78071634313230) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214813709) (lf 14630469637) (lf 2214813709) (lf 2214813709)) (node (lf 16980091053) (lf 9372080996614564446262) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 846761398985261082) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 6936714444521079078934) (lf 3260681) (lf 3260681))) (node (node (lf 125906229502117) (lf 7896044227642150830124) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973352521) (lf 9298140910026889052236) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076773038304280612) (lf 1044959921273897028) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506491) (lf 1044923081460269088) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597579) (lf 3178833) (lf 990883183661137958) (lf 1597579)) (node (lf 8486322024707362447494) (lf 1116987273641623596) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6107521035) (lf 8043744299713359953998) (lf 6107521035) (lf 6107521035)) (node (lf 1071984270166999206) (lf 124809334472796) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943849737030778894) (lf 136351119769646) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858317001) (lf 139652339056726) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040911055) (lf 7969840193544191967244) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 12483338298) (lf 1237015) (lf 1237015)) (node (lf 1499305) (lf 7527109351664846848054) (lf 1499305) (lf 1499305)) (node (lf 136904298930391) (lf 1044959917515800588) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007707) (lf 738671706910261268) (lf 1007707) (lf 1007707))) (node (node (lf 10478164998020239933452) (lf 1144039658604183652) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 1613893) (lf 8265105217603160948794) (lf 1613893) (lf 1613893)) (node (lf 69825364418639) (lf 1022435873407041568) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490077) (lf 990876586591371290) (lf 3490077) (lf 3490077)))) (node (node (node (lf 581639) (lf 3359067) (lf 8117540266714912718896) (lf 581639)) (node (lf 1450153) (lf 136350985551916) (lf 1450153) (lf 1450153)) (node (lf 100344237589254090412032012) (lf 9150611994532729618510) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020816129425608) (lf 666609714825691148) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13892706443) (lf 918828887084204037) (lf 13892706443) (lf 13892706443)) (node (lf 11879702673) (lf 8043618184630142189620) (lf 11879702673) (lf 11879702673)) (node (lf 5704933395) (lf 9298276025712291807322) (lf 5704933395) (lf 5704933395)) (node (lf 2007267) (lf 8117540246923703418892) (lf 2007267) (lf 2007267))) (node (node (lf 5972893719) (lf 1008919575154917454) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 8265069186607118663734) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961242) (lf 1022413882368851988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523800687) (lf 7674692292762348781588) (lf 8523800687) (lf 8523800687))) (node (node (lf 15100813465) (lf 17046683655) (lf 15100813465) (lf 15100813465)) (node (lf 1026932878649892996) (lf 9371972912422530613306) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332555800609) (lf 124805710331942) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309867) (lf 8117360113933724549152) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1253511) (lf 3359079) (lf 1044943972181000254) (lf 1253511)) (node (lf 12550758539) (lf 9150404811357684154414) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 1135026961187029076) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941731) (lf 7674539165976971395084) (lf 1941731) (lf 1941731))) (node (node (lf 11879456911) (lf 819754097153851444) (lf 11879456911) (lf 11879456911)) (node (lf 12148170899) (lf 8412643138097551884340) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 139653278580836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566517) (lf 7969714093854136991758) (lf 8389566517) (lf 8389566517))) (node (node (lf 3959644171) (lf 1026938371710943318) (lf 3959644171) (lf 3959644171)) (node (lf 4094074925) (lf 8486511180285328752694) (lf 4094074925) (lf 4094074925)) (node (lf 68725718605909) (lf 1022408384944848918) (lf 68725718605909) (lf 68725718605909)) (node (lf 3162371) (lf 936830092662407188) (lf 3162371) (lf 3162371))) (node (node (lf 55528357404707) (lf 9297969755648862617644) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486430125394151096454) (lf 1026932871938080844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1013430876934635680) (lf 1022438074309378108) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3473717) (lf 7674728328156437577760) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1812045835) (lf 3473779) (lf 990910671586295896) (lf 1812045835)) (node (lf 97318390243469) (lf 117659421818926) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532684431) (lf 8412697199984778100822) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389500973) (lf 8117306059743079727116) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403111059) (lf 1144013270325116980) (lf 10403111059) (lf 10403111059)) (node (lf 12685058213) (lf 119858847760436) (lf 12685058213) (lf 12685058213)) (node (lf 118211661586583) (lf 720652912837263372) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800663) (lf 6936669407425293664276) (lf 8523800663) (lf 8523800663))) (node (node (lf 4093861909) (lf 1117012563281772634) (lf 4093861909) (lf 4093861909)) (node (lf 69823216705591) (lf 8043699252721969889338) (lf 69823216705591) (lf 69823216705591)) (node (lf 139103322218715) (lf 1022431474957811738) (lf 139103322218715) (lf 139103322218715)) (node (lf 3195149) (lf 891795195900248086) (lf 3195149) (lf 3195149))) (node (node (lf 8412526040113556504708) (lf 9297996777246626889772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 9298167931624653324364) (lf 14027399367) (lf 14027399367)) (node (lf 128108474179749) (lf 124807858077766) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309887) (lf 792723700679311396) (lf 3309887) (lf 3309887)))))))
set_option maxRecDepth 524288 in
private def p31357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x451e217842b004d18562f18614a28b108c87f50499d5e06548245143846e08c430251418bd617bc10d486d8ede21b432d513f8e5a196c44a88a510d944f636183468edb1db442348419132210289dc433227310c401351378852109401350dda1ba2102431c863115144d62f685ef004d206643b8818a17b160c85e50ff8d1a43fa899c4bb0aba14f2898c5e90dda1a0c302512f83ae0b84110512d81820964156512b8bd21a1c87f51298d9a1422893c2e106d6199a431c88b10c544961e28614a247196c422887710dd199e3358667068d42de85b8748a2430b4419b511f84960b4419f511d898a04dc284511b8a7a110441f88a5102944662e781b4a22f20fc88ac8a511291f2e43b87caa2270864350821ca1c7011410c86a121c51dde43a8776a2230e4c1ef510f806a08c40e781fc814b00c414080a4a21b13142a640fb81fa03ec367510b85b60d1a884c6cd0a01186e2f5861b0ce5441e023839908460f72882cfd307de3f727efcfdf1fc20fc47f551038d0a190a7efc3f907ea3f7a880c3fd07fe118287fc72904a619ca87ec69f084619ca7d1c22704563e8a87dc227045e3eda87cc22f045a3e9287bc045046a01e208ac0f9022943d607c814f022943ce127868d084e19ca878c047080601e2877c0f9060a0452876d0eb014e1a3414450eb806202923d6c8930f59438602290e0a1c708c402281cf0439438610e800f00f11a9639286a4a1ab12a403c50d38e36433c2a08339107e1abc3b788950e59433e38d87ef0fee1dbc3b68895108e14fc2a086ad0c9a1cb2352c6a50e95432e390841702c6432c3b787ef107e433619e86bb0a85432e3cd881521a6067a862c253051e0a241a6808501ca029a859c1e506be1daa858c7230d061bb439a50ad86560cb403c5095881a01e2849c6dd0e3a1bfc25c9087a10e1cb444a876f0fde21e419b86570d79421e325864f0d7a0cdc833c87d11161fca66bc16f2191301e07b811a8fe31c9c856476b8aee0eac370809d0bc217e442c876b0f871f0c40b90a30cb2110a258cce90b4a425465b87550eae339c67286e709621fc42c08c0719ae419c62184ad0b2e124483050678dce31bc39389a3085a424c2a986cd099a42a45e090b320920dd4588811b02263d4266bc4b10eae33943aa8ce719ae10b439386e70aa61b34854906699af1d143aa8ce70eae339437384b10fe2160460390d50e4e1c746218cd7218a419e8668bc09d7701b42964cd78826198c33a868b0d061cc451d8cd7069602742f08bc121b2092454cc81b0cb61db443847f18e4e1ccc330854e89631d54673875719ca1b9c39385a5134605a40b6816f09622f0485987f10e8e0e041bf8a9916d6421c833873318861a2c3448a3b0152301c256809d0ae2124475d508782da16944d289a30b02438460384ad188612448278377147602a404e8ebc8fe31d5c67290cb0eaa339c3ab8ce502de2f0485984b102da05a40ac87270b4a1c744d289a30e020b4486787ef0fe21dbc3b4879b1066229c84387490d1e1a5c34c8c431532419c06090e3091631bc64b83c1213712e428684f0a10f1d54673875719ca42cc37387270e3a16e42d59087033e16046378c07013a426c85850e98d4e122a873c16902da009a872c8a50fdd438e06086a7090e122c1ff83d5004e17bc12b8673055a115c15f84b4a1c30304353848709160ffc86f90e100f2070415f81b506320aba870c20d057a0aba86fc1bd025a06d2833c727134a268c843854b099631bc013856d20ce0e041bf8a9916d60304353825704220ac286ec769114d12c62d28427085a15246038c430ae2165c248907b095b12b403884b0a1b704dc0db50d98922104c22050d78d9a154a842d0850aa542761ea8026a13742743f7876f0f3606740cf8113013a426a849c727212543562b68c6ea127165c2ca8c432126325a84ad09519d14326394825306d20d2a851c681214542de853833aa13f1784371867b213d42a6394836b0e6a198c1a35095a12a1dbc40a879b0ab616442d287550eae339c672872321922f0485490c50cc619d4344868b0696301c51d8159082e027485b90d38b961102864c6e70e4614dc38e81632192211c3b687f72166433c1658b1106ea1cd439b90d18d121612859c3512165433e38e8339219b0dfc865c32316d5432629f84bb18dd42562ad85910e3a1fbc41f90c9147642545e0835902c6092419e86bb0a7d42563aa8ce70e46164438e90a9218a198c344834b180e056484a50c9907e156c2c8871d18de12ec29e853f082e058c6038bc10d1a431639487550eae42a467390c519c9431e16d830ca18b1b9c39a50c38bd2180a860c34906961b0c331873aa17f1c9c2138550a17b1a2439c50bb86be079485cc1131e3942de0cf835f06522c4285ac4070e3142ce373872306b242c651d868b0e6942be39384c5215b10b42a550ab8e4e424a854c75506d6339a853c8a7214b22643f850a3813a09d2850c2cb066d427e0f285f8a13b0d4419d833904920b2c84dca3b06f22c4284cc4090c8d425e3c28891103d425620b8540a12710b4848c4c50aa51d3e392874ea11f0b4419e508d85c20b9c10e508b8e3e12ec2af853ca1130e4c1fe86e90775228e45288a2a10f16542a584c5192d421626584cd004d420e2f586a1042e188a320c39907c918fe31f80770c81) (ReplayFast.packedGroup 6 0x1f92004c8750011201e43a88068f7721d43dd47d390ea1f4a3c5c8750f15208e43a8822901b21d44064763910a1d8a401c88510d11ee644287b88f2722143c947e390061f8a41bc853106d20be429882e9037214c40d479f90a61e7a428c87710dd20ae44588888fbb222c3ee4809911620aa400c80110112096400882490232004408424d90a20932435c85110d51ffe42887fe8fab21443ea47bd90a21ef23d8c8510f611d864498760900b224c402475f91221d7a425c89110951fee44887fa8f6b22443da46bd91061af2409c8810d791efe43f86bc8ef721e435e465b90e6196a3bcc8710cb510864098420849b1efc126405b8ef6016a3b9c77900b51dc63b9805a8ecb1dc402d40098eca00223b3c76700111d8e3b180088ec31d8400451df875619e43708443012a0a3c0ed85f8a16f0e0434c871d02c6092c85b47f98ff2200c4578748866f1c8419b433f8e420cfa19cc72106710cf6390833c8e5b1c6c39647498e3a1d222a0c71f0a81151638f85448a7b1c7c29e453f8e3e14fa2a1c71f0a8517de2f085f68bf317842fc50b38d0242ca8eac04723a92fde2f68bf6a25f011489750e38462438a889c0452225029607280a4a28717a48a15111808e4442896c6a7225942f639190bca1231c9c848510d8e4e4432885c729221543d601990f4822b00cc08a4219808a086210dc04504350876022821c8443011411043e1808e0f821f2c04707c90f7e02383de87bb011c1ee43e3808e0f8a320c0470c811d36392874c843f011410f41fb806a07ea846c0452119153e393854e8a9b1c9c2a645538e4e154a2a5c7270a95154639385508e6f1c8c39b40a9806202a2053c031014d07662f781d8873b17b41ce411b8066046a08bc033022d030e02080c28c4717ac3114c078066301a09cc043027102ae01880aa823300cc08c411d80660472302c5e90c0918262f486088c4317ac310461f8bd6187a30ec5eb0c3907e601a81f8840300d410041fd806a07f20ffc03503fd0ee601b83b8876f00dc1db43bd806e0ef21ddc03707750efe01b83be868f1ca41a343498e520d221a5c72906950d36394834c8c0f17a4303460b8bd2182a39dc7230e751ce639187388e6b1c8c39a47338e461cca8e7c71b239d45060229140a11300dc84451dd8a6217723afc75f001145ee06c83eb22f5476e337825f04ba1b3c8ecc4c70992009a8ebd1d71f9217147e551d78b96172482651d587320f7a8e9c6bf0e3109c633d81e504e147461709148a39f1c7c38e8cc2a39b011c28351cb8d2a1bf43a4519b8bde19bc0fe828a8c071ba485a86029d5b3ab47a781891fb12fde200840707392f8e293919a8fdf1fbc5f1856117ed398e0ba81891cc5472629485dca38f471401080ff04360c6a760cec1031a06447244ec19ece062476050619cda3c440cb8fd89def3bdc830846d20b94716021804506351fbe2bb856518bd184e2f186950e0a081c309443b887624a23b7c76f0fdd470e3ec82f08fd31fcc44587e9062947063ef87c590ee1f128dfc41b211546f60be8d6ea143092c85051bb8982166c29f51b9a372412a40ec877103946e62f99042a36f3d4c758ceb103123f728dac033006200dc753cf491fa2062475351b39cb639ac0be8f849cb705d40c48e5a9a93352468781891b2946c617586cea35f1c84125837d066d46b6178885b90b621dc3ef5067a0ce1af28d5c2251b990d3e151834ea353147c38c51a790ee216a308c6910c211dd6442877500b545ee24d917b00b54696411887523471e940dd485990b2222c44d51a1829201e28cfc4fd036946760a285c907e6462e0dd918b0a351e3e448878ea33714a403c518782a6461a43dc89910f61af28bad1750f2546663d181ba91bb27841ab8a0091af23743aa88d6a32f03cc0915195a32a16342c78591185946568ca8c3b0b3232328cac59b0b3a308263ecc2f0b3e31f28c9c5950b2e307a8c8c2cb05a22ad28c7c88b0fd14636371887d911621f435e47db91321f6a41dc88510751e164488784a31720ec8bac8850f4532168c591751909462e2cd859f186d46261be8b768eff224c3bf518781d201e28c2c37f070229828c1c40b0e3131fe2c88c7ea303166c2ce8c22a2ff209c26f517d86fe2d228bdc775110a20824d0c04105611ebe44287ae933f267c4d08078a2f3038403c517782ae01e2423c6ff0b36130429f884710a61fdc456833b0ca61d228bac59d185545ce124835b067545c611581e6a2df1fe440188488e971c9434e874a906b222c41a516d81da01e2866c72102c61594866516b90061fe2432c87710c945a61bd838ca2431c841bf9120a2cf439444a51658982163429e51618e524582892c5e32249458e1e28610a2c30d1c3618734a1b315c4340809d21b1457e39482e1069d45762118460a2b7102403c47778eee016a3e0c4c109e51dbe3b787c0a2b30dac89e486f90de196a89ec7290e721cdc331913ca2af15fc39b86c10a9544e639486cd05ce0ba489c8552912f1b7457747698ed2225a8aac72904b20d2a86bc0c1090d20fe452883e82e31ca40b8843321ae1ca412f81710699454e1ed9082a1831ca48605151840e40828a7c72905c20d1a297c72905c20d22295c52b00ea14ba3a8c7290ea145361b58586a22b1ca41a747c9a22a1f228a5c72902de42428a4c1370635)) (q (ReplayFast.packedGroup 6 0x21c07380a6a66f10b42a9509da3b24c84280813321394cd611c81fca66708ec0fd515b806e456a998c5ff077d4cbe2628502a65b130425c8c5ea657032c0648fbaa6530204058449981ae033476b44938926014c24c532787ee383a992c4c109723182991d32316361b9463c53238dae1b645795321a3b2140a91bc6df246d43be1fe90eea63f072c0f3531d84fe07ea98dcd5905de36e263fcc9518fe322298cc3c109ed4b9e39492e6a62f054408e5315992242cc512531398ea303458b8cdf2166290a166c09d0345077616681dd05ed4c46174834ca61f09648af530d8a1a044c25c84dea617038c0555309873e142c271530781b602aa126c24d0ecd4c1634c8748a6071f74179530182260bca97fc22d0eed4bf61b5852ea5f70d948fdc6dd23f54ade33c92b6a5f3105c22152f78226138297ac83f0f354bce5838cc503ca28ca978c5130a1a31c2977c6e70e314bb634583710e694bae10b831aa5d32e342488b84a5cf0b8436752e58b8a10f291ec50b24794b8e1aa8aeca5c301b408b52df8d164b761bb8734a5ab1b9496a52db813a110a96ad2d515d94b6634f83db0c394b5e0f286e30bed4b563708b0ca5a7196419f52d18eaa3192949d28519e64a4c66752cf8d6a1d22966c75517654b2e1ab8882a4af0da492b52c98dd2182a963c6ef0e69199e1b58667258b49ac39a52c38dde0dd439a52c18c9e0cf295fc64f0e594af612782aca5770794178528f8cfa4a3a95cc4bb0a7d4ade1d585f8a56b0b6c8ed910aa5670a3c22f860aa4e70d740b19272a563476c1a652af8eaa2c1a956c75325054aae2508423248f1a7c92352a98de2430a919c6e924654a9e32a853ca51b1b7c33f928c905320a441952a58e0a1bec67252a386ce1d3c335910aa46b1ba491a52a182c6211a94fc2bb0719488e36f9222a53b094c1c68347065a465c3619228a5371c0437d8cf089e71444279527985a249e294cc67d222d4a5e325872ca52b1c143838c96a5271d5c677529183ee1812947c67f14114a361b0872ca517178c382887ca5131d543ac8cf0a50b4a14943c7590ea63342942ccf125071d54666511b8d36446a940c259248949fe36986dd18e149f63bd8894a4f701dc0398534a4f30b2456252158cae485293bc4c10976314a93ac2d1067149ce8678338a4e349c458a8355178949c61b1835d158949be3f186bca4db08d410f526b8cba1d3a333c6c30cce1d3a934d26906c60d7c5205269962a0d944ee526780e20ee2932c06d0969498e1428672a44312e4910526183ee497e343860aa4bb0924165833ca4b7092419d52598d4e19ca92bc253068d495616d86cea4a7092419e525184a64912927c08721d549360a98078a38f109c8e3524b894249262be85da833f1e7c0cf524787b61202922c3672215490e1cb83b6a4831b9443e523fa34e17d291ec6250e3148ee00e82eaa46718cc8a1c61d0c42197435091432466086291cc6a10c3948de089836309c21cb4417889ea46b18cc38c850b065613c41e0861d0c4219748899233839e1812918c39307b948be33c850d0dc212e42b483ab09b610f440c882ca45b1b542608511230d47e62c191f8a457103c30e52298a4e18dc38c5227846e0862912c1d70431488e1b1872ca4431444278521f8d061bb4399521d8802100c38c46038c76180a90dc685076a430a90cc87b114d485e12c82b0a42b1db440951878756461a89fc413227d484e25385dca4232ce45b289ed21662d2a0e3c1c72159483e1218642a41b090c323520b89e2482641a8842a40f09641a35205a22e1502866c1e52199480e3b987d5056d480631391638cf2458a8c3c55d230e21ba8ffc4a10b06176a8fec8a7108221ba88bd1170e5947ee33f872c8ecb04943c78764a3f31a2439951f78cc21cca8fac4a1084612028f9c2bf057a01e22acc559082e21d28f8c5f523df136c417885ca3db1a242c08732a3cf092c8f351eb86d642c28f4c42d0afe152a8f3c35d0e5a459c19d51e5903a21128f1c6890e6947863448738a39713042b184170a79471e2be854aa27f1c6c125835d227d470e1208642a37712ec8cdc41b0a79465e16182c100f1461e26d917b9012210a8b9c4170a8145c63b987d505714596262854aa2c70eac2fa51578cee1cb2899c24b067d447e351874ea237091c42844838cd2120a877c39307c143b63af876490df105c43750cd8dc6470a865c5652195431601f917aa1431c7c88d508f8e524312843c71b210d42162f4919a9cc70b948e34e5b882e4332423c721108d22963939084913300c487646038bd2180a449c70322c5224639391568ed71a043b5488b8e3a472a444c18d1cc50d3e394834e910b062c72d48838e424282440c03b232d18462f1861090ff08fc8c348798e3a46ea43bc72122e521d638f916490e700b48b8487186fa447a437c71f226521a60a790ee86771c8419d45f58bc217d20f4c02d03d107ae01681ea83cf00b40f343af805e0eba1d6c02f07590ec601783b0813f00a404f412580760492091c03b024504a601d8128824f00ec093412180760482057c039015d02ce01c80b2816300e405840b5807202d2105c03d0415082601e820883db00b40f6485f8e42423a1e4c03f07910f2e01f83ca878f00fc1e34829913220a242bc89910ad1dee452877a90a7229442f47e5914a) (ReplayFast.packedGroup 6 0xe0008fa9269636546cb80031fa20fd47ee8117047a008407d830b0bfa07f2001c0011f524d2c1f38d951b2e000c7e283090232008c1dd860101f5000e00181831f0d000e0008fa9006a21a2000d34b00f63c440f6826700b2000c000807b1e2202cc11b8faf03960e8c17681e70f6204340858fd107e23f54029804d009601fc04f83a1088e1d9a1d1d34b023907b608b80f91f0d04360858fd10006099c000807b1e2202cc11b8faf03964d2c026804b00b21e043be87af10e607a417683a3023203c407c875f00fe3e1a085c00304ce000403d8f11016608dc7d781cb2696014c02c83e7022e047401180f905da0edc7c381e7086a01fc3d781ec816700cc9a583e700f2005408b407b8006000404a934b07ce042c830807b1fa246d412190f100f23f4c00c83eb0f0d01ee04a810b20c2000c0038fd707ce0fa41f88fd31faa01ec76c847b0bf501ee0008003012a042c830807b1f5e072c1338053009a012c02c807d052e02cc43981e9021a0e8c1d4876303db1e0404f407b800e3f5c9a583e7008a08dc03c8011236a0fa41f88fd31faa18641f083df09ca13f4234847b1ee201ec76c41d1800e3f5c1f884d71faa17347ec4003a20a3f741fa8fd107260fe47ea81db26960f9c1dd83b70d0a11443028fd90de2065c08e8f108003076c0038fd726960f9c0008fdd220a0fe41fa8fd51fa20e4c1dd83b70d0a12ac30286e90a6900060018f1100023f441f88fd501c23b6403e83e91fa601bc13380071fae4d2c02983e703a20ea404f877d03da03cc7b884fd0bff1c5c29841d180023f441f88fd501c23b6403e826700a6013402580590bfe07a40e887ab0f5e03c43af87810742027a2ffc0011fa20fa47e9806f000e3f5c1f381cb1f5e1864229c7170c8d02ce1f88fd507d23f4c04a80071fae014c1f387ab0f0a02cc23485fb20c107461f881d11fa9000e0008fd107e23f540708ed90006111e07881d08007099c00141ed87d23f4c026804b07ce17c41d1875f03963ebc30c8642800701f41f88fd52696014c02c811d00060bb43cb87910f621dfc0f683a9013d000e0038fd72696015c1f3811701ee03e47b88f87030a3f6409185cd09ca14b2000c26700b20f9c2238001000601f476c80e11faa0fac7e98393077617c40f487ab0f1e114a28ac0f9022d114e0038fd70e2e0f9c0038fd72696015c29884e509fa048c7b8444784ce014c2298435013e1e0c41284470b4a12ac7ea848f0925114e1f383b707263f4c22983eb1db203847ea445387ce0edc0118095056602b407781d1812a001c7eb934b07ce045c83085cd03a1111e0038fd726960f9c0e8c7170a69001e02b805300b20f9c1fd83f707da0fcc7ee8fd51fa63f441c985151ee24d3c07080e701da3b647368fb900fa07441dc93490be217fc2348fa91fb6099c27580b10f121e4c3d78123000e07a20e8c3f71faa4d3c0738e6d01c23b640768fb900de0fcc7e883ed1fa60e4c1fd8fdd07ce36546cb8435088e114c25183df0c1a185c30c86731f5e074454781cb1f524d462ff83ba83a309841338fa90bfe07440fd534f87e63f441f68fd3008e0fec7ee934b14f94d261fd8fdd07e63f441f68fd307260f9c1dc85ff1f5217c41fb8fd500b20f7c257860d0c32039c0768faf1cda3ee40e582972691145628a8fd907e63f441f383ed1fa60e4c1fb87879faa11441db451587da3f4c02383f31fa20fdc7ea83fb1fba4d2c02983e70a2a4444234847b1db24d3c21a8455094639b48ad807d046e08f41208faf1f523ee414b826701661e1c04f534f87da3f4c1f98fd107ce4d0228ac5550a16176428a534984ce082c9a481e8951f014c02c829700fa082c04f877f0f6d14561f68fd307f63f741f98fd11fb6169c023934b269e145453ec24322b514561fb8fd507da3f4c23d8ed907b60fec7ee86191f5e185c1f98fd107260f9c07684a31f720abc1dc82970c6629f428a8a8ea69f0fb47e983fb1fba185c1f383f71faa0fcc7e883930e9e18647d7860d1fb600dc023805300b20f7425980e101ce03b476c82af1cda3ee403e829714e62a4c2ce80af150a06cc099878902da009c3dc81c904154d3604280a6a697055c7eb83f31fa20fb47e9839307ce0edc9a5814f1e214d2e0ab8fd707e63f441fb8fd508a23f6422a81971cd94d263da87aaa68f114483047878efe1e1a9a2c06d095d4d0e1f383eb07e23f4c9188fd0a6830e4c1db40b380fa02ca03dc05700a622043ca878b016201ec03e8e6d014e116422f8fd507e23f4299fc4690b9a11642288e6d1fa20fa47e9847b02ae3b641f3852d267701f402b805309ca13f47b880b10f121e4c091888101e2045c78845fb8b9a12cc03680e1233e1c5c299448f87ce11a46ca8d9707d6123c1fb83f91fa63f5c7ee804707260f7427284f909fa3dc47ed846f1db217ec367933b036200dc02b805301160414061802700da037c06d82dd03a63ee47368fa904ce027c3c0879311020464788533b9b2e36541f58fd307ee3f5c1f3839307ba13e41fc8fdd222217ec36784fd1ee2139430b8619008e00dc02b805905264cfc7c3808b020a009c0e4825726760aac3de80df04821e5c03c888102a23c422fdc5fb07754cfe1f58fd307ee3f5c1f3839307ba13f499ec15903614cee1f383eb07f23f4c7ee91110c1a18641058faea673))) (q (q (ReplayFast.packedGroup 6 0xa9c33953b989da048a9dbc267013d09de03980750c32191a137c26f0c9e09da9dac02d027e00ec1fd92fea767054408b4ebb80e23aea8ccc0d52331023604682a3018542560769094860f0c1c9ba4885910a38d40bc8e3ca5bb1a2c35f92dc851f0a2414780e5014d4ec62768d6c8b67386c2d98e22a75f022c89a53a39bc605e46c34d2d819234b298fc13b01e604826f9cdf31bee0fc470751aba74646ac6dc42ef85de4c7a9d6c145028235429d5c03500620a3a99ac5e90bde4cd29d4c4070775051e0a380f7022d4e9e1038d3aa74b116405353a3845a08a46d34daf805e00b46d74df387f20fd46f94d439a86062c0bc8d349a87350c0ba8d78a743033c06b8d12a73f117c1de539da73a342c0c48d42a73b062c9ce4c438cca19b42408c431aad0c161828d6aa73b063c67c4dbb9b7637541138dcc9b7708bc1148dbaa737055c2008534988717ac6ac8d4d1a76352c235860f18854e666ce81751afd4e5e6a584ed1a654e560a6811c8f0b1e140574d6b8bd217bc6b553939992189c6625391a1ca1f626ccc5f31b314e3e09e8122900f201c3ca538d81aa45c29c5c03f007635829c4c5c91b4931462f485eb18a2189c62753878d92140a9c2c0b9090d4de69bc85c70b82384a9bcce090b7e3812435d37910d54e0e19e93818cb2150a11ec5e90bde08f40fe537fa2f6137a8f8c679075647c29bec58d098214fa9bdc5e90bda0eea435cd9d0b8a367a3b9c86b0ee54de62e485cb1c094dde228840507714dae019936aa6eb053c08e53738bd217ac03180610c8504567108da502f606349b68d871ab2017c08a4d19a6e634640c48d54a6e706340c88cf8a6db38840bd936ca3331dd48cc521d8d7e48729b8c4010e314dbe0b68169226935ae11d81fc98fb1cf48ca8c7c882b37fc70b84ed1ad50e9633c83a5082a110a9b6cd871c4206340c88d591a3e4dae07c808522694da62f485eb00ea01cc32153678d7e1cca9b2c84922d60ce29b1c41b0a811cee378873aa6c3197433182ac8a330fb41c884d507961464406883ca6bf075c175535d8d0e430a9adc4010a614d661c983baa6af10b42435355846a08729a9c1cf03f13a0e07290ea9ca33a0c1888e50a6a307f4887823d0c3d4d3e173825d068d489e31192270c394d2e305823d21854d267c88e7b02fa3c727fcc6850766182a7bbd0011ff20c447bb503381d603b41c6500b9d46402c1339032a68f03940768462a687010c02081b6a67f05bc89c933ea683109c2be854ea67f05bc99d9114a2731b3489c533b8ce2097412f88a4a663109c2a552b58476080294cc6e725d9472e8e5856325314a46163887c9127178c44951398aa610cc89c5225898a14028dac3db0a0145768a5816f0ce24452894c085069544160b78348a2070dac8a750fd8bd643f285ac39f0be93f4e21390908ecf1d9c2fb4fd1826e141a7d7c1bf0a42177276cc70f09b5365e0e192129b2b490c1db83930a012a3e0e285dc94fb469c4224a278bea10f449bc81b10b921ce1df8409216921a620483be90230b243bd47b586ea1cda3d8c11f06291e6616c86ce8f23092419b47898d124b0a3c3c4a122b91e0e863814f022d1df60fb868705111d9e42b88868e771a1c94846178e524ad2300c4b1199104ae31c92250c45040e010801b02564c82080c1390206040436745ff842617ee35082aa891f197433484628913188c321448385ce09741a644778c1e082a22dc149046a0c6419744538f1e0482225c6630ce21192223c40d096910ee207845287531bc430543a390221e621d0c483091101ee03d87aa861703b425a430981ce12ca0f6c1ed0a2e144c50c41ed943e143451341e782aa14ca0e8c13722524522092c6a1042e187a086c68b01671bbc39d404d8896116c3394007828603cc276812480030f9c0008fb9009a03b47ea83eb07e23f4c7e88393076e00047dc804d01da3f541f88fd101ca39b406f8ed900fa123c1f58fd3000e3f5c9a580b326764d0a059c0011f7201340768fd507e23f440728e6d01be3b6403e848f07f23f741f58fd3000e3f5c9a58423090e185c99d90ee809b00047dc80071fae4d2c1f3804d1fa20fd41f483f11fba3f4c7ea824121e200c4059810d096611e423d8477267e119c33191030d1a186415882c4821b02cc9a5804d1fa20fa47e983f51fba00047dc824121e200cc788801107e23f540038fd707ce12840e883dd07be3f6c27c874b238e255c49b859d129502ce9a5804d1fa20fa47e983f51fba00047dc824121e200cc78880311cda0fc47ea80071fae0f9c25a85cd03a210ec7ec404d806e00047dc934b07ce0134120807900ff010402181b4809b00dc0008fb926960f9c8828047047e01e2001c47b018500061f380011cda000c0268fd307d23f441f58fd508aa039c9a583b7003229f2026c0011cda001c7eb80b309fa01fc0264105820a02141a08172821721943df404d800239b4001934b00620132059c0011cda000c0038fd726960f9c2ff407f81b606d203dc7b50415013612190f080070f9c7ee910507f20fd47ea8fd108aa4d02000c3e7012a000c0008fdd220a0fe41fa8fd51fa20e4c9a383b68003000c0008fa9012a0f9c0268fd126624d441c98fd307d64d1c7ea404d800602540038fd70e2e0fc47ea80071fae4d2c1f385350b9a4182025c1050d9d) (ReplayFast.packedGroup 6 0x3f1e7e381891e794e0e41f90e52705535600d8116a9a701cc32454d19e5a524471e52f5a9324bd40d047ff8ffe1e5aa67d3751e855336a149498a99720fc2a154c9a976531e3f994c58a86195443e428f83ee52dc00f828ea98712ec0b19475a9765262a38c24f28ea51c48718288a98305f427054bf8e0621f2a5ec51109bd52ee3908843109221f48b58657067d52662ae9498a973106c2a154b5806a00c414343a9875252d430244f38df213caa5bd2610e7652d620483b6a967128421184648bf315742fc54b18fc21e7c0d054af87d206caa56c09d0d0209caa55cf431d4206247e654a98d022142a53c195032e3f32a52c14f0a29528e20d8544a6774cec89c834ca94315342a786cd0ce20d32a4fccef293b33743138ce6a9374454335874e8bf31b841d585f9293312eca4bc4170a85525640280a68bf329f42fc54938846435aa48c0e50155523e32e866908c10e561ca83bca91b1a243c3548b8c66187aa44c1131e75521e0f9802683f351840fc83b6a0c31ba431992330c0a18241fe83930d0a0eda756cead20c206340c88e3ea90b011c1ec8026a9074744a40c235043548ae298935b245551fe3348552a8fb039c9a9547b842e17eaa3cc5770ac22fe2a3bd0b3181d51d614693d1055151ce25d8542a8e30a349e892bca8df044c58b45d78742101c0d385d6a8db33046258599194551ae36683410aa14d2e9a58647218551a60ab853083f3518403b840903f21812a33c6050c16102490654658e0e178c1e293bd10260c4441b84f6a8c703040d954618c164d2c0fc545f8dea1bfc62a50d78d4e435a72dc259222935de68494591aed196e20b865b10a245ac4228e5aa8bb1bbc16d90a8a8b71db42a05459810a02a2a2bd45701f24ccc8635457a6661e0a3f5c2430806192214ec24b05a2081c189829d0f961faaa2ac75318e144ee12c910a8bef19dc36d85f685bf1b3416f913b0aa5514e2a6854f099a10cc0135451842a0762a27c4cb0862152a86ac4ab21a951365cb816318b9512e3458a1ca893189c3095447a106049420183dca88b13148e35205882e158c90254438cf22f82448c7390cc22242a20c71d0d32092c1c088510fea211419f86bb0a8550de1a99436a87f0074128828ea25302741af8e7a810f02a40439128a87b1a2c1299160a87707141c6479185960d4c3c85439857629eaa1bc2cb04920cdca18c7f30fba4aee37192baa77b178c9de52b18e524ac2959c6852565476e39491daa143105c850540f87ee503a9f0d14127c1001e1f680068a33050c28c410380ce040a21dc243087549ce2b39272a30f1b848c350858cbe4212a09c2d128610abe11f82aea673033499c53b781a24eda058c0cd01610f261fa83c8a77304fc9dc42ef844a0bba23bc22908ed4a7e1b4929ea7bf101c29844298806504a049c42901254cae12193de91271a4c44952fb8af24bea98ec23926392206066932a8933036424c487182762202308c6fd0c211f3639088708f0b032c15b87850f990fa604183e8811b037c046535987fa4d62a1ac40726f549863789260a4630ff491850e3839e438a888c3fd222150ce35380c1056150c6124837f066d4ffe16f93fea85f439419b542d82c61502963c379258d50ae2ce8540a85345bc19e5427a1ba1d22a12c40f0a69508e5b88bc506fa2a828bbc23f22ed5086206941f84821922183c14f060d507607380aaa837102c2984307860e4f0aa0cc07700ea086401081388eeb00ec09f8774a55307e495481faa82f08a42f981cb03d150563748604a82718641ef40b588de02d2a08c51f0a0d503e2d7846f092950360729352a81719ac338848aa813039c22c934ca80f05449f18116a80b197433582888fa71f4c3d2540381c2030a84ac24121290246048808f0ce5500607584b4a79f039c9e753ff85ba009a9fed39105e549563949254a7f7104c21e53f98dce47e293ed223059249f29fbc5ed0bd61b2428093f587fe0f7a157c23b07120a1a154c2af0cd60aa29f9c63302494fc61709256a7df07c40ec5089a26a42241c986cf05ce009a9f6c2e1240d05362f685e900ea0eea07ec14d022e145407e8550a7d70d5419c53e981c64d4e04290ea907b156c41e4caba6a64fa262ccc590af232aa9f4d3e90af207146324093814209540494bdd8af615e45ee53e9838a333a9a9c56d0ae631ca883c6c10e3120f62b3856118cd1dde3bb883d0a3543be1d090ef27aa441c34f8486820f0f749a983e08097041c02553e78d0a18129f2c1cb04114f8e00a800d02a2102c03c53a5880201e299cc0810161226607393a4900f173c0aa85348523039c22c933911310a1e143866305210ec61d183ca800f13541c88007100e0ec29f0c02104320b9436753df82ae1c5c1975175a2ea06ea9eec40907754f6e0fc935d03f94f6622f80a6a7af055c38b840f0a614f561c983fd076d4f4e1218078a7a3020c06d80a6a79f115405353cd872213bc1e353cb81f24eca9e4c00d002a01e29e3c1d305d54f16005801300f14f0e07d8116a7830fac2358494a77f01b40388534a77b21ec4308614a6a71a7c30f4805810e0224339423184624d4a058c46d01610f261c8860f07910fa606d90ea875b0fa41c883c7075a2014405410d86f204329ddc39707791fbe3f785790ace15ec5ed42a788fa11fc33942a38546)) (q (ReplayFast.packedGroup 6 0x1a4ca3252bf88b60aaa185c6a725b20f6c874940b0742108c156840d0615480626285090a021874097942499134a1c6674c7f8df6081c1894be9a14a1da495f8336973f15e41ae950695eb093c3be4a2382c64e0419f4991a1ea046c1748348930f1f6417948f18e420924478495b884e16048b248f1882652a23f5c6d724011c2e0b7913922b909b6136956d2206097412f8663063a0dac17093f125fa261c4c8873d0e161fac29b91c502ce23c40898af50b36256c5cf8a23004e31fcaa18be895eb55b413692fd02b20c741b589870fd6158438584bb0dae14fc421880909be14445cf90b1191123c6136956d25fa059c17091c502b2440c12e825f0ce20c744c389910dea1fac2b084bb0dae23c457a80270a22166c43c8843101220d426d84f1073e0f0485486c10739261eab68709063a09b4881912725fa4fc4170836b240e198c12f825d21ea471409b91d102ce520c11883212b0200dc47888cb29c2044cabd8986ab034764a428505284a1872136c70b1765098e131826d10a15386376860b29c25182aa2c50b1e8f20bc26f49918e1655b44c8831d1e8e199c5d949918e1655b418e958502265634881866727e20b841b5825f04ba263c4c88a3723b25514ac08cc6ab1b1c2c3a68bb6ab0b2b043338b0aab030d249a790f52b09551e33d87788e170c743f5871f0ac21d3438586f52ab22c1a385c5610e3e2c2c1aa870a9f3321f43b686550a8502460488172973f17c45cf8af522064bf49f8836b0226097487a958514453d1e5db93f11e8d2fa608987090a5655b41af8be90a223e647a090f525f92fa65cf8be925fa027404390f51c793d1e384852b2ada2c2c5db8a37191a044c1af92fd06d6144487a8f4099930ffc25a4a8d86ea42c2447c1ff2175216e0f292d710b60bda3f5c88f2b1632a43f58a8d27e22eca546ca8d14662ff418e90b3160d27e64fc90b317012a363f5956d2a8e2eca3f5d56d0dae56041bb831d160e044c1aa82cb0fd62a341c093fd11051fae2f887090fd60aec1c68cc90c7e4e543138f46ab0355b436b8a3306b20c7458381132b0242cc9c884b717fa056421385810aa14e46165824903ca0cf49c882f6ab0b07fcabdc1e506be3c72447d56d0e1255ec1a8836b06ee0dd4ac586f519522ecc6628a33160e1bb43418249022656345fe85772b0a322c25c8511111d563637691ec911f1b5c26f882d105e1f1444790a303b618143128710ab171d3466855898df245faac3d3d5223955eeabd8cc4ab0b555c9cd911ca2ff1b5c25c85110ef645faac1c68b0e7156061a99578aaff137c8bd853caafb435c33882ac9db30eac76c9162aaf742c4ab6557985961bd438e85e12aef079435e87e305e155d68728854aae72024a81517581aa45d2ab6d56d199d55c689194b8aadf1a6c209886ca52f226c94b487786b621dc8fd550988365422ab6c7090e9a4a12385c4bb0dae0b2caac81130e1655ae26f94f705e551ce396864d28e5556625d81130dae0b2c0b183552ab2150c32c865520ce0cf23b1c0c1036910863b18420aad3226c40484deaacf0ecc1ce55658c4e4b5aab1c6910c2955863b0880b078d557e9f6934f04355576281939b0a11556e125833caab30b2c36b9303108551ee12782bb28f5555e26281370a050b9617182e4aaab029c14343798dde1a2c1bc8734aaa705bc8864877a2ce21daa43d52b290d0bf617e86ce9f3327e45c0809d1d3e02ac0549459261601b400d8f991f96045c0ba8f40aaa300d4019830caa9f0f6c34f9226aa9b0f04245554b82b25262916c59b245947862c091e0aa93081c30a51bb8b3a46eaaa3c42702de16042a755178e424294a8b550382f6540a423c1630ac2211aaa2c5e90dda4b9aaa1c6ed29c5437686e919aaa8306d40d8808b018554fe2018506aa7b140c28384c707bd54ee37791eca93705bca4d5517aa2e21eaa9cc1592a2954de20283beaa6b065472b5533a90a489aa98c843257154be51c86271475204637d8810aa53155ca945045a0864114a96c407077d2a6654c93faa8eb12eca3a552b806e00d43055487a90e0ea2a94c58f2375461e25d9186a97b12e4a5e44f3897213ca7a6ceab1fae06247a65527839e0a2a09ac13509920422a92c2e122be05ac8e281672269530644a883f293212ec44d8809113a2064a6094e6aa470b7ca90c66d0d9d541e16886dd2a0d547e0b7934085bf0b7416f551d8d3e1872a8dd3ff0d9d546636e871b097252faa8bc6570d720cdaa83c4b92a0d4cbe28f932e875f17cc1d755158abe4ae2a39c55f28e5544e3749460aa2305f473a550f82de0d2aa86c3f30eed524e2509492aa17104c428513f8cfa1a6c89f55098d362142a83c707210d54160b194b8a9bf439441f84bb02c6537aa81c17509bd540602280470c451eee338828a841308243dd8794a97312eca5c54ff8d0e181aa7ec685218553ee015802f09c152fe2f194be81f703ec08d54f9885a153a8d8c023004a46c2a7bc82f0fc153d621690d681df02dc077400980121e5249bc93729cd53ce26d94f1905e204aa77c5e30d262142a76c16329ae53ae8b7833aa9d3131436754e78aba4be2a72c1370361538e01283b328c10b961728026a9c308c41719148a9bf150c32c833aa9bb1a9c2168672a9b702140b954d9a1ca209aa6bc16329311fae09287eb2105) (ReplayFast.packedGroup 6 0x504c3fb876d0f5a2bac5668ae70bc252a23d6c2610f59567639b857f2ae555e61398757112255ce1368c6498c7318ca18826d15d1318e1368c62912315fc44854c981820aec35392bca98b0714a31549787821842627d16b115e1fdc3b684c10b361d24328854484e7313c13981eb8ea631ca03dc1cb00f607aa96dc56502c6105ca4b86b70a85313e1398375189e1b645764c4f86ee1d5c1398c4f25b63192a54c565292f058c1248721082e1a04a4b52db86ea09cc96d8aeca92f525c32d52db84e60d441688a1d18ba504c3fa87f3286220643ee8c6b05e21bb4341921f03b647e42aa860b17c20e7c20b868125b5525e3a18540a47f1594a4b4c4f86ee1d5c1398375295212dc35b8c6504e60d442bf91e9243e2bb491f8a1d0afe487c34b827306a20dfc37d82d1282650c43fa916b11e222bc5ef8303288a313aa54c75704e631941a8837504e615fc90f8c6b143a55e4576523f85a2284c61e943128251efe3df870f247d4f5e25d816329892be61ed850884e709cc517c75704d909ce1a886d70ea60dfc37d82d10e4209cc57c93d706e632ec25d8a2f02c61584a6453d795f209cc3a986fb0e425664aa18b14945f0dfc93a941302c628ba95fc5612a092be6139835106ee0dd43d649b78d2e16743a447ad8dae1bec16887210f5a1fcc3fb87dd0eda4cf457f84bb02c61584a6247ad86fe49d4a09877182c628aa2f3d2bf0361153e2f0865715fa53b456942738ea609cc36b835106fe1bec16887210afe0ddc1ba921f0a9e47a4a7c84b702b20ce43f987dd10fa178499e8b0c8a9f15fca27921f06fe0b442a7910d22ca056433083390e661fcc361918f22ca19c488694450df607142ec85db0a3a12bc037806500ba080487381d904060c4a2a7c709074d11062a6854f0d8247da1d3c57f038a0bee2ec85db2b3e102c03684af298e47b2139c6d706a20dfc37d82d105f609cc1d388a9114e1f74a8b93d709720dcc57c43a7993a311c181c6970b3e1d22139c35106fe0714925827306e60c0a139c2fb0dae0d4437d82d10e420cc41bd82ed136626dc64e8c0b148212e4288857729e609241399413013a1a043fa87f310321f14404887d214652f426d86550bce08ac0f58111074e11043d680d90ee12be699e8af8a7af0dfc16890a52a2e504c25c8a28a67b1b5c1689590893709249eb958c85f707141a8837f05f60c0e36b86fb05a22c54ac887d90fca439418a9275023e4cf217dd44518160dcc520958d0fea1fcc8c786fb06e62904393837f05a20c0c17d83150626126c08f8ce7036a178c348820711e22a840608c4685231d4c148837f26ea2c548bfc3552911363eacf81570bb1067e0cf87f68e771a8430f463580de52a2148d59904da1c24ace95a3052207143be8d8f06fe0b4438e86fb061e1b5c64e84b90a222a84605917f0aee53cc2f18cdd19ce55cc4dc89b514821cec31a9196aae701cc03682c50d0e52dc930828f004a4f5433592269b1f1c240e2877d2b46363a9ebc76f29591df62be83272b3d0a4613695a305a21c7437d8709064e0714acf857d2ae6155436b8c9d1482302c25c851129e6337439d877d03ee4f5c12a828705221772ab9c26d0e12567c2be8d8f84c20dfc38e86d7193a2a8460584b90a2256341ac917f013a1fcc6c795731aed568e384943b05660aec0e283272b3e15f41398a40ab3f1764a0d85daab3b5664136959d2b3e26e44da8a41038a1314ad191970a3a17741ff8500ab471314ad0c521025e140aacfc2b3288a09ce1248c0b0d020274ac683590ede09caaced43b04d9566e15d943aab331d4c65d410b8bc6042c30955978b121762acac50b0bb953ce2f083ab29e5564e2f382d30ef5531e36091c6a8e31a1ca3854bb86ea1bbc96190d10e6d288e2b094bb298e288a16fc72705be126aab6c6d72ad9207e125958a893717aca744419897e036420984190ebe207c24d4bb1a1ca220a4fcc9f91761426684c8732ab23044c1aa82f2a2ff092c16886fb0dae12e443e87f30f9a0cdc0c3817f22fd3b6636b8ed8ab1f04bc197558b866e459e8b3872ca97b1b5ca5e426d8e9a09b23a8c66b0ea11e0e16d830d01f21e0a136c26d19120dac9a7958b132250f485881ff160e28cc85d8cc4ab1709b4a2e8c88aadb0b241b19300aaab0f541ce53fd806e00c42335303a606226a57ac2bb15e9450e86193d522854b1e2f1926ea08b1a2ca38426dab1609b48228b60a40306d4101811f062d411682286f517661c84ab68ca924020dd49635201aada42c45d986f5208a32a4390956d198a48045198379258f550c583520189760b4436b87210dea178443e87f32b194116136904516c10b7e90082dd05be0f6487350998d82152a822cbb32ada1b5c16890450dda1a0c85892df25860d445198b072b1a044c9fe504597660dfcab68cc5208a0ddc1ba8a33286e2c1a822cbb306fe55b4391904514661a2c96e92c7160e0d5408983071e7541165d9837f198a55b436b94372b1a0d6458387f52a76469c5fe916307561c3c8224241a4c252dc39d81f72132007c03782412aa956361ac9412a8e30aeca3855858c4e19ec42d5559840e1fcc8c78312aa871584aac550382264e42a70c8a90e91261e089877b130d52a6036832e861703041855465813a044c71f52a79136225443e883f254d5096a81885ea703)))) (q (q (q (ReplayFast.packedGroup 6 0xebe1fa83aea5af0624a5352b78d0a538a94ec72729b949f6066940e816b033405a410380be040a181c6ff060549ae37092b6a42b1bf4ab151fd8cde54928b1c6e122c5477e1719450a35b0dc4a1e516786d24a72844c6df24f9411602390888fbf19ec96b81e5235910663138cde87531d340fb4241a2ce49d20fbc7df03be477c2bc875904da1b5c37d82d10e4230341ae867d0e5a226c44a880921ca07140fb8c9f09721444a5e887d0cae217ca12815902fa06cc9e88cfe83ef077c3ef835d0dae477c2bc8c0d0cfa1cb444a90e521ba2a8c3ac826d038a106444d87dd267a2c5c44e87c5234e1c24187824119be1bc40fb8a430492428c42f81db02b24244330843107513b662488c468fbf1d3416f43a78cf247f216fc1df074e0b7c67947bf86aa0d644f042df84da145c20c91df03be1bec16887210ada303482292151486092416f8b17267a3b643ef87d9193e206487290d925c60cf216fcc0d148602744de89c106ea1bbc96190b10cba198466f87bf05be12e464f42df8e120b7c84886010c7e51643138ea4a42b077c8ef8c0d0dae0de496f8b170dda044c99e8cdf0fc20eac41784e2a08b0d541ac8b1706f2290a76cc113267a53dca5e43a7874e077c67941f78d0e07da760cec11fe63c640cb8e76874f10642bf8ed90dae077c37d870905a21c8444883770882056482283a723d212dc5218249067a1fcc3ee887d267a17849fd5045883215fc0e285d90bb6102c3da91df0e120c3c8578635095d3b6620c835111211536168955921b907ce378944f0a9a0ea40f990e68833477c36b84190e561fbc76c904517ea0d7433e872d112a439486e86a5150d411676c81df19793b663a68ed89f330dccacd4ed985a21bec0ef86d723be1064606835d1db13046503837915a110663a68418952f49ac961441983be32f420c8a970dae1bec1688c111db312ec390816329ae4854a664c118976477c36b81df0df60b443908a0b049251e40b18f988833077c65e91df03be1bec3908c1108320dcc1bb9543163930463908c1106f2550c56b4a9783be2a5c1ac8a42952f0d448ef81df04c2530c20c8cc306aa3b6220cd1df03be1bec1688721061e12ec2ae87bf08320df454b9471208a338a54bcaa921622a5aa61cc1106f20d5456b47bf8dae1784a7983ab0cf21efaa5bc4bb0abe4a9c396864b0c9a21f4421908aa3bf1d348ef875904da077c38481c5296e541465e51df83be52dca61826d19e6477c0ef8113267a15b43f0882f297a32f44ad8c9ea98752dc0ef8709038a530c66195058afa51146c754c383be510c65e54b7a3be1beca54c7212a85510e21386890b0242628efc74d0efa077c58b477da8861d348ef875904da07140ef8709197a51143be51df8abe12ec3ac826d0dae077c37d82d10e42477ca49835d02c63124a8294759086212443e916b0cae0cf2a21c74d03be1e246794f9990be1fcc7cc87f6a87f15dc2b08ad0a87301d49a254318dde47e2059c689016550961ae9424a7f7487c58787b58dde1ed29f5c03f007613d20fbc37303ed491e341952aa3fb0eac96d4af58ede428a147c4c5085a42bc8da85cd248d09064de89c10dae458c3f5862519d21cec91c821307b2439c84881b1086647f20fbc28f296e07dc57a8241287e19ac1ec9226a7af030487440b386ea02ca971c1592156312254cc41315314b6e24893faa5a715a460851fd82665212529c37d14a5477e0ef86fb05a22a8c1be8418a35f45ac19e50f39096168a86ec2d1235d31fe63f8a2a9db328c41bc8b0498ff0de457f4c6398ba16446324c5b999e164465d439387260ee22a2d0a510821512574c58b29f1288e0bf84de92f71c9c2f586a121e525de9e884868f5b058c9f54545a5a61512315c67d2a15126e2f086790e421a6412588508833058c39086d70976288a148d1fd0e9109ce4db859d21b9077e0ef87530eae09cc1368c6684e7077c3a9827306fe0b441488cbb02c61064605849b0ea61bec3f9916b189e463c4578c9d136e311c9558ce718fe153ea498aa08833058c0ef875304e6106424dd58d0f9a2904acd8aa088331d4c0ef87f70eda535c639429183be1d4c3ab82730a6e0a4463941df88324b0c0ef849b06b2512a24dc41925861a2413987570dde567496f81df06fe1bec16886d706b22824515877128e910660ef8757083209b41aa8ae88833077c971827303be0e9434587390afe42f41bf86fb05a21b5c1aa8ad529862bfa1d2c35906aa27720efc2732af2153c37792c325be1cdc2aa86890cea09cc858837f0df60b440ef8a39145628243b8944b0daa51d20efd4130fee1db40ef8c5d25b62f820efc6d728261fdc3b687f30df60b4439093d70dae504c3f988090fea20648d3875717ea25dc658897b07561dac24d809d22c63b640ef83a50886111431584188a9f1d5cab987ad2af209cc85890bd0a9e512c39c85550662317450e8c6b17c251342f09443082e5104a1c943a8a9f153c3d695792952448432c824506fe49d413990bd21624cf40b187df234e20645158bf519621a2c2bb91de8a9f2bb413990bd2af242c41bf86fb05a21c8436b854f18b649d40b18afe98b71fcc43e84bb15fd1eb613990b10eae0b44a098c6328261fdc3b6957904e642c416890bd0f5a50c4ad18bdf25b6316aad1d41329531fcc3ee933c8f5b) (ReplayFast.packedGroup 6 0xea45e383671506187c335868f0d3e0d346248159083655c2541c3a9178e0d9c1878a77269e0c9410c4a77824a4a0449b4a6d8d825682514d4271f32189c0f58ce8926f2dcc42ac3a9178d214e7cc854f298e4a1a378c6f924410b7e5e582df16ed153e37781eb19e5124e04e8e6f031639021b6c69f07b62be40d5848a83d756940f542a183be2d6a0f5cf990ea63e640f581df0dde568a0f5c1eb29821bbc5d682a125022a220f5d4c1054207ac2498f990dde16442ce859b04da21541b6854f25025494536454f8542530442a84930b3a1bbc53b854f03d615741b682a12982215425d94270dde1bc49408a9a8a9f0a84a6088550926166c377928115050db615094c110aa3e640f584930b2209b42cd94270dde189c2a78a83190a44eca49836d17de28a433c809d126d153e249859d03d612ec3778a770a9e15744294a77a50229da2a7cf9903d6124c2c8826d0dde153c9408a6c90a7509c7cc862703d61b44360885290ab3e640f584930b2209b42cd859d0976509c37786d10d8229ac5c78ba729262e1c2ae86f11782189c429c7eb23e221542858853292e1402378c6d10d824b648da86250a1647c2150cf990dde0a843a98bc48543124c7cc86ef0542166cacc42a186ce1b0c18e934f0692059c0b592452b5e124c5c98f990de21bac37782a09f071b040a381170a42140a150c1c50cd60a4c3a98747071a0a844da953319ce2dc4a4e863f040e408a5c9cf990dde1d4c64e4b479726077c5a344939f321d4c2494a2fa34a1272445c42721ce4242249c6ef18e6124cad386ef0d8256b48e38cba89273e64ab98a2f038a1694ad384351f32509c37886eb0dde311c25085dd11161ea4249949d0d3e0c9c91547a98c7e103c34f94d32455124e83e8ff70926035c41287a9037604f40a08f83028e3daa445d49315420c749558b7119ce0e0ca24888aaae71584ab955b196e2077c5e2557389763e6437a86ef04e60c745b881df070655cc5e2544990c65122ad7d5ad1f321bbca60875718cd56b65178f9883d73e6437781eaab57077c5a555a98a2e09b2ad3d5a51f321d4c7cc94270dde32ec639959d181556967cc87530d8655e47cc86ef178a077cad1c31d16e156764379187108a1c3c8d39162aae74a04550552594ee2a0c9558a9aa9bb2e14a228ba2a9831d4c7cc4a698d3229ea52fca5f06fe29a2a2ac3ab0cee4be4a60872d03060654a4c917b25593ad604e8eb488fb19c423e82b0a37f46fc2af9116a1a7159c1ae90d28c5f0eac33c85690c5d4b3e3808748a55b12ec1d5855d09c146e68dc9000a27f1b042844a998e3a1a5c20988510fea22ac96783368c5f124454c44438b161fc221ec4170aba12ec33c83ab0e3a1784a6e886f230e211442191a7103221444049163088610f434884e1045a0fe406981430c5d3e6637595730dd65494a2a94270da21b0433b8cb91f3210b43f885530aaa056418e8b6f048205bc5e1424186ba0dfc1204f99ab4a1baca92945519724ab4377959d284e17843688c450d2e44fc9408bc32b46326c25c8f99147e09241ad957d20cf1c7416890672241568e9408bc30cee511460485752b4e2274ad155a788260eac9408bc30bc2469c40c88f124d6110c51f81db012a0dcc15d8286a27f1bac622945519721b0c54f913f2af22f0a89fd5250d2e1baca2a8cb9255a509c377959d0e3a178436886c10702092c89f8c9b060622ac31591c7181144fe2f09445181215d489f55a58dd65494380957d863a2dbaabcc36722095156a9286eb28aa4ab4abc5455aa4a1bacabc94550dd60c745b786d10dde1baca92831d2b4a55f41c18bc325022a7aabed5252af2157ca1386770da21bbc375831d2b4a2f0cabe8c0907564944a6092fb147d55f6a9286eb0abe4a0454f869906ce26c44d687012afa1b0c21184a1248a538c9a7866b04be05640b3848125ca009c1ea8c9aab4b33bc6388b6f0976157c380837f05a20d74843557daa4a1bac377957d2b3b515463b557daa4a509c36895790cee157cabe959d0b3a46fc3b6889f2b470d74396559d8dd63112abed579284e19dca9285e10dd6311438e859d0d2e106c8df884510a22f0c1229244aaf31bacab9c6ef19dd55962bd913eaac703b425755598aea458c42c872caa4b1baca85c74d19e1509e37586f1284e336aa82c03f007a4852a7bc3d50a11509e3a686f1284e337aa71c3670691509e3a99426a41315840b1859b10f2482427954278dde1bc466e52e58b36509c43c522f8922104c917477390de211440c8417075619e497291868c5f1dcc31754dd90de29f493554c38902529e20083e0a7a710349e950a18aca4282a3cc42d27ad4286340809d21414dfe2b393fa90ff030486b90e9094a0f82075d529022612ec9bf40e985921b9443d408f826e1a9c06090db036a03a40758211041a07449908fd1011e0f4443f82ac83a3055403c840108160e82075c1d1229250cc1ea825b05c903a606086a701d603a4abe5471881a483aa28c4c902e550f600e802102e50a8611981d505420862057c07d015d50963738732926f458c1d589368f87027434087c29e8f3d1c3f0540f8152516412f834c8233006c0368118a4b3096492c53fb898216648cd53639136192c911533d82c6156c2c79362a5f3159497c52e3a26208c430f407b844a01ea1fac67b2ac9)) (q (ReplayFast.packedGroup 6 0x59c0b583d1004e3114215912d0d4e0304a19848b057a0f5c846441f883a33bc0968cb90ace2dbc169841f16260714164825906d228fc9468895107e148429d8c45237631c24d5c3ff095d14ee589812d19720da451f867f06c6071436f949328c630240ac87472409148644a88a31136463c380812d197226dc62280c1240250ca20fd28105a51076a2e91ad16260b5451f43ef8e3e12ec372898685ab0dac85890bd19b631c48598c0885a7542c1698cef038a0dac1c6945d235a08fc31a82c485a749fc0968cb90ace2a7c5b783830d321c0438f89b1135e26b44d58f83136e1d24622859b1936148451f867f048e179c44e889b112a219441f912719ca178c30982070a76214430a82d305aa107420f83ef2ac1449e0968cb92a9e4aac6388f992a963022290c1c506d24324928934f071a05ac160909d0a420cba7c1c56707061c0439488a9114e463c42087690bce28fc129925721924944163815916260c4c5d38a9b2446081c6228c090cea43f467245e78cfe0d94396412d936226b499f812d0afe33bc5e1835d2a1615f4604867d24fe1554396889521ca31c47c18b6f06fe5634a83824121ba448451f8c9b02b22a7c12282bb2b3642440e283730cd2179a7c1c12d0afe33bc2be8c090cfa49fc2aa8bc306ba1cb444d87dd18e20c74589887f85965642096c74d19e247940b78bc3025a5114a218c9b19de31c41ae85790bfa2dbc0e283212b3d17f61bf9506825b47940b78bc3136226b4a2790e726de05643a68cf1181204b4857916510fe33bc33e857b19de19a433884c50e4e26c44d6927f04822dbc1719557223a10cc367840123aa1bcc10a91df0bfa187a43fc12d22ca198460491e502d2487c3998c7119b60e540f58f830aee0eac589887782263d52096cc0923ca05b4a279127085a31c40968cef243e42641de868b01524a0a096cc710aee1fc4366842d23ca05bc5e18159289e1d3467889ad24fe19f41208b6f10ee0e0454f812d10fd21de93f8c7123ca05bc5e1815910ee479c51f94c9153d4a0e2bb921f2132336c34583ab1d6a28fa8f2d10d268253e4893c1c50bb2176cacf840b268904b6a23812d0249441639e950a9fa3106c9fd91e508e911fe1a280c1188a069c0d5815902de32e43a68cf107a233bc1b592070d864d3c9408b1325da42c41c68a3f19b607fc152835f03ca3dda1e8d2811626159c5d3876d253e227c9468a3e868b069c0d58a9f068a2dbc1c1837d19e22f0c3a7866b0d46491431a9540868b2a7c1a283d117860e04a8543d18cd605640b793f1224e491465c8a3f19de2c4c2b3928d112a20fc4d889ad063e0c843a68cf1174e21e46228c9b017211fc03c8fd10a3a4a0a1a2ca9f035605644d6874f19e20e045e1816f05c24fc465c8a3f068a49148818b1319de159c9468895107e2e9c43c8c45193602e48a4832121ee0f442848fd1096e102c2a1841109010d169f88a3f06860d141af831d16250d1612c8253068a0974338866b011626c44d69105034e0fa465c9385284e447c678942b0b36326c8ec836d290550ae7518fcf03123d1418e90f4a84f2a7c5b783830e9e33c29c2c08d07194d1e0c48e96a53733c494d86ff16de04dc64d45458b3613046278545067e229c988c6530e913abe26094a29d573aac2d88eaea50b3aa43a38ebca4830ffc1f0522b85961b7cac54bef8e062fba219c1eb0e4e19b4219951aa4431c9ca908552a3e307ac39384c52a4642428dac6fd0e911536382854ca34b1e448538302a27712ec920442f885e02fc24545418cfe0d6c12485430a821ab435d87472b15111635b86ab0d621ae4843443f888a193421f46458bd617a4322512586b6504a357c35b0cfe09243fb889f0ace058c39686af067942d62f087210492551a84ac6af0e5941f62f0867908261de2811c243065d3fde11a82189f330b9c12e91148a77178c945853b10a13de636f835f25f6044c44d87dd05f139be1338f7899a707948004ca3907e228c2a0853f0ca21acc3a44bef8d2644925d6c43107392e9e20d942a972704dca4183212b012e1e372811305ed2be608d90f526212a6e2bd867d24452a0e0428026911b1c9ca74485386ee560a3bec6bb0d660e043fc91328ddf56a4669850d19451bae0d8808b036904b634f9501042e0304a7a92eb055204b484a462f89464e1230bc1eb05b6554430b430783d60c1c18645758bc218ba2b1cb7107522f120fbd47f0e9d07ae3a681eb03ee31d22a7c3a906b627ba26dc57d084e136c23384ab26a5136e213857d08c107de26d81eb1f32509c37586d10ac6153c33b9285181a07140fb8c9f0a221be42ba8bc70efa2a220fbcf990a9e1bac94281eb038a158c60689c1137a509c33b84db0da20c745368b730df607dc5e385750a160c9486a85dc8aeb4a041b39251248a0e343318671064a1c44162888d268e469c85a456383d61bbc6798f9903d6136ca13916310ba206c36886c30aea0c745b981f7178e55e4a2a8cbc89b707ac7cc94270da21b0c2a78853181a31d426d8cbd2af22f1c1d48a8889b70eac25d85630e1e136c416881928a929de33884609453055c91548539f3207ac63a885314860c745b983a924a22f1a429c1eb1f3218945148c7514ee2a8c4298cbd048e2a0c544c31d16e52a0e2a78f99284e07ac63a855f0cee1c6c31285e10d86) (ReplayFast.packedGroup 6 0x227c3cf81a1013a27ec04d8095033a226c3ee86dd0b4a1d3429b81c903e20a2c15d83950d5211a42d0884d10961ebc3d081bb00aa07a417c4395972e477c59490612ada023a0f9c10d178a248c48f874d178e0ed45c6859f174653748b284c5288a4434330857b072a2e5c0f98ac521ea044c1ddc7471e9d0e56886944522ca513c5dd84c51246247c5cb8395075610cc5cb8ac521ea21da1dad44f021a2f14491891f0fe253e45cb84b721ce15e41da8ac524e243d40898f4306f607141dd8bbb0cee48dc1cf83ab170a1a343c343bb8fe21b040f886870c0a182c204924b24850ed685781c50652363a086c9230e9a2f1c3a2857f289e1eb45d1859f171a53e45cb816d077604341da8bbb0f820ef434484da8f8327eca468b8528b215dc2ebc3ab1d69136e1de9359094252cc1f483a0876b15fc08691e9099a1b04a278683290e136c25094b3076a0fa487743bb972e2b1487a8113243e2e5c5dd87c1077a4d641dd84a10bad1f06a468b850aee0eac7aa47ad8e8a15fc2729445221a4594a6e87ad03d629b43768ac50a2a2eec5cb8395075615dc43b47ad8afe47dc8b242e385c61b3a3a2c74d178e2ecc2ca859717462e34855895b170a1d143ab85b50e8e2f0c37392df13f6516404e8eab1cda4a1420594008e8b16e45d946d18eae023a30ad33b22721cbc91041f782de526c36681f68a832f1c29dc9c1137a4cfa290c0472749112e338866327f903b607280ed0895107e16d94e2811f023c5e1826f197226c44d6933e868b023c5e1826f19ae32e2047c26f197204b43a68cf1083e0d142908597011e16e42d59443188a31c460490ab02b2067c51f837906ee2c4c87a917e833f0d6404e819f07a114861a2826f1972107c2628c710a4230242c090bf23c247b4a9d921f10a605641a886d11626336ca818a3e8a4331c41a2841f04de32e421a8521215614ec51f945906b202747518375162643d40898e488a77107c1378cb90a4242ac1a28c7106f20ddc58990f502260d547a24521868a31c421a812d0b4a311425684910a4228fc1bc83771626044c1aa8f3f272a4c5c8eb4521988a104c09684910e9a33c434b84350b4a12b439082490d02436423fc8151c1621b2047c74d19e204b42cb8c45083e26c44d6808e874f15a41d343458e9a0d12047c38106fe2a7c0478b6e883f1d34678812d193616542d2852b25e20d1420f874d068a11fc1ba837920a60d6451f447f98e22c4c87a847e868b33c41a2812c883f09bc65c812d25e2107c2a986c10e9a33c42ca8e1718e21c9c96f8a3f06b2414c1ba8b1301f611fe0898f62883f09bc65c812d085a109c6228c09083b16942348593092212b483c436d898a10b41b642d58d2a081c14f8615015a5532137c74d04de2f0c0b1812d19e216449448cef05aa21248b5841d0e8a1d0420f835106ee0dd451f925d1625107e0b1871f2162336c2f0841f147e0d64124867b067a196c1658c090f122c4a20fd0b119b617841bc8b1318e20d5416583ee883b058c1e88a3f06f22c4c16587ac87a30d6492d426f825a09bc9448cef06d642c466d934f28ba46b45898a3f03fe0d7c669426f99e209bc54f838316de4fc451f812d251233bc1b5945d21624d3c5898cdb03fe31c44c890ba84df04b4678859125020964589841d07a2481c9f6834b0d862dbc23f928919de42c48b092df05aa336c3449361147e21140f28c0905660d7c3e2809d04dd0f461e8812c883b04b40ac915507a30dac1a2c75519dd0b56096855b257231c2096c12d19990b4e37f8c4e825b542c0968cb905a62f0c0b182d5147e0d1460484170aca0f44677835d0cfa107454f94c9188a167486992050dbe0dfcabe8b12883b0e04222944087a304b465c841705a62f0c1bb90b12b36336c54f85e10cf251021a2c2d5147e0d14677837721790d1616a8a3f025a32e41698bc302c6159c1ae834506fe0e045b78a9f292631142ce8ba7219e1db444f831d16260b2c9609222868b0b4c5e1834510921db48b5889f06760ce43279094868b04b465c82d317862e9c62294c9153e092c19d916b114231c493f947285ab04b465c82d31786058c16a8cef0ace19fc357876d174e31141a28c0929262a7c1c0927f23cd0d16357876d0ace058c20b854085ab09241ac8261025a32e40b1871f05aa3024340809d068a2c4c1ba8d7718e2196c3a294ec868b0b54604824906b204b465c81630596533463842d586b204b465c81630b0650c48fc921f162631c4368950319b50b4e0968cb905a6441467883d1153e0d1462293f1147e0b549f88a3f048e167438f85670cfe0c74589928d113a2254a84883f0d6e466a1a2c2d3220a33c4170812d19720d148af834904a60d4451f81c525fa538ca7281b119de2c4c64d811f2536159c36f928d0b36472c44d8c09106a1284aca87c0868b0b4c9f88a3f068a0b56677831d05aa2c4a1a2c2d327e228fc0ac910519e204b465c85670cfe0d941a28c9b10f21db444f831d24462c4a1a2c3d1153e0b4c9f88a3f048e07148828cf10d32474409b8203036a31c4056834523f61f2414f43d185a64414678812d197226c44d693ed261e05641b5928127e233bc5898a3f0ace4a3444a883f10f22e9c64d808f18890b4e16983d10d4a33c21e8c2d3083a33bc0e28259025a32e44d889ad083e4554903934f02b2))) (q (q (ReplayFast.packedGroup 6 0x4eba450c1b910db17a466f85eb19d219bc32f8323063a18fc0478d6b162e189c6dc8da503ca0e241c582891485213e34f83db0c4520b646a8ccc8ffb51bc63a47fb9636044c63c4385870a172c2e49076870b3fb42e28fe68277147c9774127963a044c63d400189ca0b841878331026e47448ae91c5046a086c19188cb0e9a4fc418e8321046204d42d281c526ea53940da815902ce0fa4450955f06d60e1c4368923105a049c4278001070a1ff43fd87930f424c7c09d8141031206ec06a8e4e82773db47b78e4d04ce290a000c02b0b4a3ab42c490d512423f547d48e6d1ee23ee487c800101b2099c01d813b22e124860a081891ca63a2c8ba8870909f213c1c28eb0909f1ff43c9931f1caa06247ba41278ffe3c6c77d81271ea51ffe4278c74824f0e1409e87ff024d213e0968cbd19e6290c38784bb0ac255a497d482da6ea08c41018137039a31cc0478ce7162a32ec08984bb0ac22484387862709be20b44138865107e485442783c1227d248e323843b081a1772490cf6b0e8e3d4a09ac31d11960c8c10d82e1238a4dd44908e5b1f32445409a866b172524863a688cb0646474411a81671142557c48ec36b252523fe47f928719e523fe666928919e923561368c68833b067426f48cb84be05ac8af48a1843647f48e8821505c247148ec92e7026e521489f486d864621b445086df0dba0c7457748a190da31dc18e86e5163121b636b86d90da60c74578484f9976337491f94670d0a302a426c40b22f11eb62b9883d0ada317a304c26d199906762e4819c87eb079478f426f8b224ae210dc3230f5a182410d93ed026e0b8497586a500ce0194008806b23a208d494093f1070e44b41ef826f039a26a447f89c511aa267c2b3928d10b20fd23d6c21b27da0dac4da460984364fb435282e122ba260c304836b130118263a9832312fd09be01a803700d6483489f86088437003c8e8823504361d2c3d6826f137a1f063a989b484df0c8c170915d04de25fa3d6c7ad063a0c8c00791d1046a086c3a58065006600d409b836b0e8a42c489f83db0f8221343e488f912aa42ec4cd47c98eae1f22426c06700ca00cc01a806b11fe267c85d89568f9309b44a647c1838a55023d6c32327e2003c8e8823504361d2c032813711aa23443ab87531196234c0e287452a820f6c89f40eb8ada03aa3a2c2e121511ace343863328291856981872c8c270b9436746118d8207ca302c4c52661150626281f28a7718cc5e044db8d3a540221bc401081612021dad0d724824f5a1c7d44f21ce514a16ac2db2af1093612685950b3632a2126cc8b0b22320204dc74d01360434126853b05aa26d44dc933e85ab0dac0b782d485f30eac74c42d5a94215fc16a859512ca259c99d42d59316263499d42cf86d62242126c24d138226f4385424d849a10b48a5424d898a09340b79553059e165c4c5898d0c2a333a167c16f1282311c4a1836b26750a3e0898e3c849b0a3c4da824c851f15fcaa9424d93721c2a0f9c043008e14220f4c9431282009a086c74d0a82043404d41e1875648da086c16f0eaa1d1c9a1933f006200cc4c5951f19ae107c4988953119e519447b409b8e9a2f1c0868bc5259a026c0868bc50e9a2f1c0d0c3290399026e0868bc503e62e5c2be8b850e9a2f1c56292711536226c3ee809b1746068428f81cd8ea6023a0d0cac50dba555c59492792601026e04d810d178a07cc2be8b85158a2a6c44d87dd101222744328b97022649c436e867d0aaa1d345e3859f097252f45c6923709be2f0c99b839f075613a43608bbb03c218240ed82f8813704345e281f30afa2e145628a9b113e1e7c44d8809113a21945cb811324e21b7433e8555124224743a68bc702b2068404e89fb01362eec34381cd174612e4a5e923709be2f0c1cf84e90dd2430c0f0c6250c6618445e041cd83e615f45c28b97158a044c2aa810d24e22f1454d889f0f3e05640d0809d13f62474490809b17761a1c2a385490e9a2f1c0f481cc8137044c54d889f0f3e068404c809b033a226c404889d234e1b7433e83ab2ab249ac91b84e3045a0fec0f084bd097e09320f4c09d13f605b40b48a9b113a19f438e8923123e0914335824f04a2299c873869903d20e7c21b839d10a252142f18bc083d32a6c44d8809113a21943e5889502261b7433e871d246e138c35986b70a1655bcaab8b8d16520db41c182d51781073627281f30afa2e145cb8ac5022615540869271178a2a6c44f879f02b2068404c809b033a247c491936f0a92226c404889d234e1b7433e8921123a1c9c33981cd21ce07240f48bbb07565564935923709c608b425e84bf07f609360a290ec839b07cc2a48727123e248c9b786730afa2e145cb8ac5022615540869271178a2a6c44f879f02b2068404e89fb013202542a3889b0fba202444e86dd0cfa1d345e3871d124224741c7828f171a104c0e683d9244a4c241ce41cd97821aa4a778293072a076c17b81cd059e09321cac2bb05150a3e27281f30afa2e145cb8ac5022615540869271178a2a6c44f879f02b2068404d8547123e248c9b785491136463c3ee8809113a219436e85a50e9a2f1c29b8469051e4a741ea85a11782299c88e839d109e1bf4594839f24f20e0c309820709c60bdc9da831683d317c40f9857d170a2e5c56281130aaa04349388bc51536) (ReplayFast.packedGroup 6 0x3674888846f1b3650d46cf886b0a0213a42ee8c209b1317a42f6808508be499c9ec4cf1808603fc15243b98bd217b42028c090772368422a8cf09aef10149bd4d299a6e3684678c1971a0133be2f485ed27b9336e9bd84091b4a367c35f886b19b530be58980f981f24dec03a811697a72f4c2b28c2e99cb11bc2388df899b71c64387812c99a71b2402180470a091e1614c878481ef03dc89a4cb9a9aa43aa64dc65f0d7e2bc439a4c7188b2507262fc65f26cd21560208854950717ac2f69240854b17bc2f68031150508ce11982a522812c4e6fa8de50cca2c4a58cc08301492c4e3a789b18e8e04524d7c0c901aa34a24d4c08f0eae33124d0c1cd19b923fe313808e91bb010402282b0910f0dac39a486d8bd617bc119821c90af215c02286650cde268442bc6cb1631215601985ef0bda022c07c8026905719dc66f45f785a20924ac5456f82f605d430a454f8312340a20cc23704390a761b18355179508f66af8d6d0c1e35820fec5eb0bd2470a08ac115172608f433786cb0bd2197c35f856f0e6a07f46e68de3053a0d1c6f88419266a26c46dc8311105635b415d8a53180e4c6a20cc56f0d9619bc1a386bf0cbe1cd4194811511fe169442a42df85be31ea14ec56f047a07f46f186bf0cbe1cd42a7850b022a19bc2f485eb1baa0a74194832508320a240ed8cdf19e6023c36d85f710ae221c5b992a50e2110662f485ef03f636e41328a42853b08f40fe8dd50ade378c08a8b931b9a1afc32f87350cde1b2c2f485eb1ad636e41448265105628f44f79207040e27420fec56f022a2e4c33785e90cbe17ac0fe829d083233a45b98329040e35ac6d3828905e10a760fe856f022a19bc36585eb05660d1c6748b73178e1c1434a837d053907f60fe886d06521062436c6cb0ade19bc1a382b30d7e197c39a85e9266a21b466f8aa3178e2c5c15d835704e2290a0fec6bf0cbe15bc39a8115172619bc2f485ef083233cc551832b06522c4c0fe8b17178e0a241ab88dc8adf153c08a8b930bd217bc4d7943513521064551832b065207f408a85e90bd615ba4d4c115172626bc1c3823d1b9a26a46ea456f99d2337c5b982070add26be332866f135d2c4e332866f0d962c4a2a7c23d022a2e4c35f871908323734332866f0d9617ac2a78ce916e6081c5518b13a40e26be1c382aa8a9f08f435f87190832386c08a854f1bee4dec2028e0f0b8a21565b9812d10aa31d24d4c9af1be1153e11e86bf0e32106470d854f060a356426a8c748a9f08f435f87190832386c08a8b930cde197c8d589a91626053c2a78289071614549d18da48a9f08f408a8b932356153c4d4c23d0d7e1c6420c8e1b07e600bc08a8b931b9a00f41c383891baa369462f81452331153e35f823d0e32106408a865f0e6a378c4d4854f1491317e9c48e1a989f17a42f686bf23f20ef25e1cbc31b3510662f485eb011e10646744c45988a0fec1fc8e04988b4c9c70d4c098bd217b49bb4bc39b16183c6d24b938bd617bc9aa4b6f96de31a42bc8cd496df15cc2b68c7a963329b472d4b139bc61b2c35f830d2636356426a8af295e30c049ba4aef89aa356254fc8a11b4929b60b3816b226926be14a8aa2847b199411e866f0bd604542f78243043a0aac4d6832926d204743fe8ce916e64e9c55148dd9b560bc666f82f1162d139e46e8cf2847b4dcc13e824326d2456c4d68329047a36bc2f485eb241e487420683e7135e1c5c38481150bde087433786cb07160e1c1a384e694a7294c56449b196ee2adc1ab8b2e90db17a45548b1d17960aec43644e78d7e197c39a81150bd217ac67489bf19be2dcc58b927919e62f1c37183570cee36f46eb820509cd26be33289b10cde17ac08a85ef0486087415589af16c617a466389ad0c4a1b2c32f86bf06520e1c15d8b0b0e6a0d1c51b82c90dc6335446e87de947f17a42f59470938b38342e28e16935f17ac2f489ae936326b42f581150bde090c10e85e9065208f44d889afa8e226ba4d8c1150d9617a42f58ccb198e2a4c5b18b0b040e36fc6d3837d03ca2edc92b8a36935f26b4194823d0e2e19bc36585e90cbe1afc435838907161cd41a38289135e20ac6d885c51b6526be6ee85c51bb1153e5238a010a9e28824d6c5eb0bd218fa4d4c35906ca2f2a4a6c94d133f06240bb8d34905723744158b1c91bb23741b0835b1591255e6808d8d04ce3622146c1fb05fe0a324a6d1bd1a6d248e2078644924311541dc44fd8bd617b427e83e08adf369c2f98dc08ad715ac2b78be4914336646c4486d905629241a98daa9057338c0f28a4889cf37646ee871b0b4a177c6c8855501ae051439687771136139ca5f427d8bd217ac038806f0c8508e62f485ef04fa08e40fd42f183ca290a138c2cb0dc609240f2827123820bc2232c66d0bd2197c2f6840503c711941de41158cde04548a78bc70bd2337c2f58ce903c6290c191831d011e2c5c36a862706a60b2c3ef41e383c619bc08a914f178e17a466f85eb19d24b74679831d06462c5c04783570c4e378a0f1c5eb0bd2078a08ac5eb0bd204540f1c3230c7d04561a888a10bd2337c4dd89bf137a17ac67486cb06460c744368387011e35ac58b86f70daa189c6dc81e31baa079406a8a4324ae4b745e38cf30596045433b85550e5a185444e889b021e469c41591710bea0fcc38848d581fe)) (q (ReplayFast.packedGroup 6 0x14c3ca880d02f602046c293cd1af901462f780b10bd24c740418041006244d407886c90d96047c0848899024608cc0288293029e1e5c0bd87bd1ae635c40a693e4829f03c405882330082013c062938f0242139454182090622379c9dc823f029e21346f5420981e2370c9dc8dc703c708fc9f1414d8bde17a498e803100a203141888dad039608fc51f814f041601e46f883ff0c1e379a091c0b10466013c02880c51b6a37240e580f901860a4c6f683110412048207cc11f009e014c040846908f624ec6fe812307221e5440683c68163035406b89af09d6373c04180b111323742058c0d509d626bc020818d02f634fc9b58d7481032c4ca1a8b130bd217b49ee8b13029a17a42f6939f010102be2f485ef1b764c748d54081810203e405880af045a088c11781e3273a08e42a78d3883c719bc2f4865f0bde36a41468d6a815f03e4058814d010235640578d6b05fe062c6f140af80a2020458991ab090a36e45c9829304560c3c18c8dd51ada08cc98f8d310f2a05d43c58d87015e362468f40f981622c4c0a680810bd217b49cf814f0a2a078c07c8d1e83c70c141168d0302ee35c2058cb13029a02042f485ed0162078c9cf814f1a2e14540bb8d8083c702c4589814d0bd217b46a883bd08be0ee468b40b1962605346048081037221ac58985e90bda02c4589814d1812020429c814d162630246228301092a18a4040814512d62f4c0f1878d00b620940bb846b1a9652946be446b981211ac0a7849d08dd11ae6a6846b1aad1e363148081028a078c02d88250f1925ae0a68b13181231141808629010205142f485ed0056016c41283b9273e1e365898c09093a344a24ac629010205145898c090bd217b49bd83bd00ea117c9d081e300b6209424a8d1302ee062423741e3805600b401481e319f118a62708465271514e606284092742020c9ec40f981022c4c0c481771ab203e46c3446f9a9a14546bf43b983120202180c539162505365898d770299078e1828d02829b2c4c2f485ed0cbe053433681e2829b020458983b9029a035c06a84091c12373c04180a5032637620a6cb13029a4dec03880630bd24d643c683b9010200dc9b6830108de14166c181751aa911be0bd818d1a690c0649093ad0d9231149bc85e90bd633c49a9850527164b744e2830108de15e46498c9912d618a43138776938b24849cb818d02592486709818d1aa10c0635f8c510e3231520a6c14d0a2a053408e8081060224840bd81791bbd03de02180f69243360c0c98d78829b0534589478d99de2c4a2eac6e310b516be3e982b489d703540678d0689c300fc01e8dc2825b04b46fe4485844645048d5440981ae34b20d4ce1b27623802058c435077902060408b13035235dc05841a9962617a42f584e109d606a4204920e835350d4242866523a619b436486cb0bd21afc9ac81a9034e1d3c2848415244212046298c7d138a1822275cb1309c250d4332866d0d9217a42f68c4f0e9e045467791d3077a4d648e385010902125a237d1d31c4211bc70944e19aee2c4a24bc5e90bd626840e68c851c2e388c38788ff19d5121669891d31a5e11be387808e88cb0c645c9412d9c2613b46b440b589721382058d43519b5020605a8b130bd217b42378465181214e4275812d26f60ef41f3808115e234440c18dd6810310d457880811a26060c6ec40818102033423680b10f1a209424b412d962602b4232853909d617543368c090cca12142d78b13181250d4490817d1a2e344c0968d1c92432c4c60494351a9a355c6a8812d88da04b22eac539286a1b2428045af9a2205f46a545398bd24d62275cb1308ca30246bf80ad1afa11b4275412d89d216bc09644eb9afa19b45898c090cca12146bf94351b021b2427585011b0a13a409644eb8b5e3612237c0ad1626199433685eb077211bc243911088df02d458983b909d617a42f68921286a4e7c2ea8539086a11bc58945398d92140436586bf244219b433280ad090a14e46fc8dfb1716425c93e45399842381470484e90a72307a610c0cd26721e34412927d278216a470945d58d9214043368665015a12146c08d7d1afe360c27485a90baa30825e9cb130bd217b49cf49219b0a37fc1dc8e0d07d6033436586bf0d9248843368665015a121427585e90bda50d49cf8e171c3e16ec5c5878d104a125421a89209717033499449219c3e383470b85bb0baa2f4a275c3b90bd611a488884ea88df17a42f683bc877317a42f68405124102d60568b130cca19b42f58c2f077211bc04293cf090e4444275846f19e21b242f58b130cca19b40568085279e121c88885091b124fa496e8037016a17ac5899111286a105249dce1f1bfa13bc6b440b58cca19b405684870d92152c49d8c1f1856159c6aa8e1f1c1235a4438879514da1e2c3a78ded171602d4672c381022911be589846f08cb11949bd4c7d822a1b242f591110a1246548c98c7c88df02b458986650cda17ac6048487222211bc275cce51c1a11b46ff446f962650d42f591110d9214040d28415184d04b658994350aaa3084627812c882b11bc20a412d8cde1b2c615812d06ba0d441a38b8a88df11bc27484eb1ac111be6fd84ef1acd04b62f485eb1846309461586770db61cb444e91a70bea189431391d302590ee661780ad1626199433686c90bd6368c69b83b9090e) (ReplayFast.packedGroup 6 0x14fa185cf172a223e2a182c35f02c64e42180c6e924bd0bfe35289bc85df38f478781771dfd0ad60fe83a9051b246c119892683fb241c119890e81f30dc40fe409f813e071428f85d8813f004418590e1286619c422584b521ad0046008809f12a601e2008c09f00f2004435293c527920a3418080f9056a0c1429a82ff07be44741778949131e163c4c142ef85de25cc2cb893c860b04dc15a821b0d4a07140da81b1060a05ca199c3df0a110c1628f821b026e004401a80370e4e44741ef85eb25d608f436182c728f60c148b285550afe0dec1c682b3054619d44de837b069e1b941c8833306be044c30a893487230734469434f839a23ea199c033013a0d7c08994d0860b0494330860b0c9103e604f8079051a086c9e293c90182436c18280f902e50c1614680c121b60c0404f807904364f149e4830486331d1c71f430581821a9c25a935702e50c06146809f00f2086c9e293c906020304a4990db064614d4aab81728603027c03c828d0d4a0c04a228979137a16744a04301856a0c8c29a42ff8e2e0492177c5910b3a24fa15ac1370a0654f436692ea851b027c03c80110d4a4f149e482b504660a34177842d076a4fcc4de81cd13690bbe4b286a5137a003c008859f03d10a36352828d05de260c4ac859f12790bbe177859b0b322522177c2ef12e10a3611986a505fe25c4146896c85ff1a944de82330b362604146c28d002200d401b83b50cc254ac30386e90c8d0ad604f80790d4a26f415a89650b3625e2177c59d12710ad604f8079056a00441f0947912ca1a9404f8079137a167c4a042b5802204943509083042e511c23e80c121ae0aa41919420851b4fcc0e6423d83d60b644464239857652d2119c6ed248d08b61bb81fc841307ac16c955083fb093c34593aa813f0114020804305520e2c0da400581a2099ca0b87b30f5e20043c083af000a027a0a7c0e1029d078e2d781ba83970ff41c9416582ce0ba472d414f87fe11ec257414d852e0ad2091d113257a0862085d31703d64f0a07cd0af026e555c060911881ef1c1408540f58b3a5672058c65f0d7e1ccc65540a58cbe1afc399805281074d4c1f481b680a71eb441e8c5880a31b24336854a809f387c3a38dec800f014c04080cf019202c400393a119ee048c1198d1f1a0a014468883910c1e013c67d808319fa03d405283cb07464e3a052c0511a2213bc68e408381020144688839110aa33e468e84ef076221c2027c0cf000e02c49d081231a3e032467b82331a0a0144688860f0106010446a804e810702042f485eb006a020c4c9404f800e033c05880c919ee08cc68293a10246347c0288d110c1e19bc36585eb19fa013c685834d17820ccc68740838be6340a027c04f006603dc00380cf0162032467b82331a0a4e840918d1f00a2344430780810472340c2f986650cde1b2c2f485eb1a1e44545e080bd0e9e339454a404f819e001c024ccfd02ea33e2003c0b101ae001c2048b19008208cc6ec8dc50092013c2f785e9263a36c49b58d4d05de0984a06404f81ae001c0588409163237640bc8d7e8093035c00380b1081208cc6e280410062020c89a80f116321eac0278d63009237a2027c03119e203dc6a14049809e0c4422940078bde02c42f4931d0192020409180491a6234942f980a501f20534022886d061e11946978d2b0372020469180071a424dac0d6414d8192012407c8d2f014a34ac04080b1024634c42f785e9263a34942f985eb0d7e349c307814d0e3233620a6c1230e1e34c207cc0c90092029469580810162048c69885ef0bd24c7469285f3006203142f5840b01f2349c307899522ed03e60229176814b02c4062804715060ffc05280c90162012404081231a6217bc2f4931d1a4a17cc1ff84fd1a5e020407c84d5028e348207cc5e918d5029601886c922ee140a024c04900a311ec0f1404981620124a04808100824dac3648cf10062020c89a80f10466048c2f785e9263a17ac284805126da02940c68d331aae34e469d8d4b0be6183c2778c8e814b03e46b440518162020c06280c305765032024c0410062020c89a80b10466048c2f785e9263a012406286cb00a205340618293069e05940f180a501e2020433686c90bd6356c6ae8d5f1ac208f444c81cb072211dc5e08551029e1eda0f1c5eb0bda4fd2052c083016200c407b80a51a8505960588083018a053406181231be21a944d88e22829b01040188083226a03c405881230bde17a498e866508d211ec0a681650e9e26c46f841658bde02c42f4931d08d211ec0b282330102199433786cb0bd635cc6b88d7d0792072c307880f0e9e44546bd8bc10f7a04541c0847682cb03042f780b10bd24c740918083008200c489a80f108d211ec0a686cb0d7e1b2491081b90cca19bc3a781b1222a045409881650e8e379a0b2c0410062020c89a80f1016208cc2f785e9263a01240b287471b7d059604083910bd6183c1e48bc11016053c6d6838106fe296a0a7c081005e17a42f581cb0be61d840b28cae829b1b2c35f86c9244202c41198049010200bc33785e90bd6372c6db8d851bfe388c0e583910be6183c1e48caf10161d8488a81651771048e20681fc80a302c40418041006244d42f785e9263a03c444c8123018a0144061846908f61b24365811f021203c405880c5029a4e3c0f18414829b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44ca5e400f801e254a033c57b2b15019619181cc801f07340f081cd0016236434c8383001e1c040338895114643943a4809b25960192033c57925f6233c18089970cee488c032c32911ed0046019803503d60d9c863400f92f2004400782c911ed003e00888f70abe12ec3a987010dba1c74007928d011e233c18089970bc219dc844400f861e1c0438e889b254e4a2c2ce859b0016003c4a089652a9e268a008c6dd0652004433f806503be0d6c2af897e80cb019c1b3806480cf07ac0198035218e01963a98924802307ac0198035011e077c00890c7123d00461b983671179002e17f895301f21b7400581eb25020e4c00882b506e2247a005c00b0023233c04f8031006a093c34683948017043400582ff11ee0044380806506462412032c2ff01f2254c2af928d112a20fc8dd82ff0dfa1bfc04f8409131625944d192ab1281004607c88f706c2027c21a810d12a60bfc38e806700ca01a40358979045a12ec2af85e107c20794946889b112a1f741d8883f07fa0b2c484891f002254e4987409f88de254c07c809f087a24c4225835108a608e4437884305fe0ad438084bb0e3a07f445b847785920ec2237c95301f2027c21e893106ca112e2af86dd0cfa445c437443d821a25e204fc06900ce0194035810d01f21cac00582ff12f216742cd894112ca162404f440981f21d5417f410d88a604344a983c7822623da1b8c57906b50ad600581e186462422086c10d03c203e44a9800b064615e407c867f12a61b7417f835b1211078607c8953006200d4467824f04720dcc1ca86750d1a0ad44b281fd126223dc2bc84b903c10ad601a80f90e5600c412783950d1a198415d800b098a152c2a9858b265e06ac9b0410d821a233c11c8369123d07f600583c70dd2265a086c1fd056a0794086822d8016265c49886e90811043607c80330062043404e8e4883fb00cc01a82ff1e3e1d1c79240f9936a11f40fe833101f2254c940837106d6002c37387350d1208b447b90b312a508b6019803511ce42ec46041fd92a6002c17f871d03fa0a3449385e10dc208b419488bd11c6079422589010e020b241af811321660bdc48a87d9001a1dec25d891883fb26d421e822d03fa112c45c41fd887a002c1948953089607f446f86e1022642cc1828903001a2412225c323001510f617f837f087a11bc467895308fa1b842f0845305fe1c040198035049211dc47d835303ca419c22584d11e3911de2298953001600d401b86e70e6a1a2447b893106a607941d5900288df11bc23b847d936a08cc4cb447786a20bfca0987f305a21c044a9871d0bc21b8443e84bb136a254c005832912f2003447b90b3126111be17f837f087a233a235c4bb04e5114e194800a8897234c47d94132aea427a21ec953001600cc0188035006e093c116823905760c044ce8373051623ec089868d126a0eac7a44409806a00dc342860a87fb1b9438e870105921dec26882f6860300d401b830086b70dfc1ad85f687c34a3442c909e87971b8421e43c7806a00dc4cb860b0d0e233a15ac91f250223da10dc48d2141002e00581cd05fd002e00583c7043608b4468421b878e002c10d822d1186230415a88b706ea102215ac22d11861a2417f86f50e3a0ad412c836b22c10ad600688c72a8622f2005c00b136908263809066801b1a2401880370569002e119821b05fe1c740188037001625444cd892d0dea1a2400688f304120dac48d954312ea0ad6213858108cd082610d800b046624b485e823307fa266a006c3752502082415a400b8796002c00683e107fa42f44738409a502082448483a9123d0f86494878911d500360058033006a55ec08989528017002c1ba81e511ed002e1ba88f706d60f2c48f83510daa19ec17f81df0596002c49489030226216cac28625024a24ba005c36b06a21b5417f8031001a002c01a80370d1210241f0845308ce112c2138197030205cc72c44538b061f22225c031001a002c01a803708ce39fc213817d02e63e4a1f0c033006200d418293911c720f844a544098daa0bfc37a871d006600c401a81132a864e4471c81851e4616044bc43cb806600c401a895512661b843c488f903ca0f2c1a8836b124a044c18293911c7225fc1f0c1850b023c8a1e5c78911f20d7c4aa8033006a42e210dc2ff078e086c4a983cb075608b41f088d1121a10249408375124a0dfc1ac80372085102685988f887c3086c484895307520f84940891e87c3086c0338069065d0f2e1e38953043608cc033806913360ad4940832e81f3247c07c88ce8437254c034806700ca01ac00883cb07c210244bc857705fe1bd4034806700ca01ac00882330e3a21bc4218809089623ccaa18113123652f410d895e889701a4033806500d600444378843101221148d386d7075619e43f585f5255a1894089812511e91026119899b11f225fc37083ab097621bc2ae884310124bda1e5c4090aee0f2a204c2330afe0f841fe899b11f242cc1a288d087fb1f2417f43cb87960f861ba8208879708cc1168031006e0f2c45b85d711e50f2e019803707960eac43b43cb806600c4466809d0226391a1e4c3ab03ca40421e3c9c30f820bfa1dec59b23950ee612c821728650ec62f0918c875f079489443a384d23ffa1c9c6750cee54ac4cb43919e2a39cc0be8f8886e30da411c434fa6ca) (ReplayFast.packedGroup 6 0x2eec0f290a30646194c9678b288ee71b442d283370a6e1dcc03594bb07491dce2c8855507e913ae1a883f582c622b43fb83390d76206a19bc19d0eaa31ca0cec4eb115a169429b8337033a161c2c88757011e1694427873d0c0217ac29b87230e5e1cc43b882ed06d60ddc2c280fb13f643f4089877304ae0a340ff83f517751dce427873d0c02299c34c87490e021bfc594821517451dc61b58375158906760b1819c866f23243ab808f033a12ec2aa87f70a6e1e6c3b982730d6a1c0445f8351066e09241bb87708f3716942c3477382c62e320cec5a50a6e161c275859109761554651879b104e1dcc1b5819c9193169429b914c833b22ec456884f17821d5c0ce808f14ce1a643a48701117f0c8c594419d811e0d442aa837506ee2b1414692d50226067245dc755178913ae29b85a50b0e169486884ea916b299c5c68b2922a62e8a21ec43d16a5213e34891b48ee716442aa84bb115a1fdc40d8351109e194c19f82cb0eaa1d5c3b9808f06522c523b9c7570b2242c4275808f0d120ca4586877315a9213e2aa84bb0b2222b43fb881b06a2169429b87490d6a0cfc124858721621644275868b0d1228e43b98a0890370d3c19d86b52621205e3ec86788ecf072c9dd952d0a011c461b590bc885f53aca5c43db8e9a164467483db0b22163c62443db8b22163464f82158d3e540442783db026e085421788970a111b5636a87670e2106f60e081bd00f11f0e05480ab00364b823cec029005a00bc0158f231c72117c79045c789fa1b9447941c380d600b401785c71226238445d86e503861f0a2e3c06b005a00bc015881b0dca0b2c0e182f70fc220bc17c88170f3a00a4017802b034622d446485c7117d22d601580290f3a068c016802f0f861724495481b805200b4017802b11ca22d447787c30492202485182f90f8e1e7c40d81a30b8f171c21f48f3897253c2426c89b0f91070e016802b109906fe0df81c300f123ae0e28d970bba239e2528484838f1ba428f87190c7618f419688e7008e071c40748e78a3e50446cb8238838f071c90948018706200213ac2f7238209d2426c8090fba53ec35d82f68017002c42648578016215a471c00b14d9237e00591f08867002c219452180161482309c00b0c250e3e005838e9117002c44541d18016074246cc00b2a652356005933a85cb002c17248d38016439a385c00b0e1523460059484919f002c99f48cd80164352463c00b27fd230e00590449183002c9b648bd80164dba45cc00b213922de00592b0914b002c99048998016459a44bc00b23b121fe00591f2838f002c0e348778016476a436c00b210921ae005919690c7002c5f1485b8016451a42cc00b226d20f60059134903f002c4524811801643da407c00b21e12036005908e804f002c0134079801601e2405c6990f05200610387c084d309a41328e268fd709a41328e7c8fbf297c1c1838116551f2636d91568e4b1c9436747c197de218c18147bd8bc21b8c164887a8f6f06fc8e447b3899613141f247af8016102c8b6441d886a10723d6c71b296d1eae38f913a829b032c0a6435b8cfe0d6a07cc24901f100d616580348f1b0734639478b8b323f421abc3572455151637f854484db09b45a347838dfe4b923b9c5570ee51e0636e91be8bab19ec2ea44fd8ada13f2363c6c702150d4e394925884e30d4c13842e38bde0b8a3bec6990ef918be211862e8ec31b84956454d86fa153233cc6e510fd15761a9855c8bf319e42fc46f3898e5552356c1eb24a90c360f5830c8cb707ac379420d857a083415446498dc253ca315c1eb28ad18a638d90888c0f1c7c95345f78aca4bd22fac71b0c55175e37187de8b7707ac3c145af8dca4c022aec6e32721154636c88108a9f1584a6f45398af248da28bcb1b0ff6291cabd8ce089fb1b9498644eb8eae1cd4373808e89c70f6424a44dd8ad20eac836446d9efe11b47c044d58b763fa2268c86f14fa458a24ac00b05ca4522242c00b215911f600593d285ff0fb401f80d70b8e0bfc8d1446f88724eda037c07100de191a229c00b0e32090c926444b81821a9c90b443d80161a9c1ed862327ae10bc109914723b204cc28444098da61b7c44b43fda6824f421f0c3f107f241aa085c15102150f1e14c8297203d0e567788ee9052a3bd21c9c2bb257a0aa4871940486e3058c19e436185924aea1a2c01f004605ca001c0e100050c16346825501420a2a180c00b0d9a07ccaaa802685ff00b497f42f989c61ab426e42b5801645da146c6a127e6522c11890608473002c02191a084674c2ca48838c845b38ac0c48ec883fb0a6c7d641e19dc60a5c7db40379de640e414d901a806b1b7c1ab881e806713042a140318dce4b12007c1130ada145c7b0400b8e9a002c4de400d8e3e196a005c00f136a002c38e88cf0d160de4429837700d60d149d588f70dea094c3e48953123e15fcaa18978801708cc4cb8953001600cc01a86e112621e2400688f7078e25e4abd830506d6247a008c5612375002e0058247046600441c0899706b20274018803701f223dc1ba82f912a503e61ac81e515ea1e42008c09d001e004407c88f7006200d40f290b322520dac48b40f9846600cc0188951051a23cc089836b01f1043608980f986be38f2008c011123d002e00588d8813f3cbc74581891f7101ae37392de80d3)) (q (ReplayFast.packedGroup 6 0x2376196832b090a23569e493c502e64d0a464d0b100d60ca445fc32b0401068e1ac81a2916b22d445f83c516a20dfc64648bf967e0dfc61d48b596be0dfc665488790ba31d41bf8b9690bb2c845a489e704e22aba40dc135178d2036a9f87188ff7198c32e88dc8bf327241c189e28bef17dc2fc47ed8fda2edc5b1837d15251fb63f68a6307062c923f6c38106fe295a3e3c7c7209e16e47e447c78b6a172c7e7479f843e204431b93710c390af61b58b84846308c410082bd055513ae0b78584897b0dfc1be84bc81d301ac07488a7214a13ac3c88a0889d71e7c16484eb06462c7a275c4eb16711e7e0358a0901d22e141b590b11806228c1af90cc8def1b9c34186330646450a189c701062503a607486f7223e30323a2c58d09820d3a305c1d30c1503a625f80e90f221fcc3ee867917c103a625f82ed0dce03a45c2836b0e6a198c04d8be106be044c3f644eb8dce1d12074cb8506d613ac5fa8b850dce1cd43319103167203a45f047798b0a1cda275c4bf05da01ac5c0836b21622fec0f284eb05ce07fc1af90008ee705bc46a46f78dee2ff237dc163174d1bde5ea86f70d2e165c3a4870106462ce237bc74d1819168631992e2897f01ac50444bd94161a944e544218b7216c47eb42cd8ef6205a011c023004a0baa131d3c5279205ca0eed05920d217cc80641a384921a0400640978d221bf42f1872105961e4437281130fea1fcc3fb916b10ca1f7443e879f115e541417b81dd097a12fc25c884f0b4216e42cb82cd0346025c21082628b431a442f1872b194e1d748f688b117f6212c47885a08dab2aec1648b208d2b2cbc1648ac88bf327bc1be89d08bef0e041bf89c681d71b9407545d5a68e3cea219c24b07020cea218c43108650c1e11d83068a2f0d7c50041358cce517409a8b1687b70ba40b3834886c31a54aa4413586d642c409a42f59e22063c71f413585ea04d403587730cce0d84518836b18c21b9c8f190b317f10d861ed82f50cce04d40358a2103ca0dac37391e317ca0bb49a7808706c10f6e1b581350dce1cd4331873723c601ac17687730cce16149a7834b03fe05642fb8a4285eb199c66f4135a35a1dcc3338cbd0ef2199c09a82c905ea338437d866706d60d7c1768c6d02260fbc9ba8d4086c307fc89442f58ef2079437185e1026a0b2438f82ed0cce203425d83610aa21f643fe82f486c31de440686670e3e04d425d8361105a12ec0f286e30bc20b2438f82ed0cce1fec1af82f70baa1f64312883f0ef654a438387051896327c96c8cec86c3199c38894770bc215443ec835f06c104d63bc866707b6130425d8c6d03ca145c5a7813518ad0f6e1ed880c8a2f0bb4333836b0e222f945a7910306be027412e808703fe39ea1edc7790bf2199c1b583db16d2145c38890b31675145e5b481e516ea1b942aa82ed022a1c8c5b195a90daa2db428b8b3b0d120d7c0758b43084643f41a9825d2a9e07fc29590088a2f0eac8f7926a87b71de41b586670bf24bf4881825d05da07fc0ac85f70f8e20b437285551322145cad486d507b614fc42188090ffa137a36ac67b03ca1bdc31386d48f8f0bb467095a913220d7c0898f41026a14aa2fbc2ed0cce0dac3888991217630141af8113013a17da2fcc7790cce337c40d87c702b207941b586670e7231d434485f91819206e3b9866719791f1e1b590c08ee70dac3e3877305da199c8f087370e72214c3618663281e2be463a8a43076a30323e3c7c7101b199c63a47c78f8e199c8f58cde8fdb2be47a247c78b02199c6068773022616042bf836b0f8e1a2c03587ed0d864bb23f6c3ab0aaa20340ed926b10ba20bc17c95a9011d1f1e3b990b30ef3199c521477385aa199c58b473f8afe1ed21dac09d022615dc723407580ea499201ac37d006908461da867110b60844a19425785960ec210bc21704ad1cf612893ee8d6b294c1bf83831495194e06c849c8c2f156ca16436d86da42aa2abc5e90dd21b3a275c6e7215113461b3861687a3134491e918685cb1a1ca0a42b1862213da12dc42d215e50244bb42578d3e188c1eb80c10562096c12b82e5004e04c497543b987024c1218ac4170aca14f210ac315023e140a074c701033a1db42c8871d0aae12ec29e86510caa1d2407488a6833b16442d2873d0fee1fb4456884f0eae1d54300808f042a1d244db86530d1e1a640ce8aa1188e0f445e2825925020ee458a8b71059210f6196832b0626080c311861f05620aac06f880e87a30c8c19f8b70866f0c8c5b8419d915a16440ce8757011e1b9c39b8351284a1a24345921f0f8e1ed41b58337158a206c5c243378b2206743ab808f0dce1cdc2ad84ea842b164445687570eaa023c2d2884f0e7a18040ce87f70d6a1c0437f8337042a1b9c39b843d06d622fa10acb71042a327219bc71d033a1d543ab808f0d621c0439f833706460f4221ec35102c60ce21e8cb7116822974a12841b10a619d44f682470ef10cde2c888ad0e7e1bfc38087570eaa023c2d2884f0e7a18040ce87c70fee0cdc1e88b7116821b9c90f94250836214c3da873716ca1a244f68ab306a20dac59c90b510350f463ab8323011d0cde3509501052611a421e83b922a622d464e8853066e289219fc2d102c60cfa19bc16307a1067619b86d10dce06743b988c90d12221c5cb48c98b4a14dc2c2481b93f6) (ReplayFast.packedGroup 6 0x1b9c8f188730f7e410a35ac6b50ecb0ca403589dc8d6b0ca457f82bf0dce1cd4331834b0a9e0ca405e806b15da2b1412483a529d9153e19486e723c62b5439186e721621cd432f832901f601ac45f86b5057e02f433191e30eca28141a589f106aa153c40b476586be1d04a448bde8e830d7c0f2957b1f224d240ba930b1f4d1ad615f8329017a1b9c39a86632162478c0358ad117e6281ca1b8b7f17b6120c57c888e83a7074c0ff45d580961b3c2e5d23b02e51466451874889b30ca405e86e723c601ac07489d48927130425d8a18888f06540c78f1887cf069c1c643d1894e129403c43a38cc219740208047091509ae37086e5161d099680583a304ca09ac74943a387463a021dfd0491ea10afe37391e300d6516419490f5017a0afc17ac2f51cda3f140ca8f1085eb17540c582f4857f07143bc42338b96172483c40bd865202f2086c76f10bd02f637387350cba1d3c05e8b1700d642c437387350cba1d3c8f180bd18ea4dd411982bf1472301404e810c857f01ac37387350cba1d3c8f180bd18ea4dd446482bf217612fa15fca43216631d205ec6e70e6a198c39b91e3017a1614a878323057e0bfe562837f15650afe37387350cc61cdc8f180bd0b0a543c19188c900d608cc858921106fe0f9c5dd428f9d463d140c48fce817b071405e41cb93ce0dfc4fa40bd864602f415986e70e6a19743a786630cc242c48f1806b06560cb40e5828f088e0bfc1af8aaf157623b45798383269e0d1c1a582bf14990bfe4f389f5144223141c1934f068e1d941a5428f83960c8c37387370afe1cd432e874f0cc6155485891e300d60a3c17f8a3906be2b4a17fc6e10bc20bfc38f84bb07a2275456b83590e821d1c1df43d186aa0d7c4f889e514160d2c16487410e8e05643d5953085ff281c1af8ad0851f072c37387370afe4dd48f1806b04661cd432e874f0cea42c414783ab05fe136409a874710e60f4424989d889b313644ec8359157d136626c886f29ae1d1c56444d98756211442188191012539c0ca876085ff0a3c1d581cb0dce4dd48f1806b046642c443981131c82063c789428f839642c403584ec83970c8c37387370afe4dd446491e300d608cc39a865d0e9e198c858828f15da0bfc51c8b0f15622b4c57e871d0e821d1c1bf809d097621bc5618e3d1a12072c421834709b24a4217fc6e70e6e478c39a865d0e9e0c8c1478aed0afe198c2aa85e10dc20bfc56b8aad15a21c743a0874706fe12ec1dfcab9068e0d2c163815910261db495c42ff80d61b9c8f18233051e2bb49ba88c921620eac0e588731f8d072e73d8e3d1cd63a640a08869039654b41df8ea51d363a7c20282ff1d390a3e19186e70e6e15fc9ba80bd056623248f1806b04661cd432e874f0cc619842aa90b1051e1b8c28c82c90f3e3c3c78e94d105e607943ec883f0d6a288450d8a0502ee1d1c8b946b58dc60bcc3f0882f0bc21fac50586b5140d1fae3b08a2a8f3f08cc9ba851902260acc11984470f3e07947d381891cf51e7e196832b0466288446289f523660e0c9a783470ecb273415fc6cd05d205ac15f8873004e218c1ce880f0e31146628c811316660ebc4f345199e3a07944f789e713d627943a3876122f621ba147c32326ea1b9c8f1806b046642c451c851916922cdc04e828e8a3301ac8588a390dce1cdc2bf9375017a0acc8f187350cba1d3c16485191a82534404e8c0517be2fcc35ac74107dd14660898c6a89db28e41af8b0c897b12f44f244eb980a0dfc59b4447866231d41bf885c87cf27ec56283af170909a65328383164d08e635a8aaa81e701c403b82c4817b1b9c8f18737071a02f481985d1088e460c24440bd8dce1cd432e838d064603cc0d3936123c6071405e874f0e6e206c275813e81e702f446486e723c601ac39a90b10cc60d2c119865d0e9e27ec0798ac917120ebc5df40f3871a0714331834b06461d1c09f88e501e6402c3f5903c827f299c1c18b2881e74ba45d940bd871a071403583a50dce1cd40799361071a030432e866305561fec3bc80bd0cc2069c40f82132122154c26583e52162478c25693950646232403582330e9e04fc11c8e9d1e7e05f47cb42398dce478c03582330b6a3a8c7ce817d1e8904fe45a92f3200903ce3738331064623248f1806b04661cd432e874f0fda23bc0798269091208e409f88e0847301ac37387350cba1d3c19188ef0bee23248f1823307ce08e2244d03309690f9e37391e300d608cc46487350cba1d3c19185b511c109a647783310fda17dc20588e1027e16d411cd00704ce3a7209fc5b5205d03ce37387350cba1d3c1918779065a0cac1c688c923c601ac1198661216208e4038879f01e61b9c39a865d0e9e0cc419187ed047201c403588ef1192478c1199107088e23842d885b5209903ce1f388ef272a122407981a70aa503ce19887ed0bee09a47fe8e891efa40548188f2d1dd6221c01680c7007603cc09f8225062214343b24489834a154a11cc06b0dce1cd432e874f064623bc2fb838d272a0cb419588c923c608cc8588709077e0704242879f0472011c24484ed008209a2276d02d1efa40548188f2d205640d4276860f0a3123ce1bf8a548ef31b9c8f1877891e340cc664426984d20a6452e8f7704ce3942477c3590bed09a61348ee504ce38b2472c0c126c123862fb83592015))) (q (q (ReplayFast.packedGroup 6 0x25e07d809700620dd456a8097038e03ec05a803106ea01ac37386810ad2082443981c3075607e488f8771162e0274137843f25f22bfc85594590b6a3ada137c81521ca120a0fcc5a5095a0eac04087230ee22b8404e8721049212442ba8eb309ba1a3c05487311009070e04b803106ea2c3204bc20904de071c07d80b500620d442b681f9012e2fd48598cb0812f00c41a880fb04de0b2c05a820900d6025c60190cd0e9a4394606958d0646484204bc6e700620d4413781c701f615b405a820903f209242d2837506d6070c390806b0e1242cc3a68cdf057a0db4191860124220dfc04b42bd8d0216942568c3d0b2e124486c8697082611fa137c209016a00c41b5826f01f60af4018426fa1662eea104c1c70b4a03ec018837506d601ac05ec6e70179071e07d803106ea0dac03586e704de071c56089f9017b17a4341921f0c0602f42c241c780620dd41b58ac50a3e00c41c481c70e6217620e3c32300620daca12855505c6147c0188389076e0dac5d586e700620d448d48625016a175c07d874d06d6071c5df82e90dee2f020e3c03106a21b9c28f80b501f60c8c8d48625071216bc3ec883f0bae044c578836b00d6082400885dd283a0c6404e8b83038e2de2137c0fb016a00c41b583510dce09bc19191a90a3e0e243a683b705e6177420682cb049219e43ec90e5067a05641dfc1b301c223721dbc57f0bb10bce124803106ea0dac1a8943f05e62c5c57f82ff29d90bce4748ad715a22ab41bf84bb0e0209cc4758aca84df03ec05a803106ea0dac1a8806b0dce2c1c5fe90b30aee33140fc85e90d06180c65480bd911a0c8c05e40fb80620dd41b583510dce4fe48f68689284a155407d8ca9160e07e45d94237808a08dc03c40fb8dce00c41ba8689284a15548f680b506d60d4407d832315fe2b1455981630492217c3fb874d0eda09bc58b40fb8d12509407d82f3076e1b9c8f680b5064619e45ac87d921ca56321dbc03106d61b9c8f68baa85e7155405a803106d60d440fc859106460824171c2c9165108260fc84bb02261b9417182f30c4a1f642eb883f0a7a19541f787010dfa14ec59340fb81f60822174c5e306460fbc3828b2e85c7044c37286e70e32142cab542098e9a206a07dc689284a155437391ed00620d440fc874d197902d6018835100d61b9c3b282e3041202d437388730eca12fc089806b14720b8c19189ed01f60dfc3a68a4281f700c41ba87230dce0eac04080fb1e910b8e018836b0ef108268f68689284a155410440b580620dac03580b513f50afe9378b86842b0b2407b40b58dce02d48f6921f0aaa00c43b2806b06a2082651581f9859612ec0b19383102d02d625f86830c0617a4018837506d601ac3738723016a07e4262888d017a0b8cac3951283f31d94035832313d6535c0b8c83f102d02d6341860300620dd41b5806b0dce1c8c18780bd0aae490c05a90c2817b008c0fc83b70c1502d61878765059600c41ba921f06a201ac1c4932b016a1614262874d14860dfc38085af0fb21f9410a40b58dee1d9416587210d06180c90f86e500620d44035857f0e9a02d45188a3d0b5e12ec2f1870524dd02d6165837f016a1fcc93a81590bba071c25780e1036502d63ee85ae806301ac194803113ba02d4018806b143902d60b8806b0062082405e80b504b70b2419189ec817b1b9c39b82bf0afe00c426c806b216228e438e8721026a096a05ac20902261b9c39b82bf0afe00c426c806b216228e41d586e30bc2155405e8a250dfe02d205ec20902261b9c39b82bf0afe00c426c806b216228e41d5817106521cd432f91e30e4604d412d83550179096e4fb8a01245e447c4f9420982261b9c39b82bf0afe00c426c806b216228e41d583290e6a198432f91e30e4621cc07d8f3d06aa452c4fd417180d600c43738737057e15fc51940bd90e603ec79e4031817a0afc174817100621b9c39b857f23c603a407c879e80631b9c19491e315aa05c417486e70e6e0afc2bf8329017a1cd433a86610cba42c48f1806b158a0efc57683a5013a0eac3b5803105e208242ca859715ee2b84848876704b63a62104c48d0dc209242f08a9915c2213c300832306da2acc57b84b90411123645390a5090756341918ab2877f2c1c8598c6482e31b9c15f8329017a1cd433191e300d62be4198809b02e202a41df42e9865242c458686e70e6a0ba4331832915f202f4858806b09da522463542e9865202f48588b0d177631ac3c887f30fba19e215fc48d216232c424986b5091a153c15f8329017a1b9c39a86632162478c03580f91756120c1a681ff05d2046c3a04493891a01ac51540b5897253c405a448d857e1b9c39a8663069612342a786b509261dbc3cfd0b3172d1dbe246849321622eea249c0bd0d6a1e443fb876d0a9e42c407c94d718d5123637387370aaa02f435a854f082e1dbc3bc848d07eb058c1aa945b07e9123635a854f057e42c437391e300d6166c24683231472279c4f483ab0ece058c1aa8f94891b166c2ce86e723c61cdc38085850d6a01ac858854f0dce1cd433a865d0e6e15541658a390dc6178420b871f091a147c24982cd143112360e28a390e3217741958625081a12343218a272a020eac4758a0c8ef301ac4fd476f80d61b9c39a865d0ede1d3c500476f8062153c03590b1147228841d58329017a) (ReplayFast.packedGroup 6 0x3d1c5c3401d82c61512004c0090241006e048803106ea0d4403586e70646006c2aa8731003a1c843a681b705a202ec00f8b1713ba2bdc1bf87010492504c25c92a10fea1fcc8b58aff0f8a463c457857f23da0c4c5838ad50a1a165485186490772213c03d40bb803a01ac018835106ea0244191801b0aaa1d340db82d118a6287463a824928260dfc074916b18ba22bc2bf80bb18ca18042ca884e803f1b9416887210cf21f643f087e321ca20bc0e584b90e0e070c35e801f0afe195ca0983711979072e5129413193d070e87286e505a212e438384fd003e504c66841b78aaa2dcc5a589ed16a62acc33c824905961f84074882f16b213f42bf8b608257273c4f6854d1475007e39090e50ef6178432b85e31472448400f8a3c81d3058c19e916f10f103767808f870312397205dc03106ea01ac048832300361cc400f801d0dce15fc8f681c301d1007e373801e803b00c41b5801d172d007e31985a12466430c34f9230803b00c4578832301220dd41b5801d0d4a1d3c3a5926d0d1e1a8c56286e51782044c5948ba324f2299c94a8b8d040e12e41e28d3d27790076018837506d62b1400f8435003a0c8c048803106ea0dac1a886e501761c745dd8b29174649e437b8701097216bc9638bc08177007c21a801d00360c8c048803106ea0dac1a88ba90d2a2efc2d786f70fc22f0441782e909fa2ebc2bf8bb6816b166c437401f80620dac1ba809106462b141a88b29174649e45c285af27f21f845d9882f09f90076018837506d62b14018835106d60dd404883230dc21784594881b174649e4380871d0972261a00dc01b00621b9c399865d0e9e0cac1ba806b243e08043448af106460dac00f801d06da02d425e84eb012e0af456b40b595722e0c4f8809782260794791401d803e006c90f86e70e661a2400e93bb096e00c432e874f06560dd4035820115e20e1c191809106d60d4405d81b701ba02d404b81ca81bb037451c826902562b0a0dbcc7514022b241e48bbe8177007c90f86e70e661a2400e93bb096e00c432e874f06560dd4035820115e20c8c04880bb18ea06dc1d582f1202106de13582e30e422c3c64a8b690226205c3838d530ef502ee00f801b243e1b9c3998689003a4eec25b80310cba1d3c578838706460dd4035837f070202ec06e8a3915622964095c3b5260e4d8206ec3ab0e8e41ba05dc37f0e420244018837506d60d4403580b503962d1455785e10dfe1b8c1659576816b00c41b58c7522fa2e5204bc71d0bc21b5455d8b91219a1b8c37f877a803f0c8c37387330d1219743a7801b00620dac00f8577167230341bf8b84803f06dc018401b806201ac57886e70e661a2400e838901223ab4a2c80a9003e006c22084ce80473f647a781751f3d007601886e70e6619741ba806b0d12197c578838906460cb4048836b0e46025c38b86cf003a02a4011852d0802187405a4023806201ac37387330d120dac1ba83230e46197c04b86cf003a02a40118af10e2e0e241c3832d0122149c05d80b59d5a00c403586e70e661a241b5837506461c8c32f86cf003a02a405a401d803a07e205dc65d0c3e18740eb881107ba3fdc05d9360816b1c8c37387330cbe025c36780310cba1d3c3448663070e0c8c195836b016a0aac06e8b8504de0efc53740dd80d600c41b583230dce1ccc32e874f01ba1a2490f952d15e20dd409582090aee0ed418c420980621b9c399865d0e9e0c8c0dbc36b069d04ae11c83b5172d03762fb8208816b075c10e409780621b9c39986890cbe2bc41c48323012201ac3918097016a3ab49839459035902d6048832b065a0c8c018838707121b9c399921f25de1c8c32f86cf06d60dd4011812b012e19743a7866307de02d4321840d036e0aac0eb8418816b00c41b5837501220cac19683230dce1ccc97787230cbe025c36786610c6e152c05a80dc87df1c8c37387330cbe1b3c331865d0fda0aac0eb821d05d618dc02580dc825719742ef840d241e540423e83d101c20f749b0812a877f0c8c1bf8b3886db00c41b58c7516f60dfc599434f98ea2e5c1bf8b4a86330c641d58b0f06fe2ac218ccf5505fe1ff2074c03106ea03a456641b780621b9c399865d0e9e1a241c4832306d60e142b6857118ea06dc5bd42f382f605d47b342e385960b4455b42bd86fe2ab213ec077096909be1be8381167508262fc8a00838f05f40bb8f1081f7037c03c40b58096172a04bc32d0201024607d874d012e00c41b583510dce1c8c05a83232352147c0e283b70bb2177419583870e6210341df88dd02b209f4070804b036a02440b9811f003a444c63a82a9036e2d2c05ec2d10e021fa493a40b581f61d3405a8435012e00c41ba836b00d60c8c05e8c75038728745768b4b18d60dfc07c40b5812e02d45f08323038e070c07d82cb0d1250942aa86e723da025c018836b06a201ac62e8163041230642ce86fb083621241fa916b24a6072a104c4230d4e435c9eb862f093e011c24241b7870223ca06ed343036e06c406e807883f3006c17541c78386025c07d82cb0d1250942aa86e723da4fe4018835118ba058c53d8c6307021df41a741c3812e070c88f8c7483874fe404b81c30e9a31a20e1c0fb05961b9c8f6809700620d44035874d1442318460e824902c650a499e40fb812e00c41b58b96816b025c018837515d9)) (q (ReplayFast.packedGroup 6 0x195e02080470741192625d957e8c87058c21744bf84ce3ee21d3c6770a9d0d6e5f488a685ef1d3417b42f9a14e0ee217bc50b05ee0be41d3835b0e52042c9688369251e0d9c394801b0b160d4436e85790e5a226c4048755160e28cc5fe811321660ed426f8cc5015212dc25d8557011212fc654435b874e0bdc17c83bb06e60d6a1ddd31725a2006c2c585790eaa2c1c08983bb1ecd0e9e17b82f906520ce600d8c73199e15b4605858b0a464c5c58a811306723c5ca0086491eba42bc76c4339999e16e47b342f98036162c1a8850b16de33cc63a8c0d0dba19f4396889d1136225440c8809107e0be465e94d709762f1c26f83670ff90be66068c7519a21c9c857810b095a312486c92db074e1244521839f19be3d7493087fc85ef0d4428582f706721ca41b38369021618f4191875516c22c1c6328a330af24a3408982c9113620243ee82f9170e0e7c0ed864325e5193e16485ae8c7b0d9c00d8b1518e6044c667856d13721c2c31e435ba59a4b4436e85790eaa28cc1ad832316c10ce619482f706724b4417b8339255e0bdc19c8579259a0d4416583230eaa2d8408985af06fe153c3ec864f285d0ce61c483388c93333c639856d022618f62c38c5b1ecd0ce600d8c73162a044c5e282cb13720dec98b852306a20c8c24285af0c2a028c3ec8f111c7e43940bb833885ef006c1a8850b16de33cc63a86dd0c7a0d9c1b487fd162e290c946889b10121f7417c84df073e1aec17b81db05e2190e34292c88c7b2f1c1948c7500362dbc3fe8b170596006c67983510a161c5c38a85af0a9e1f8433b882f19be0be41cf94fc8c3b2eac1bf8b588c2b2f141bf8b708c172f141c08aa08c1326344e08755137117e630f83328bef16d47f345df803614d22ebc2f314e5172e00d84f989f2162a05dc0bb278d168600d858689f33f4c2c3435389f20d4a184c081073e0c2424984ac84f7059c13d42e385c61a520a6c2270299109621295668b1f147c91245758a82237a0fac63d03e910ae21586f28adf1b7c2b74569a3f212ba2a7c6df0c29152e39488c28a8b39bc729453b88521422299c63526a513b60da807f01fe009a275d24327aa142225ecccd04da20b2241c66d0cca121a1dfc7290682238c36742679cda099c7d442f385e6165c2c88a7085e72a2c2c78a7885570a5c74242018fbe08045e4837d16e908063ef8aa683230efc0c84193a8da064c2ce859b1851064e61a859f1905061e2f685eb0cda1994a6141798cba198c1554109840204240c38f1702f23c120c3c193030e3bf2084c2010212062c241420184023c3c0c98f42840304247e681751f35060610082f31f1a060478c42f385e6063478342019f423d9c0ba8ff2832f23046d241919c8606447ac417b840205ec25e8e57032e3bf225ec185030238da0fac1f505c90d2e864924f06950f7625e8ff283af2ed41aa8b0881ab0f747fa81d71e35031e06a80c689bb173425644bd9fc611c4770443f887e3eea13dc16b05ce009a0ccc4bd1fa904260cc819303023e12050c0a1021209ea26cc1d5043109ee346827b0ce50bbe36e87ac82f72224100817b032238d206ac0d505dd133e346810784a20a2a065c107019509fe13f94fe81cb039415a448d80c6017c299430b881612d2100c20106150f1e9cc8d4c872b0f1c1ca848d206d064e0c6819302f63bfa25ecea903123d2a110cf9904410f761ee8f6903123b0a0cdc19b097a06440c68e3a897f51ac1bd441388263c240c48e6687930f2476744bd9d22062479a44998cbe19b423044938cbe19b4233448d85364062084c6cb0d920422241c17f1f15103e038806d0a6101ce207864700e614c223fc5470b0d10fe74681891e61052e0a582e88403222478281771c8d070e0ab832e830708040e181832a6a3bf220cc35506c62cb2209c17502ee392a024c94d1a02267c02443c7878e0e521dfc189031a3ae20cdcfbf077e3c320c7c18f0826106471b819b1e2d063e21f818f0316064c723443fa95606340c88e3c8833066496b8e74882739ac96b8f0e87eb3c6c73c817d1f1d0fbe20083e287c309e493143dd831a064472543c98312063471943bf832e39a20ebc1971cf1034633087ba8057075c1104029805600bc0148e40800b001471240cf81a2035406740d1819e03640688e70805b00ac01680291c710dc654f895714710db61f583e086a708cc1ef43198cc629da084c109107908ce2f691b0807f00ec01f410781aa0c62065c31901b2032a012d3db004a073c08341d383a607fc2f786ce807f00fc01e8f7a81f716e411940d7862621fa069c04101f5033e06980cf01ae3a32069ce6901a63eea064c85b21d1031e0648ed7018e39a21a7c04101b601e218cc88109323bb2064c0cf019238aa189c6a12a01032e0658edc85fb099c51c42ef8196034471242e981fe04e215ec29505323b1a137c6870dd2430a135c7290e4622ea134c65f0cda118a126c03d00723b5211cc6a90ce508763048c648413026c12642018386063c44241f986ee566a0e5d083288e48c40129460830705fc0c18e36838746cc17740059dae3b4c7718ed5000a3b6a0dbc63f080644449a5415582e62eb4013412b8982482c9fd412190ae0d4a05dc1eb05f9002e020800a8123117c9a6407b81c201040ab847c80d705542964031825627ea00fc2cb0226) (ReplayFast.packedGroup 6 0x49c417c8aa082030d5417c40d7824a420ca3d840306f60e3419080d68067007401981cd151100ce00e81cd178e00740e6871b18ea1ff458b808f0af20b2ca5e958910124d8a012c1132b110076194803304ae1c1c1878025003a0b8c5e58ce3163a31ec39085e10dc612e4166401d861e0094383871d003a2e3c5de8ac717321a5c2cf85e10dc60b2425c887d0d7a22a43f18749070629ac2d7835106be566c4ff401d8e3a0c3c012870705a20dfc00e8101265a32d45818519186d04060e2835b245204041a8838d065a0cac06982bc86b7071403f86c1238e1c542ee93750e260af407093d1090a03741ff816d2472500a080c1c50bd604042ec857d0831040639382d1061e071429481010362056493a87f30fba2c542d78c7280670ca4019427d85a20dfc3c884c318b900ce12b830f004a0d6c01984b9264a2e6c1ae83a68067095c187802506b61c1c0198ac9177e17945cd403384ae0c3c012835b05c609f4383835d074e32f42b381630066119a1d3c025038a17ac03f83a70bba17642be8419057a1c4c070848507fe48e431094192a8110660e285dd245212bc07082bc874f0b8c38a8529038a1064195800b0bb6337c3fe8b170aaa0e9a1adc27d0e0e49e49388539096e130425c8c5d18322e5c8e386970b3e0dfc5f087490af60d6a29cd27904fa1c1c29c8b97158a2eec2f2c5790ced14e6383837f0f22545c3b38c1880670c643d6864d0065119e5728b0f0b321b6c23345198f7a1d9a261c59b24e5095e12b8329064600945a68b2d16ee2ad45b384b90dc21c848c886ff06aa17844c342578652095c25c83231695106639381010369095e191802508322ca412b86ff16e5095e5a58ab316ca15e412b884c88cf181c3e4441986ba1062012c6e9246618cc8309229246208ec012412b89821be42cc83c5233604ac42288650e1e224a208c5e5098621f2026c74d00990c6e383862886331b7c1b1872d0c52225432a94ca809b013466843158a322252104c11f263101363a086bb19160c6c39483310dfe1f8437b898d199e31941048b07146619cc33f857909724a3429c8895073e20fc3f2858719520c54a8a82ef211605641638411222a198c3358319009a119a3f2c98d119d1f8618d86ff0662335c92b82c7199e31941048b0719520d8c17747df82de4d0c46747d99762205a18dc74106351f1626087ad10f11eee16586d90f5b1c84a3a479f82c63aba33bc5e10cee18a23c8c57921250c6e18d9292815b02b4154426fa46209ba2dac8d3266d0c6e191832903ae16d20c8c1911fc50b6616c831a81d3092416580e88a0b14146d0477b9a86364217cc38105f2220a18ac77b112a20fc654831517f91dee3bd8bfc89471e4418143b98772429c25147999b46355c0c48d1c838f4f2c14740dd81ba071c73681751c7d17de2fb8fc0888f3af47af81891fd10a3e223828e8f23429c2194447888e39dc0c58e488b6b333c63285790b691de61ed934f24ae216c3bc80268ddf1d1c66842bd83661bbc0da42ab857a0624155477b95362c1a3bcc6cd17ed19861e2812a85fb0bf481445c586fe4a822daccd11916333c6328b610bfa2eca213ccad02c62eda13bc7270cc219a42139494846f100c13b823684d302041cf826881f716d407d85c48b6b03ec7f785b51fc91dc63b88a490eb2291a3b8c7570eaa291217ed1b920020bf474b476f8e261b3a2e2c5c50b623fa23b5c14703611d9e453830289d313a41f6851a8ecb3224666431589820c523a0c01b04391bde37b836306ca276a398c3831015075e0eb835d06c62b0238bca930ea62a42385c63707a648e237bca3506be2c22073cbdd17fe15dc633404d81ce0134a0e46f385320a54773404da49e0132377c14906460ba2251c3812265127e251849f09091a8e351808e853b0a74564835d1639106620c8aaa8dcf039c9a646d583d61e6235dc329252515ae2b592d318f509f636e86db0dbe2baa03ac0750c6a09f41974405880a0ffc1ce44d9846a136216fc2df19e91ad6190831f00f117061b289d289ab1724709438589aa0e1212bc72104ad16b63778c570b53144c2868c788b4f16a42d544d58b4e13522d5c6bb0b6216e47f645a98b561ad226ac5c109aa3fba2d3c5a70b5a16a47f245c18b7e170483c46bba0fe17247f946b58b7a170c7f746a3926e31d234ac1df075231d2339c66f0d96238c88a463d955246245e5408987d202a4a0e8089090d17de79b81891d250f261e48ee08abf3a1c79581891f69137e2b9855b1975124e600809d146d11861368cd086130c2478c8e7702fa3e321ddc5b90bed0ce6606849118910aae1558295053238a2155c2ab1c5d0af615e8f27052e3b2a184c3091e0e05dc7244309831205d4732410785d602ec08342f78cda22f484841d380360c2417b86c90d8a17a435f836706d2074c98b833918ca2c1c97981131a710ce617b83090cca1d3c08a8367262e1d5431e430985ee19943a782f70926148c9bd866d0cbe045426f90af061211842af837307760ce22afc32906f5137e17b858b092615042f785ed1115124e29182f726f617a41a8850b0ce631946678cc5176632a436e86770976157c396889b1012137c6328ccf1952157c2f48cc501020eac5fe85870932124c0898163160e360c1b9947c8ce70bdc3a681150b0e014c70f875518b5)))) (q (q (q (ReplayFast.packedGroup 6 0x13400e8073094a129c03f86b480e70df4033818700e60a8420182df02c609bc15886990ac20b443c1824080e701340e2804d003a0df42ee81870bb6162419d91f500e6123c203946880e701340c3801d00ce176c2c4837d04fa177419d91f50d1e01cc2aa84690262117c1f481270c16329467a8cc318f61be4a54831d1639049e21a818b05060dcca7f9317293e32ec82d905f1ea6058c14083ad0f06049a0c5c31d071a4c5c13f949f1fba412c0c58f5285030a0c140837329fe4c5ca4f8f530f3a418c82f900f2072044411590c486771004a344131836a06cc09894da84fb195c34f827d23ea18bc1ab418786fa019c0c381a796e21a540474187809a0714026801d00ce0df42ee83e5034e49240c3833b266e0fbc0d986c727a233cc1fec74706110cee2078159269a4f2c19d860b19e50cee17a83511542092c19d87f30fba0c74639867916290f9634f8a2886fb01340e28067009a00741f2832306fa0ff4475832911b624444d388fd06aa1532201d1850c790ff6294832b00160af21f2c04d038a0f920d3c5cf29f2513c0d394a707410fbe0d981b1028e0ff406e43e58656013400e85dd0f6e0c8c32b886301720ba21f1c35506b2277a1e9c3d30c6e5472174c1b505d206ca1d3c8d3103d0df634f950106fa0e9c0e2869f2a02176c2ee85890a4e18bc242437d8d3e54041be83a7894e239a1bec42d038a1a7ca8084870bba02e42938484841f083c31c861e85430a8465f435787a61ad213ecaa1197633cc0b18381193a09f460542a18542330a168cb5716ee29845ad8381041909f62b2880a841b058c4054067803a447c00e804d041a019c5e38b73193e07143518c75173e0df41688aa2821b092408694ac80cf083400e804d038a019c5948ba30e0e09f453380c1292653240da8b8513f6047c1b28b970dba12e497d83bd11362eac41a809b263251e213ecba30e0e071434c8383172e1b742bc84b904fa2eac2cd880b0e920a4445488a7170a20244208769094214f42ee864d0a16288c396427d972e15e436e81c501361d24453876904fa0684938427d8e5a19f49258b8480cf07140338b5303be0dfc380808f04fa29fc168c0c1057909f6168835d038a092c62986dd0af2421cac592770cfa32049258bea80cf019ca6281c5018206d40a482e880cf0d7418981cd06ae019c13e8b4b108e2d621abc6dd0dbe0ca45764067838a492c189835d06ae0b445cf8a7b00ce2f821abc1c5249607341898a5d16962ce412585790cfa0d5c1948ab286270e041d342118dea2d52106c21100ca2f1a07fc1c500fe030435380ff041a437c1e8935684230c8c1ae871b039a0c742048c9f18ea023c3fe8b170af252f40128809252d03fe0e2807f298a1d8c1a280ff0421085e18982168413420c10492ea866b1adc35886b90f5a150a158cc7703be2d32137ca6103be2a92120c1df194108166078be507522cea066c753185102b61c084a2804b0b2c012401d8e9a02b464f80ad193a02b400e804d039a2e8c0668c81184e325c2b3859d0df61db44568323109e0dfc5a940cd97460d7464b86fd18a61b742bc81c506462d4c168837f210e2fa425b87e7238e2fac33e824102b21ec40d840ad815a33cc00e80ad019a023c5e38ce90bc61c6c63a86a30af20c7458b87fd05965622066cc75097215e436e8709178e0d746248ce9078a1a4c38185e30e360c8c3ad8b7311660b445cf88032a32204c43d93bd0622226c41b8861040a13d43e488930a1e18c2056c01d015a03345e2808f03be2dc46238ce7078a167c3c686f110661f6c33c831d162903366238ce7078a167c34b8bc513661bfc026870904de32ec260841b01ae2114421881d10ca20d423a847311262fbc27884f707f20334114877511661d72137cc4719ce0f142cf81c5064609bc30a905c840712e416486e5270102b60e686ff003a02b45e0820306462eac5c68b290982159c2cd83c526fe09cc422884310ca20d4122c2b117dd080e00e80ad0e3a01341918b2917822e341e2809b038a09bc5cb905d0dba12e49c0832924f102b600e804d048a0c8c1ae83350d2e0f8c1f2856726fe4a84422876d06fe21943578b6b17de27b41e28203057602b43c543e58b3e1a5c65b8b590c3a0f143e08303040622ac453881d214a44948908a2b0cb20aec056847487c7167c1ae86ff06b6159c85b92a1074f0dfc52e435b996e2d644008a86866b0d746198b410ace171217ccc33183229d41c08846848b0c8c122859f0d2e0d740e2826f05f21b742bc85fd16d6178c1e290750afa2ce433e872d113a226c2fa9519066a417217cc59f169631bc1bf83c520b909be1f783e50c820f8c3d984050bb909165a08c1906fe2e7a00ec04d003a091464f8c9d19022e8c613856702c616741ae86fb219e1db421981cd113e1abc53f87c9144a3244a3d863304de48ca122cc9f193a2e8c613835d00ca2d4c0ef82d106fe1c040478c530dba15e48438be9088a12dc3f391c717d619f4ab2958b14fe0914350843c859b2fb40ef8b34803b007402641258dba1b7c56c40d78b321e7a033c24b0cfa019a019c59f05f10076019830f003a035c09282de84af13040b185990f761e7a092cbc503be023a06bc01d0066073418786a2806700ccad1803319e600cc5e286ff00660714623859f024a035c5b84125962a) (ReplayFast.packedGroup 6 0x4fc40e68c8106b625f444c40f580ce1f7c61940d78e02084205acb1d06be2922039c36927e2489c1e7839922564d4414382c1283e086430f406da7a24d3403682e880cf002488f801d80e62f1c0398ba3009a002400e80c1038a03fc3b1814905d10076026801d001201cc0e291ff00361c7406b80110156019c5d58a67172e2e144fd859b082e02d434c8247013a1a0468d912280cf07148ff873f0136019a06bc0f517521c7400d8b9106f22af40898ba5038a4b7c1bb91ff0d861bb44488b7d1742035c5ce85e10ec22c8c25d8551104d03d634581c500364b7c1bb92c323fe1b0c37688911756035c0478b850d462eec9168b9681af53240e291c506420e3408e886b063e12942ee84010f520e84a8e80bf27a2060c731817280e7002488f8009003a01cc02640b3882e068c1ac818a80e7006c07a8073011e02cc64f80d70df252a458b40b38036023c1d4856102c61bd4a5480b315ee0c745a940b3838a47fc07c801b011e0ea429b859b10f202cc42483a5156645ac21980ff149d03e600d808f25be0de43768af715aa48b4586407381ea31d400d808f038a47fc0b186f501f249dc5f08073247e2bb41d287ba81f353244298a7b14d2155462983810f0503d60e291ff003603e407a8cbd19022fd404785770d2a2d6407f831d150e2bfc1c08355057903d62bf842d0fe253e4a21909901ea05b434580a9288615fc0e2801b0e7e567c04783210d2a27b455983b5167103e662e857f085a510c84c944b18ea15fc90f8c6b0e7e019c5768747286d03d636480fd0d8e1762008c40f1b2d00263a68009178e00245d1804d003a002400d80f5172e2e3400888431012158404794bd02262b14a188a8d170a48b45dd40678afe110487a806681eb06fc5d54067838a214ca2c8ec080131d3400e804d0012019c00d80d7863a1a8a033c1bf0012006c0338c53184e1e245468c81011e324407a8bea80cf00240df801b00ce167c03980b38f122a34047831d03be144459c8b65230e2d62039c08f063a56aa033c01b18321e245468c33011e00ce5ea922d187900365eb81df1661002600481bf003600340198c2d18ae321c57d8171257d00ce99180ad006607e43df8cbd02c6158495f841b066a21248b58b170e420b2c012833d0492291a006c1bf0036019c0068c531902058c25d92bf00e62bdc1aa82cb0dca1eb2039c6f5011d019e00481bf0036019c0fc8aed15fe15840b18879108620d42cd808f15c20e940ef86d724121bc455980d7023e0f1416392eb1621019e00481bf00360d5416580b30dca035c25c81130dfe1c840fc8067243e01cc07c82cb06aa28ac65882490cf607942ae818504e903e628895891aa64c5c708406786aa0b2c05986e501ae30cc0fc85550b060d5416586e501ae044c3908a2b011e2fd48d29589216618742f18cb100ce32da06bc6ff02c615843e240b385960d5437f81f9183231740b180d704ae212450f8249235d02b65798c7918c230741aa81a680e728b465985e103ca0afa033c6830dda072a006cc1315b630a40568c1e801306fc0048aa314f6006c53a8a8700220034527801b011e1a5418e8a5c801b12ec2b0816305da0d5416586e50f5a1bd413e4009837e002463a800d0b064fe405990bd243e4c8c1a8803310a61a6c1258721197a058c95f841b0ac22114424833510a245acaad82cb13c219ec5874033985a00cc61c400d98ea092c624869b0e42006c65e92bf0eda00341a883552162081483e8cde801b32f40b1801b00ce533435c82cb001a19d49618b168067312c57286f9295100260df807327f2160c1c08853016642f41a88009022203e42b0826f0dea320485e83510b0602cc0194111870230cc0b1856108660b4c60940098702092c08880f90c8609bc0048c8082230e041068c3302c6211c1078adb015b1bd4a544073837e01cc2aa921f0702006c42987b5015a04441d280f882231584a1f857717ce469450340f98702517c1408163189a2b9c8d28a1a815b02b42b0857717a102b656c8c17141a03e45e64073837e1a641c0801b015a0d441aa83592162085c088815b04fe1bd4039846b190101ce0398c7e82b7006c34c83810496056c37a8c3302c6105ca4c82912302126c422415b832630d44a38945079630fa088c38128be0834120816304e616743be40ad84fe1bd415082b1001202b40b18c80815b0e04125842f1901002636b86f503be0e0425c80ad0b3e1444181815f02b622a44538809106a545ca5e94fb0de213cc9f582d702220f0c00442b18702092c17c82b0857b044c44194d929790ac660f94ed179d0a86106944d05030e0421980ad22d6313445789b6841b0e0460a820d182509fe00d808e84fb2a0452886ff05961f12137cc83186a28b48d28b00840b081418e8ad680cf08146078bf1063a019a120cae706f2286a10bc217070230440b1856110162b3c18e82cc842f2b341bc8a04841f0e04125880b085e30a20dfc57f038a006c17d41a78df2095a019cc33150e00cc57f418b8d560cd2033c6f917b22fe412b8ad6803b019c00e8bc480e71bfc2cd8290803b01cc88f801c824f527c8db407380ce00740268073024e062c0d341878d4e54040c3418b8182071415e41878d4e1c2c10781be826307148e482e8824f0074039804d01ff085c07f407380ce0df40d3804d038a)) (q (ReplayFast.packedGroup 6 0xe3c366873c82331a340b68169085a1c9c34f90fd04a20e3c469854707ae05542288480806b33cc4158bc719e62c5c551803516e5044694c806d19ae04e408c812b022243240ac937d108620240988b168273335c1b4806d025632f464f858d0f364152098c36309fa31ea095c5730ab6330a08ccca506c62bea088ccc306c62c1207fcc4115ca2f6450b90b3183903e65018a15141a275c50784170db21444089859b0c910326064836b00cd03d60a081ba81db03b42ce859b184d03b6619859f190102a60548119015503369a686e7081e1772036c067009a01b402680c9019a019a06ec3fd01b903360e2813506d61c448d68991010e03d2064c011223e0192008c04d00ca019c008806d863a071403f836707b6491412f825d004e0ca4338866f0cd6198c16d9257083e4a043948ff700da1ab41838397073616ec24092a9094a191a036c3d70c450046026806500ce1f7c03680c911964fc419181c500fe0c7c19083d10bba176c9ef80110b124d6c875848f23e903263ef81c50192524c0769596819333cc3ef80c9019a2c5207ac28f01af1d1c17a40cda39e2a8406686991976023c5b88c9d0db20b241c184c10b361d246f792188193071403f80c90a4e14a417480b9090903260e2807f11d501ce38e8b7119ce31cc37280f880db019c0368323039a327c3ef8323039a32f42b3871b0982023c58b8149105e0322036c04d00ce019403981cd193e1f7c0e68cbd038a01fc38d84c1011e2c5c5b986d30df20d8c07a94c924ae0da406b806d154644bc6748207042a1c3c80e40f585920d8c2b38a430cfe18a418c854f0ade05640be81b307d233fa039c04d00ce01943ef871b01ea03fc934811119022bdc5a98a250ace1b7c164867f251a226c0398c9724ee4a2a039c7010fbe32042b38af7038a01cc53f927718a60e0c31483190226351c0ac8125980e06c2088c0f50fbe1bfc0888aff156627742b3859b0982049409580c1292604c410d8ad482572c44348859b1566293c1c182070f0640840ac8220824b01cc5278aed0d320e0c18a92fa82231bfc07a81c50dbe04442cd83bd0982159c36f812505922ce45a584a10272044caa285dc824b1b7c1778607251a2872088c0f50fbe2d6451582c9022103e610383830d22178c16486ff01f221ec9de87e709de0c5a088c67f18ba15e4089854e81ff0134033806501ea1c243ef871b0eb632f464f89bf162e26ec5218b731162159c26086df0cfe4a3438382c911362254ac98319082205840ae875e81eb071403f8369071a23ac1618527056903b60e294c502961d8a06bd0c906d205ac31a838d0ef20ad2066c6ff01ad01ce34f950100e503263fe94bd18e901ce0b280c10896061c10981b302d613b41eb80c880db01fc34f85eb228a432492b93f100da0b9c039827a80cb1d340328cf300ce03349408065193a019407a80ff01ea019429b8c8500ce0334026808d188e4fec42188350fba130437f827302222c54934808f0256339c0768b710c9e31ca088d3fb108620d4260871f06462c545b8847719ba31cc91a820319cd03b61708208819b019407a8067009a033467981110aca155460582db038a49141b39257064a03b41c64111993a130437f8c4704e62a841c195a2819b01946798065193a03d403280cd01ff158463940cd8dfe03d42608065019a4fec1398843101203fc58a808f00d21e3207fcaa101fb0e0c19b40cd988e019603380652502019c03280f5009a03346248c9f0ace1c7c260937f0eda227c046814913c24bec57940cd81ea01940ad80cd022216742b3871f09821bfc9bf8273108a210c3b68865106a073444f92690f920c8c44f80ff251a2acc586923501fa2c4207fc9ed13ba0b2407f40cd81ea01940ad8067024a03342b38adb141e4a3444d86df06462cf438082c902be308c56d82c90e3e304c14684bb251630920afd28d113617843d58c12824b159c0928a13251a2b82092c59b0dfe130444a883f10f2056472d82c7024a181a0adc067009a02360e2929e80cb019c0268065038a49141b3831d071a023419382e880cb03d40338065193e159c38f84c118924dfc3b68b170293227c9468a4327e2495c5b982c70e0e03fa07cc69907060b2494594e080cb03d40338065184e03e4088caf70b3a0d8c512867f0f02314a07cc5672192495c0ac82c7174e210c3ee8af706c616bc629406589821bfc032937f108a1db444f856704e6106c38f81cd022204e44ee80f9149d04e644f85670e3e4a3412d80fe82234fc492b82c701fe293c1c18ab281ff227c36f92230c96204a032c59b0dfe13042b380ff15c2284c36f928d0c0e0b240328b4081ff4fc4864815914ea1cc45a040f98cfe03e42f340fd878a091207cc6ab223503d603380f50fbe32ea07ac067009a03d407c82d5130a0b6c0e2924506ce4a0420f9257063a198c338825f04ba0c941ed838d14622d7419384d9004e3a0c1b2813901fa02745fc88cd08c60ecc31540fd9ca23a5a07cc1a101e903b607682c481eb019c07a87df197903d6033804d01ea03fc0e287df01f21c6c0e68c81150e28ac1918b5901fa2bfc164859f0dfe226c44a88a30606044465b820318b9044657f8c5d051a12e41d88cb081f34a7c07c40ff8fbe32043ef81c5052603e40328b5914560e0c18188a70ed203f697d8c5c81f3) (ReplayFast.packedGroup 6 0x23c00f801b00661694295806b019200942c08069001e31d2012c5130b4a12b403983391c06009404b40c98eae00ca049d0771eb606347f240878a1a38542e340658e9a0192036cf611fda062475f4069a1ea046c26690be80cb01ac00f803300361b446244033803e01ac026806700ca03248d68033059e42f48588069038a04d42cf808713220a3a034cae515ba2b2c56c8adf003648b4571406580ce199c00f403380ce013400f80c9235a42f4858803300ca006c9a79159010e07fc2aa93fb10862024047806917c228741d78c6a80cb007c06490b1009a42f403382cf235a28ac5fa8cb121663172019c01f019242c402690bd00ce0b3c03591ad01fe006c8ac855500ca03e40368033183101b661f8c1b21662f5a032ca11182a2f448598c30803f1d3400f8b1500d6007c0328755162d007e00f806b0242019200fc01f00da01ac079406d803e024c03580650eaa01b45e282cb0b2a1bfc38e85a500a6161c6398e1d0b8d01b603580650126007c3aa80eb00d6019403680e918e501b603285950dfe2f140808aa101ee25ec52091a50c2a420c1e0806d18e503de03286ff178a0b2c38e85a5095a302c2488c0b0ae21694639858b1c0e171a075c06b00ca007c3aa8c46803f007c64f40a997362ebc28680ea803f33cc03580650126007c38d8bc7059616943008c750bc61c0c2e3401f80d6019400f8c750dbe15cc27e8a431012226c2f3401f80d60194049829d0dbe15cc5e38c750a1a12e427e801f1012076c44d86b30f92337a049c06b012602a4079c13900c903a62ca86ff00da0f1467340a9815203dc07480651976137c07993fa81fb0ffc25940f780ca335c054926918e613f441887e30646193c5b840e9988e02a63aa80648127327c679806b00ca15cc38d8c75097213f4417814880db13f4414909a80d7447c035809300da1b4458b409d86b2092404e86812195024e035806d01261b4464f409380d601b4368806b01d2024c1af80a9029601b409a80fd0df21b6404b8cbd0ab603da07eccc10ab60442049c0a9029601b4368813501fa28c45238a010ab6024a054c14b00da16943ef852b02b61b44a2185a900e6025c01287fd181a353c04e80a91a29056e03685a50a5607b4521871d0eae1bfc2ca8a1f13fa38540ad414b80da04862d2929282330d742e0411199822f2408c8a4681ef1304165816301ed03f63df851681d301ac03686d100d601b42d29293193e214c1bb852b0b5a155458b809706aa376c01240978b4a206c9494093898216340b186f90f7614fa039c56d0ae22f92012c721011e009463a406b80d601b40a58111012601ac036807300361d545208cbb162a49a426f80fd012e03a45e240978d4e006c03684df162a290421185a5024209640b286850462046c2c38c73012e337207ec01b19762c545508c73003613f441780fd033901ce036806b0b2a1bfc08880930d1a006ca64875519762c5455084c1020209ac5e2825327e243f4039414b803604e2088c0932886044400d814b00da01ac2ca86ff0e3a1f7c1bd92691bc21d545e28c73162a056e16585c68297024ca21806d00d6165437f8cd729921d545508bc502022c52098c12b07c62b1a095c35f06aa0d8c4ff4093803601b40358139012601b4035812b0eaa32ec605855901e7210c40484fd18e5024e03580f3003601b42d28ae902b205bc1bd8131012604e63aa8c9c8127024c0954131a8f223c4a7a40f3803601ac03680f302571d5458a40f380d603cc088cc9d00d61d5403640f3a99201b42d28ae902de0564049c6ff0b2a1d545e28aa105960ee2035c09300da01ac0798c9f003604ac0888cbd02622b2458e813913c104c600d8cbd016a04ac0988bc7148604e635781630eda4df2098cbcb14920466165824902c60cf48b7937c8223006c09591cf197a13046798b17148619fc0a4876d10ea4df432a8159063614bc5b940f3993e32f400d837b00da04ac8e784c119e62c5c0a4882f09fa31d205ac0b506ca0d8c4f0406b812601aca3c806d0b4a006c3ef837b29ea0ffc24494f528f2011c24f406b8646006c3ef84e706f601b42d2806b16de270401a80bf0b4a0cac196849f037a14b48eb40bf8dd218ec90d406b8fbe006c4e0806d0b4a2ba4a2c837b16de01ac2c5844321ea00d4038807701e618ec360818f07ce074438c40938036327c0368111053a024ca648323017d03de3d6937c817f04ac14e82e3017e2f1c65e8aa316e643740b1858d219d02fe0958bcb1986058c5e5863d0e8a330a049cc9f0646044405f94c900da16944e08b6f006a07d410f813100da0444a6481190b4a2dbc01a86e91382024c0b48727022a151c07b814b05d6234c1d9876f26b903de08880930a8e02fca64806d023216945b780350dd227041718115027216d40f882e50c4a31d425c80f717962c74554863d0fb103de38d86dd15462dcc07b84b0827310b439383b3084a3fe41f0828308f2123a08cd4c91382024c036856b00d600d43438602817f024c34f83d32a020464035c06d0b4a15ac2c590f5088601ac2d58ebb06164d341dd8ec080d71b040e0806b08a5024e21694c900da1694574855329f2132c2aa813901260c8c2a986cd138200d440f81f5043e1cf2049c0bf0125052e12881f1256504e6346842d0e4e1a7c87e950104aa09441d341318fe2))) (q (q (ReplayFast.packedGroup 6 0x142d38ec11d5a1d1c4164005801e040404281590e9a06d408f812f065e08fc0498075001e1d3408081b5025e0cbc11f838d000a0dac1054005801e04040da812f065e090c11d80230e9a02140ac90f5023e08fc22d82a90126114421a838d00ee04cc31a80eb012a0da40fe8ccd0e2e082400282ab013e00dc116870f041902561bd84cf060a225c0aa84ed07aa12ca049c38d06a203ec48e80bc810b003c3a680230366010404285dd0bb203842aa8125030605241a894e503620374097847d042a1c3c047813b23521ff45b98b170dd20b2411c40858046003c0428033003605ea042c023001e04941848149040633340d8870f026e04bc81182148047008c2ee85d9281211649e881b28047003c042804107d2036c9e880230356069c96f8093101a1212049c74d0126169c3028ccd105a04440b0826c81271d34a04858701f61f7caab84bc8047021406d83e90082003c3a69375012a43240f6809300360c8c27c810900a6169c0c0835100461d1c1718c69084e03245854093810a4f441f4874d0126116442985a70ec9024e04283e921921d3407d81b1199a003c09b8460810b003c3a69375020203e410b81b326a65034042945928fa01740628635086a1c2400d8165019607bc081805302ce05841c68185020a024c27f85570489024e007874d09ca06340d08247037609243d181871076024c83d84e920e106367f98fd907ba1d1c61d41658036161c3ef916881f3003c0c6832d032605940d9808528121b9c30280f9002a536a0c9c7df2192094c1b4806500fe064c1c68501079a21aa0b2c18d0036003c3a681d70366059430280cb05864d320ebc18d003603ec0eb800f02021d342e5815903f2047c05ecbb316c233441bf80bc831b003c0c6810180020404aab8170831b1d340c688532525063631a800f0e9a08143ef90c906d24d34048844f0319081600782050e9a12f2102c5a701f6502422c810100e907f63b88205000a0aac2e4809f041a3bba002c005097e0a640fe424983761e94411918b0ca6024a123d03f1f7e40ec1f6918a848b333c6328a33160e4bcc7bc42018e1e0802120c2410fd9078e2e4918b00b2078a120c2010eae1d6431e41d58d9a225c0ea9148827f235c46d4035806a0c4c09f423999e62c5c415854e83e303844d541bd8a0e011c3b98237037a07c211bc253249d06fe0f8816b269e06fa0f8c507008e07c2118c6c3069104ae1c1812a83cb07344d08127293e290458a81e52025089616082c3044a21aa0bdc4f902f5049e0e68747024d048603f8120845306941a442258a82098a012c1a7004a44fa0b7c16f229903f607e80fa8443301c87a81b0813b027465e421f838a084209cd361027105260a4839084371d34105409d813a303210ccbab0b3a2e3210bc0fb18e2169a105c08f08c21d5c351414d844e0a5c0a6820b0f721f4210ac41307e9084e3a68073811e1a8c0e6807284231d34949420f8a8203da084c4f90211083614d9016840b08341028aa4841b1d5c3ac8aa8841328dc3a98a34840b1d5455342038b7216c41c841f988fe140a0eac1d52a4d07d62eb82f3150a167454941f18a06069c36688b683df1ca408141eda12206b617b8276820304dc0d640e99f463eb41128fa481cf040479840cb8e12459433486712aa6181488684c509ca555c2818501070a06ac06582ad01ce4f543f6905720ca3f641f980e883b749ec9cd911d0385074679981891d1d00e677180391fe1072e013889729ed06fe2838047114906f60d280650a05069e36085028347141c02385ff114904e61278139051506860a281411ec1064e13d9256831b02140da8165026633c49a79257060201fc0888085269e0f6c0b0925721fe009c0d5910907b20e4c35440fd81c206ac07e418ba56e009c0f793e680cb1b342648064830f0fdc1f59072830b18bc1d0948f09fe152a0bec13309f60efca6d40fd81fa141a0bbc137036905d693d81c282e301fc09b812082cb06d40d9813329b5058603f81b50dd60fa41b4934f1149052e0d9813300fe0764276889702960e720afc1011e19057622e844d054e186c888415b9caa062477d406f846e1864037403980721dda0a5c07f0552076427688b911a20e6411c4149829239140bb8f02829306240ba8e6082734af487182a882630aac0f1412b96520c4c5b941218dd603e208ecd0d1b2606246a24119826204ac08c40fd88f603f208dc5210a1104460008103810a03e2079ce3101e63b7a080c8711c9e06247b740ff81fe4104113902681ff08a41179016815302a47e540f9a87a2294099817281ef1494291807881e7062476640eb80c2017c19740e9828a462a064c113296216ba056d3e1092902a67a081891d3d021e19c8cd080e7158c639406b94ce29ec1d48a5c80d30aac0f04065810a0d1c0b94033823a046c98b8102804b49ec290401f8b0e533c750817d1f35003e007801f00d60094026800923d61c448d68af717d64c546294025804a1d340078757193d003e007802584fe007a007c6f90066144c007801f003601942c985a5004a1d2c295807300d22bfc3308b1080e7144ca21841d15a90096019800f004901a62ad856d15cd00963ab8b16801f1d3400f801b00ca00cc035800f011e169400d852b0b26144c37c8e190eae04d405482cb010e02b2007c01f0036) (ReplayFast.packedGroup 6 0x10ec03784e280a7000409b94450d1a0d140ea853b092900e600780030046009c18f803500020e341bd886d06a200a4108851d00821ad405b80b9026e1bac0d885cd0aaa4dd42d2874d00721c9c2629445223a1524275805329fe196c3678613058e0f6402a81cd1342049c30581dc80ab1ff411c4053850a09e41f086a907b2186c24a4039a6ea003c000837b10da098409b86eb03620c3c0678041000613942c48173068a10d434680f10992398c24a85090c1a014c0688463275217c401c8055045e0ae43e887d50f26200c3d381290c5a015c1fc81bb1ee5014e21a8261019e003c2728279221e17c401c8055045e014c15c815d0fa21e4c40181290c5a0fe46b2405580d204a43cb87950f1e1f5441187a10572015402c81bb0ca63faa034c15b1ee9014e11782b90fa21f5440187a70c5a015c0dd8fde8073033c029843f07f201a401c80550c5901a624e8a2f10421e4c0af4039819e219c401878f104212740734027806a000c007802304221734014804126ea14743a681570c6a4cac197881104760e3403987df06d2162401c808b02ce0d0c1a081d910b2009c03680c302f217ec034846280db003c10893750e9a4aac2158069876601f201cc08f04224dd42d2874d042a037438680378ffa1ffa01ac003001e008c1088029008214743a680db07d21ad41c6836900e500a6001800f004608449ba851d0e9a055c0bb80eb0c6a4cac1978811047600a40d9803501aa063c76081b5233e0aa475684fb0c421d1c03987df02d60d0c1df83410cb6076427684250fde157c1ca81910c1e2a7201ac1b30006055c0078177065e08ec01182110a3a18d440880eb0e9a0e340da919f09f601cc3ef816b06860efc1a085890cb6076421284ec8053000c0ab800f02ee0cbc11d802304224cac07580350bb606cca3e86e708aa00a201ac003001e008c10881b302ae03ac31a932b065e02449a9934d047600a6a7f94450cb60e340be81b48047055c11f81c3026e00040d881b50dd6037c290911d28a21422002c1db0b0d000e00780050bba1764001832d00360cac01b804311d62334011956307fe48942c44023801e00142ee80030bb20cb400d832b006e010c47593f7119a02140d5813306461c242d290f500461394063838d00721c4c2068d950b121c9c26287df0b1e2234119837b26be0bac05d83df04c207243068035005201a40a0814501e605347944069855604c40f1822704563fea014c029018e0934074806900da54340a18ec5029a3c2a036c0f3029a3eca034cfb1029a3b6a01ac085001e00142ee85d900060cb400d832b006e0e3402188cd21ea23ac01c85890fbe0dec2628023064604cc39393f70e2622340838687035604e42aa874d006a027a01cc085001e00142ee85d900060cb400d832b006e0e3401181ab018e010c46683230e1215542d290f50e9a13948d486e90b1254dc29b87df00520dec130813900da02348db809300d2048c0e7803903761e84425809521021d1c2d1409583c6467414c8ef880733fc47f08fab07e608ac01c4093812605040a28f6481273fc40a18f1a80d301a401480c7012604c40f180fe81273fc487d8fe107e600e2046c22f057200d43e88f4d10760fec28d8143028a3c42036c09f00a601b41fd808d2316146c7e088390e8e43ca046c143028a3c3201bc507265e011c4668588800700142ec85dd010a43d4007874d004600dc0d5808b034e141c9c3800307fe11ec046838705760bd414795630e8e478c22b8449016a0474151408d810a00dc0d58005001e0f9c04683b706d60482046c037010a0f9c00281ab001e1774283847b07fe022c00181a701c21764257944508ae04841a181a3036e00dc00780850356141c00285dd0116000c2ec80e108f60ffc87a83e7095e115ca2281210686068c0468451034e1d3401190c300fb4ad40f28c75162e33cc52182f11ef100de0078101006e08fcac781b4806f001401b800f020218d407585dd0b4a021487a874d0046031c0da838d025e116c1b5832f08fa0aa41118095011e01f4049806a812b027c029820100d900de007810101d600142ec85dd010a1d340da812f08b60cbc11f823b071a00dc39487df02d6238c1a18341012a1622049c70f0126078204ac45108ae11240a54093855605140dd87d3056d01f60798f4d0de61e1415b807d0faa391473987a701e901d63a385f680db07447de40539d2a3ce40c48fc2806f003c0808212800b021487a800f0e9a008c00280410356069c2838037065a006c195880d0a061c640fc807901a613142638ec11d5a02e405b819b00a610a40fa82950abd00de0078085000a03f410e4005810a43d4007874d0046139408080050e12006c01b8351070e031c03a85a71d823ab40cd874716de31a45b18b0b19aa0f24036811305920a6478b854f028a19fc0f14075806e02140b780050036162c01b8387000a0cac011801b06f621b4042800f036a0404099855506a2047c0ac874d0d1a168439384c5020e155c05e8085001e008c87a8005020200dc1c3801b06f604e43a6803508423aac7a881891fb500de042800f004643d400281b50086006c196810102b21d3417a818f071a0a3c01b87df0b0d00de159874700360a7405485b116c62c2c3f68bb7057621fc51b8271021a331c05f8c00800b021487a874d0046)) (q (ReplayFast.packedGroup 6 0x17bc00592dd0bd2197c96181ff0bd619943a786010076023c31f811513521d5c47f92f31b71002e01d86650e9e4a4a003c0070016326c2e686650e9e00ec2f585e90c7e0454018857d09424fdc24b40318b9a199433686c9028e16249c385531506215428a848b2871002e00385cd0cca1d3c08a865f00ca00ec0e685eb0bd218fc040878d293e013a003ca8f000e002c36586bf0d924f2c91082690cca1d3c08a803b0bd2197c2f5863f00624c5c1ba858880631cd40188033839a527a018c269007602047078d1f087200be0e68c0a8017001c3328a8f0e9e173c08a87990e8e3522003ca8f0b9e001c9e5876a800f2a3c003800b0bd217bc98e86cb061a00ec2e7823f038617ac01882a5281a0aec731400b800e19943a7865f007617ac2f4863f0d7e1cd408a866f0d96002c01f830d00ae49c41a6914f0a65002e54780070b9e197c0ab803b0bd617a431f866f0bde0a246b5823b063a4d540188cf1054a00cc036803b0bd617a4332863f015e0984040839f1be61d3c08a85cf005e19b42be80a32792148428e8437188603b46d1800b1ba501b6678803b0cca1b242f693d1269a033424180710bf1001e547803b0d9217ac2f6800702a2051c98b837307d232e424180710666103a003c387151e016433285cf00761b2433785eb0bde17b400383e909060ab4a4081b319e24d4c03885f9081d001e54786650e9e00ec96e8369000e0a9403981570cca1d3c2d2866f0bd60c7c73182ad069e147400840078d961afc3648a8f24420da496e815700b202041cf8df30cca1d3c08a85cf0b4a00ec33686c500e6162418f84350142028c290807908ca1204270851d015e310c00380ed0282368a035c3ab134101a63a9811480cb1afc39a805b80760dd40024057807617a402b89a080b300ec4d64007800e0204017805b104a12741e3405380a6020202bc0811b5617cc6f1405580aa367c2de8da080ab170c26a405389a6135c6a8404f95de386a01fc081073e197c2f7823b2551001e0038d9d01b2363201ece1f1c1216dc6d0403b8652000201cc04f022900de2d28010806b24846cf4033807a00ec6af40318ef6350c6b7817f1a6d00b6031805d096900a69c98ccc8047005401140278c1e258a012c06300c21912011c05f022d007e9ce8d011b22065469b400f9a3234a2005c1412719000e88083de8003003c002800102a61d3400d81c503820e2c1958cab0016008c00f8003098a44340d28502803f0cac0e0838902a6007c389880f0a0e442402181a510ee4452011c52301ee20440208395055204fa00fd1070e32140c3618228800700041c4800f000a006c0e281c10656000c6558153004a008c407801f0a0d009629188d501ed008e0008389001e001400d81c5000632ac8838503003f0694938801e8007003c0008005003607140e0832b00160e240a98025004608dc1a58003034a019408d4025a2ca15040d64023801e0004002801b038a0704195800b19560e243a6860924e203dc8289055208e16c4377400b89f2161c0d2820f03f100160008153001e0e240e281c1000a002c89e8737004604dc0124005800207040e2838902a6003c0028027026e0094aae91e3098a1612013c005000207141c48153001e0cbc93d80230fbe06fc2c281a50462478a011c74d000207141054005800207140078027000a008a013c001071607040e28389001e1d34013815301d60cbc1578243046a08ec93d84f90b16161c0d283e702da1f7c0b480250a0e0aa40c5811926b2090417e40278002038c1c480270016214c39c86890155009e00081c501c6054c007800b004e04dc041802525bd009e0008153065e01dc403800f0e9a00040e283890006082a011d5570b0d002e10f80008007038c0de81a5069500060018157001e000401a85db00460c7c00581768047009c00080230442063c1b5874d1d823ab43a3801b0d45008e01380030052003a000c00f0006009c00d80230e46055c01a851d0b9a15fc2c18037005a04dc000831f29ca1bac131807f071a0d14a1e8173112e03bc39780ac805b003c00180270036008c01a85cd02ae160c01b80cf0afe14742d293170e9a1c8c31a932b065e2044111823b011e00b4898952d00660d441bb836b0e5e4c4c06e943d0072014c0d580310526030439d82b706a61f3c3eb803f0efe209402a874705fe111c1b692030ca6043c7248f251eae02642374055a36e0154a97403180d65504aa7803102560156016854503323a9c133803b027a0fc48cc4053804e000c99591310e46003c15481b500d613ec15583710ba900e603a809e806f006c39193d102ee18d419780ab014e08ec1bb92dd0d16501440240358006003c013801b00660dac01a813703621bac0ed94512ab900d60138003003605d2019c00f0006009c00d8023071900a600d8023071a0ddc1f494af02ee14ca013c00f0006009c291851f03a600cc01a818f005201fc0724035804e0c8c195800f0e9a00cc001851f03a6042429181570b0e1f7c2a0802901ca21fc11287af05ea04643e387ec8053000c013800f0a3e074c1c640278006055c3a682110b4a4dd401480270bb601ec005831f006a03540c78ec11d5a01cc3a387df06d24c8c01b40278052010400780030046084428e8035004e04dc00086b503621bac1c680b906f600e40298589223a) (q (ReplayFast.packedGroup 6 0x1d34006400380061d3401040038076000c002801e8007001c0188003003600b401f4007803a00ec01b808f0e9a001c01d8005802e0002001c03b098a1c9c0008003000a008416a80390652023a002c7270076131400181eb000a07dc35285750066009c01a816d05ba002434e88d88013008c017800f00564542002c09b0076001435280230496447c012869b0662131439380010aea000c0ac802f006a1f343fa87cb10ca1d2c0078207007a11c414f4005807613143938021003200c42cb8025215642bc0b68169000207ac014800505ba002400983d5002a11440d583a0807f0074017403b8e9a00442d2874d0086000200cc5a5000200640084007800e011a009c007002500e600395b08023001c0084035800e508a018c007199d00be0038b70804b001c6234023800e2a82010c00719e5007e0038bc48037001c65d400f800e339a006c00700e5002e3a680010b4a1cac35d4007808200e400087b5000e0094007400780761ed42e7802328620de400380310b4a1c8c00d801f25860dd4033865d063a3ebc010803f005e16740c180890e860114006800b006900fea2c93cb01ad00862e7802128b2071a010c5a500ce14742e7831d00921f0c9d9803f004201149998264809352bc1844007803e00043da857f00360c74003403180b642c200cc0310031011ead88cf280331d343ef80190a3e000439f8072808b023c50e89fb075227b2021c3292526010613f8049007500fe9e58147035e0c94069403b807204d400d801d0d4500e654b8000804b0714012803b00020c743ef821a804b00ec3a68389038a0e2c0e081b900824a4c00087890f6a0c741bc92c30156155401f8039084e124c6008bb7004a28dc3f6819e804b4d8406083e7004a021c72f40398072290a020c1c5003e4a4a01fc08f0eae118201cc09d012d00de28f8018806b026c10c402d8b2200da011c5cd0045002600483008033071400c4025895a1374011c5d1001d004e26280130b164592002c005004900660028034802f0014268400f800a003a00ac0050395004e00284308013216c002c041008e00141d080150026005c00c81e900460024029804c801300240168593007100b60118966801300240118053009a006c016808e8073010402380050742250c02180390002008c02284db009e00fc485902506223bda004c0010082011c00283a10046012c00492a30021012e2d2874d0c11008e0298022805b1d5c4e040238a82008c02f805d00020184031934304c60d9c88587510c11008e011805f00c6177a002c05f00ba0184031805100aa0014259802d12b64d0c0258262800b01540288057000a1734011405780aa174c011405580a2000402a87890059015600085a528ba019a028c05100a7071403f405180ba018c259911f0c11012e02380410002502c922403f92ce00fc4a140498eae1d02002c5d900ba012c024873307460012027c04500860b62024c05f00c60122025c05d00c650949fc83a3095d01263088530807f0f144d2403d8e0a0d82012c1eb118e0092005c565001500e62368ed0806f0dfc380819d0eda185c32c86510ff20cfa01ac00f0bb1008e02191cc803b0c74000400f8e9a003c2bf8583006e169400e800106f21774a0e83750046060c0a381af029e141a011c001151a0dd42d2801d0bba0de4a1e93332876008c01a9563028e0ffc884830c806f003c00fd45d0001003e3a68037001e007c2be8cba801b00345bc40378bba003c00f857d006e073465e4037895612a424240358a0e07c40da401f806e162401d9557119e01ca007c01f0a6e169400080110652003c039400380061b52019c0030e4900c6001823c805f000c085402980062232013c0030095009600186ce803f169400f801080470c9419383d0800f001c047401f89a20002007c17129c9002e0b180b2800f32f45ac81df1755001620585688007001400380b10005001e00286650e9e00e2001c005007602041cf85e90bd617bc001800b00c201140238025000e36845e18da51312265445081fb25ba15cc4d340078016008c005805f00c6000c002803b0a6a001c02980350b7e253a005c0050006002c052800500a1002e002800b000600ec040839f277e49ec0ab807908161264001803b0bd617a4002927b003e388401493bf001e501c01e401f8076248a005c005000600ec2f585e900160154014400b80b200140cb400799a600ec0128047008a010c00285eb1c4237246fe812d004d000e0028c5f00b200fc003801f000a02041cf866d0cbe17ac2f6802f0f0e000c332874f022a00ec04086c90062135c01981510016506a019c03b0bd217ac0198d58805f19943a78115007602042f4803100d600ba00fc6650e9e007c08a403f800a176a007c0050a0a4d34007403180761e3200fc03b0bd617a431f800500663882003c5d9000b00ec364800700c6001400f85cf03e6079a00fc031000d0016003800500760094023804500861b242f485eb03e6123420a896912ba25844b186270b662f0a002c00700be0174009806100c600ec01f92dd0afe008c875801f009200141b78262807f00ec00380470086199436481f3007e173420a874f12d201a44b7403f800e1b240f9805f00c600ec8ee403199a600ec0128047008617a42f589671332269447f81a88017051c2844007800e) (ReplayFast.packedGroup 0 0x6002c3a680010022007400b80010652)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31357 : (runProg 6 (evenMask 217) (s31357,get4 s31357 0) p31357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h56 h64 h78 h79 h92 h95 h96 h106 h111 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31357 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z7522 u95 95),(R u1 Z12 1)⟩,⟨Z916,Z5114,Z916,Z916⟩,⟨(R u68 Z1853 68),Z5692,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2606,Z6646,Z2606,Z2606⟩⟩,⟨⟨(R u1 Z186 1),Z3840,(R Z7846 u111 111),(R u1 Z186 1)⟩,⟨Z1116,Z5282,Z1116,Z1116⟩,⟨(R Z2024 u111 111),(R (R Z5792 u56 56) u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2763 53),(R Z6803 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4314,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1326 92),Z5394,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R (R Z2236 u111 111) u123 123),Z5970,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u57 Z3012 57),(R Z7059 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z659 14),Z4642,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1568,Z5525,Z1568,Z1568⟩,⟨Z2382,Z6274,Z2382,Z2382⟩,⟨Z3375,(R Z7280 u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R (R Z7602 u95 95) u111 111),(R u65 Z31 65)⟩,⟨Z969,(R Z5156 u106 106),Z969,Z969⟩,⟨Z1893,Z5718,Z1893,Z1893⟩,⟨(R Z2663 u123 123),Z6694,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z264,Z3879,Z264,Z264⟩,⟨Z1156,(R (R Z5308 u56 56) u120 120),Z1156,Z1156⟩,⟨Z2058,Z5814,Z2058,Z2058⟩,⟨(R u117 Z2845 117),Z6844,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4407 u56 56) u120 120),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 (R u92 Z1426 92) 96),(R Z5421 u106 106),(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨Z2275,Z6030,Z2275,Z2275⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7087,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z677 14),Z4692,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1713,Z5553,Z1713,Z1713⟩,⟨(R Z2423 u15 15),Z6334,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3469,(R Z7392 u111 111),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3735,Z7680,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5188 u56 56) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1948,Z5742,Z1948,Z1948⟩,⟨(R Z2714 u120 120),Z6740,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u79 Z327 79),Z4142,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u96 Z1219 96),Z5333,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2095 57),Z5836,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),(R Z6878 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4538 u56 56) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1479,(R (R Z5460 u56 56) u120 120),Z1479,Z1479⟩,⟨Z2319,Z6129,Z2319,Z2319⟩,⟨(R u64 Z3218 64),Z7132,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z4720 u56 56) u120 120),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1765,(R (R Z5577 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2469,Z6418,Z2469,Z2469⟩,⟨Z3527,(R Z7431 u111 111),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3786,(R (R Z7784 u95 95) u111 111),(R u68 Z162 68)⟩,⟨Z1076,Z5220,Z1076,Z1076⟩,⟨Z1971,(R Z5767 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2740 117),Z6774,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4257,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1274 121),(R (R Z5369 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2161,Z5861,Z2161,Z2161⟩,⟨(R u57 Z2954 57),Z6942,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z608 14),Z4600,(R u14 Z608 14),(R u14 Z608 14)⟩,⟨Z1518,(R (R Z5490 u56 56) u120 120),Z1518,Z1518⟩,⟨(R u14 Z2355 14),Z6206,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨Z3319,Z7163,Z3319,Z3319⟩⟩,⟨⟨Z873,Z5087,Z873,Z873⟩,⟨Z1815,(R (R (R Z5668 u56 56) u106 106) u120 120),Z1815,Z1815⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6557 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3569,Z7466,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,Z7526,(R u1 Z18 1)⟩,⟨Z938,(R (R Z5134 u56 56) u120 120),Z938,Z938⟩,⟨(R u68 Z1860 68),(R (R Z5702 u56 56) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2610,Z6658,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z208 65),Z3860,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1124,Z5290,Z1124,Z1124⟩,⟨(R Z2028 u111 111),Z5796,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2787 117),Z6819,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z436,(R (R Z4354 u56 56) u120 120),Z436,Z436⟩,⟨Z1331,Z5401,Z1331,Z1331⟩,⟨(R (R Z2241 u111 111) u123 123),Z5989,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3052,Z7066,Z3052,Z3052⟩⟩,⟨⟨(R u14 Z663 14),Z4656,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 (R u92 Z1644 92) 96),Z5531,(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6294,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3385,Z7302,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3708,(R Z7643 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),Z5163,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z5722,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2670,Z6718,Z2670,Z2670⟩⟩,⟨⟨(R Z279 u78 78),Z3883,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1176 u95 95),Z5312,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2067,(R (R Z5819 u56 56) u120 120),Z2067,Z2067⟩,⟨(R Z2857 u120 120),(R Z6850 u95 95),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4474 u106 106),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R (R Z5427 u56 56) u120 120),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨Z2287,Z6054,Z2287,Z2287⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7102,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4706,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1724,Z5558,Z1724,Z1724⟩,⟨Z2456,Z6354,Z2456,Z2456⟩,⟨Z3475,(R Z7402 u95 95),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3741,(R (R Z7738 u95 95) u111 111),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),Z5192,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1952,(R (R Z5749 u56 56) u120 120),Z1952,Z1952⟩,⟨(R Z2718 u120 120),(R Z6745 u111 111),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u4 Z339 4),Z4161,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),Z5339,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),(R (R Z5843 u56 56) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),Z6889,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),Z4550,(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨(R Z1496 u95 95),(R Z5467 u106 106),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2330,(R Z6134 u95 95),Z2330,Z2330⟩,⟨Z3237,(R Z7137 u95 95),Z3237,Z3237⟩⟩,⟨⟨Z811,Z5059,Z811,Z811⟩,⟨Z1788,Z5585,Z1788,Z1788⟩,⟨(R u64 Z2473 64),Z6434,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3536,Z7447,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3795,(R (R Z7794 u95 95) u111 111),(R u68 Z166 68)⟩,⟨Z1090,Z5232,Z1090,Z1090⟩,⟨Z1977,(R Z5773 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2744 117),Z6781,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4268,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R Z5375 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,(R (R Z5865 u56 56) u120 120),Z2194,Z2194⟩,⟨(R u121 Z2974 121),Z6967,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4612,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 Z1528 96),Z5498,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2359,Z6218,Z2359,Z2359⟩,⟨Z3331,Z7168,Z3331,Z3331⟩⟩,⟨⟨Z887,Z5093,Z887,Z887⟩,⟨(R u4 Z1822 4),Z5673,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6578 u95 95),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3575,(R Z7476 u111 111),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,Z7542,(R u65 Z23 65)⟩,⟨Z954,Z5140,Z954,Z954⟩,⟨Z1871,Z5707,Z1871,Z1871⟩,⟨Z2634,Z6673,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z219 65),Z3866,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1128,Z5296,Z1128,Z1128⟩,⟨Z2032,(R (R Z5803 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u53 Z2817 53),Z6825,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z453 14),Z4364,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1358,(R (R Z5408 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2245,Z6002,Z2245,Z2245⟩,⟨(R Z3076 u28 28),(R Z7073 u95 95),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u14 Z667 14),Z4672,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u1 Z1663 1),(R Z5542 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2404,Z6310,Z2404,Z2404⟩,⟨Z3424,Z7310,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3715,Z7647,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z5171,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),Z5726,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2692 u56 56),Z6726,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R Z303 u15 15),Z3887,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1181 u95 95),Z5321,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2080 u120 120),(R (R Z5824 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2920 57),(R Z6854 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4498 u56 56) u120 120),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1447,Z5443,Z1447,Z1447⟩,⟨(R Z2292 u106 106),Z6094,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3204,Z7112,Z3204,Z3204⟩⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),(R (R Z4712 u56 56) u120 120),(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨Z1736,Z5566,Z1736,Z1736⟩,⟨(R u64 Z2460 64),Z6378,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3495,Z7415,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3756,Z7759,(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),Z5205,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,(R Z5756 u106 106),Z1961,Z1961⟩,⟨(R u53 Z2728 53),Z6754,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4178,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),Z5355,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,(R (R Z5849 u56 56) u120 120),Z2145,Z2145⟩,⟨Z2946,(R Z6914 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z587 68),(R Z4566 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1500,Z5474,Z1500,Z1500⟩,⟨Z2346,Z6150,Z2346,Z2346⟩,⟨(R (R (R Z3263 u95 95) u111 111) u123 123),(R (R Z7142 u95 95) u111 111),(R (R (R Z3263 u95 95) u111 111) u123 123),(R (R (R Z3263 u95 95) u111 111) u123 123)⟩⟩,⟨⟨(R u65 Z843 65),Z5072,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1796,Z5655,Z1796,Z1796⟩,⟨Z2495,Z6478,Z2495,Z2495⟩,⟨Z3547,(R Z7453 u95 95),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3808,Z7819,(R u68 Z170 68)⟩,⟨Z1098,Z5260,Z1098,Z1098⟩,⟨Z1995,(R (R (R Z5783 u56 56) u106 106) u120 120),Z1995,Z1995⟩,⟨(R u117 Z2751 117),Z6787,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z387,Z4286,Z387,Z387⟩,⟨(R Z1310 u28 28),(R Z5380 u106 106),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2210,(R (R Z5870 u56 56) u120 120),Z2210,Z2210⟩,⟨(R u121 Z2981 121),Z6978,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z645,Z4618,Z645,Z645⟩,⟨Z1535,(R (R Z5504 u56 56) u120 120),Z1535,Z1535⟩,⟨(R u14 Z2363 14),Z6238,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3351,(R Z7193 u95 95),Z3351,Z3351⟩⟩,⟨⟨Z897,Z5103,Z897,Z897⟩,⟨(R u4 Z1831 4),Z5679,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2560,(R Z6594 u95 95),Z2560,Z2560⟩,⟨Z3591,Z7481,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,Z7574,(R u65 Z27 65)⟩,⟨Z964,(R Z5148 u106 106),Z964,Z964⟩,⟨(R u53 Z1881 53),(R (R (R Z5713 u56 56) u106 106) u120 120),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2649,(R Z6679 u111 111),Z2649,Z2649⟩⟩,⟨⟨(R u14 Z237 14),Z3875,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1137,(R (R Z5303 u56 56) u120 120),Z1137,Z1137⟩,⟨(R Z2054 u56 56),Z5809,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u53 Z2821 53),Z6840,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4390,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u92 Z1375 92),Z5415,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2266,Z6014,Z2266,Z2266⟩,⟨(R (R Z3099 u123 123) u128 128),(R Z7079 u111 111),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z4680 u56 56) u120 120),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u65 Z1698 65),(R Z5549 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2412,Z6318,Z2412,Z2412⟩,⟨Z3430,Z7357,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3725,(R Z7658 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5179 u56 56) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,Z5731,Z1937,Z1937⟩,⟨Z2701,Z6734,Z2701,Z2701⟩⟩,⟨⟨(R u79 Z316 79),Z4130,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5328,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u57 Z2086 57),(R (R Z5832 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2927 57),Z6865,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z543,Z4518,Z543,Z543⟩,⟨Z1470,(R (R Z5450 u56 56) u120 120),Z1470,Z1470⟩,⟨Z2299,Z6114,Z2299,Z2299⟩,⟨(R Z3208 u128 128),Z7116,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z758,(R (R Z4716 u56 56) u120 120),Z758,Z758⟩,⟨Z1761,Z5572,Z1761,Z1761⟩,⟨(R u64 Z2464 64),Z6394,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3501,(R Z7425 u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3778,(R (R Z7773 u95 95) u111 111),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),Z5216,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,(R Z5761 u106 106),Z1965,Z1965⟩,⟨(R u53 Z2735 53),Z6765,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4238 u56 56) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1265 121),(R Z5363 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2156,Z5854,Z2156,Z2156⟩,⟨(R u57 Z2950 57),(R Z6937 u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z599,Z4590,Z599,Z599⟩,⟨(R u14 Z1508 14),(R (R Z5484 u56 56) u120 120),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2350,Z6162,Z2350,Z2350⟩,⟨(R u64 Z3276 64),Z7154,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z859,Z5080,Z859,Z859⟩,⟨Z1805,Z5662,Z1805,Z1805⟩,⟨(R (R Z2503 u111 111) u128 128),Z6546,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3563,(R Z7457 u95 95),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3833,(R Z7834 u111 111),(R u68 Z174 68)⟩,⟨Z1107,Z5267,Z1107,Z1107⟩,⟨Z2009,(R Z5787 u106 106),Z2009,Z2009⟩,⟨(R u53 Z2759 53),Z6791,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4302,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1314 u28 28),Z5388,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2217,Z5958,Z2217,Z2217⟩,⟨(R u57 Z3002 57),Z7014,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4634 u56 56) u120 120),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1544,Z5521,Z1544,Z1544⟩,⟨(R u14 Z2367 14),Z6254,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3357,(R Z7206 u95 95),Z3357,Z3357⟩⟩,⟨⟨Z911,Z5108,Z911,Z911⟩,⟨(R u4 Z1837 4),Z5686,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2585,Z6630,Z2585,Z2585⟩,⟨Z3596,Z7491,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3620,Z7523,(R u1 Z13 1)⟩,⟨Z917,Z5127,Z917,Z917⟩,⟨(R u68 Z1854 68),(R (R Z5694 u56 56) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2607,Z6653,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z202 65),Z3841,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1119,Z5283,Z1119,Z1119⟩,⟨(R Z2025 u111 111),Z5793,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2784 117),Z6808,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4322,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 Z1327 92),Z5395,(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨(R (R Z2238 u111 111) u123 123),Z5974,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 Z3013 57),Z7063,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z660 14),Z4646,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1571,Z5526,Z1571,Z1571⟩,⟨Z2388,Z6278,Z2388,Z2388⟩,⟨Z3380,(R Z7290 u111 111),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,(R Z7603 u95 95),(R u65 Z32 65)⟩,⟨Z970,Z5158,Z970,Z970⟩,⟨(R u117 Z1900 117),Z5719,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2665 u123 123),(R Z6702 u111 111),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z270,Z3880,Z270,Z270⟩,⟨Z1158,(R (R Z5309 u56 56) u120 120),Z1158,Z1158⟩,⟨Z2060,Z5815,Z2060,Z2060⟩,⟨(R u117 Z2846 117),(R Z6845 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4408 u56 56) u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 (R u92 Z1427 92) 96),Z5422,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨Z2276,Z6034,Z2276,Z2276⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7091,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u14 Z678 14),(R (R Z4694 u56 56) u120 120),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1715,(R (R Z5555 u56 56) u120 120),Z1715,Z1715⟩,⟨(R Z2424 u15 15),(R Z6338 u111 111),(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3471,Z7398,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3737,(R Z7733 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u92 (R u68 Z1016 68) 92),(R (R Z5189 u56 56) u120 120),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨Z1949,(R (R Z5743 u56 56) u120 120),Z1949,Z1949⟩,⟨(R Z2715 u120 120),Z6741,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z330,(R Z4150 u106 106),Z330,Z330⟩,⟨(R u96 Z1222 96),Z5334,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2097 57),Z5837,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2934 121),Z6879,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4540 u56 56) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1481,Z5463,Z1481,Z1481⟩,⟨Z2320,Z6130,Z2320,Z2320⟩,⟨(R u64 Z3219 64),Z7133,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u79 Z793 79),Z4722,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1776,(R (R Z5581 u56 56) u120 120),Z1776,Z1776⟩,⟨(R u64 Z2470 64),Z6422,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3530,Z7432,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3787,(R Z7785 u95 95),(R u68 Z163 68)⟩,⟨Z1082,Z5228,Z1082,Z1082⟩,⟨Z1973,(R Z5768 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2741 117),Z6775,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4258,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1276 121),Z5370,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2162,Z5862,Z2162,Z2162⟩,⟨(R u57 Z2955 57),Z6944,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4604,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u14 Z1519 14),Z5493,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2356,Z6210,Z2356,Z2356⟩,⟨Z3321,(R Z7164 u111 111),Z3321,Z3321⟩⟩,⟨⟨Z879,Z5088,Z879,Z879⟩,⟨Z1816,(R Z5670 u106 106),Z1816,Z1816⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6562,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3570,Z7470,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z7528 u111 111),(R u65 Z20 65)⟩,⟨Z940,Z5137,Z940,Z940⟩,⟨(R u68 Z1862 68),(R (R Z5703 u56 56) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2611,(R Z6661 u111 111),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z212 65),Z3861,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1125,Z5291,Z1125,Z1125⟩,⟨(R Z2029 u111 111),(R (R Z5798 u56 56) u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2788 117),(R Z6820 u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z440,(R (R Z4356 u56 56) u120 120),Z440,Z440⟩,⟨Z1334,Z5402,Z1334,Z1334⟩,⟨Z2242,Z5990,Z2242,Z2242⟩,⟨(R u64 Z3058 64),Z7069,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4658 u56 56) u120 120),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u96 (R u92 Z1649 92) 96),Z5533,(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6298,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3386,Z7303,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3710,Z7644,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5168 u56 56) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),Z5723,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2680,Z6719,Z2680,Z2680⟩⟩,⟨⟨(R Z280 u78 78),Z3884,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1177 u95 95),Z5313,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2071,Z5821,Z2071,Z2071⟩,⟨(R u57 Z2916 57),(R Z6851 u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z523,Z4485,Z523,Z523⟩,⟨(R u96 (R u92 Z1438 92) 96),Z5428,(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨(R Z2289 u106 106),Z6074,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3158,Z7103,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4709 u56 56) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1729,(R (R Z5562 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u64 Z2457 64),Z6362,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3488,Z7409,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3750,(R Z7739 u95 95),(R u4 Z147 4)⟩,⟨(R u53 Z1038 53),Z5194,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,Z5751,Z1954,Z1954⟩,⟨(R u53 Z2722 53),Z6746,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4162,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),Z5352,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z5846,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),(R Z6892 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4558 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1497 u95 95),(R (R (R Z5469 u56 56) u106 106) u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2342 u111 111),Z6142,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R (R Z3259 u95 95) u123 123) u128 128),(R Z7139 u95 95),(R (R (R Z3259 u95 95) u123 123) u128 128),(R (R (R Z3259 u95 95) u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z5061,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z5586,Z1789,Z1789⟩,⟨(R u64 Z2474 64),(R Z6438 u111 111),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3540,Z7448,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3799,Z7801,(R u68 Z167 68)⟩,⟨Z1093,Z5233,Z1093,Z1093⟩,⟨Z1982,(R (R (R Z5775 u56 56) u106 106) u120 120),Z1982,Z1982⟩,⟨(R u117 Z2745 117),Z6783,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4274 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1282,(R Z5376 u106 106),Z1282,Z1282⟩,⟨Z2196,Z5866,Z2196,Z2196⟩,⟨(R u121 Z2976 121),Z6972,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4613,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1530 96),(R (R Z5499 u56 56) u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2360,(R Z6222 u111 111),Z2360,Z2360⟩,⟨Z3333,(R Z7170 u111 111),Z3333,Z3333⟩⟩,⟨⟨Z888,Z5094,Z888,Z888⟩,⟨(R u4 Z1825 4),(R (R Z5676 u56 56) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6582 u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3577,Z7477,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R Z7564 u111 111),(R u65 Z24 65)⟩,⟨Z956,(R (R Z5144 u56 56) u120 120),Z956,Z956⟩,⟨(R u53 Z1874 53),(R Z5708 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2635,Z6674,Z2635,Z2635⟩⟩,⟨⟨Z225,Z3868,Z225,Z225⟩,⟨Z1129,Z5297,Z1129,Z1129⟩,⟨(R Z2051 u56 56),Z5805,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u53 Z2818 53),(R Z6826 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z459 14),Z4373,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1363 u28 28),(R (R Z5412 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,Z6006,Z2248,Z2248⟩,⟨(R u92 Z3093 92),Z7074,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u14 Z668 14),Z4674,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u65 Z1689 65),(R Z5544 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2406,Z6312,Z2406,Z2406⟩,⟨Z3425,Z7316,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3718,(R Z7649 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5174 u56 56) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),(R (R Z5728 u56 56) u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2694,Z6727,Z2694,Z2694⟩⟩,⟨⟨Z304,Z3889,Z304,Z304⟩,⟨Z1182,(R (R Z5323 u56 56) u120 120),Z1182,Z1182⟩,⟨(R Z2081 u120 120),Z5825,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2921 57),Z6857,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4502,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1450,(R Z5444 u106 106),Z1450,Z1450⟩,⟨Z2293,Z6102,Z2293,Z2293⟩,⟨(R Z3205 u128 128),Z7113,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),(R (R Z4713 u56 56) u120 120),(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨Z1744,(R (R Z5568 u56 56) u120 120),Z1744,Z1744⟩,⟨Z2461,Z6382,Z2461,Z2461⟩,⟨Z3496,Z7418,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3763,(R Z7760 u111 111),(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),Z5207,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1962,(R (R (R Z5757 u56 56) u106 106) u120 120),Z1962,Z1962⟩,⟨(R u53 Z2729 53),(R Z6755 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4182,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1250 57),Z5357,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2147,Z5851,Z2147,Z2147⟩,⟨(R u57 Z2947 57),Z6932,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u92 (R u68 Z589 68) 92),(R (R (R Z4574 u56 56) u106 106) u120 120),(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨Z1505,(R (R Z5477 u56 56) u120 120),Z1505,Z1505⟩,⟨(R Z2347 u111 111),Z6153,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u64 Z3265 64),(R Z7143 u95 95),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u65 Z845 65),Z5074,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,Z5656,Z1797,Z1797⟩,⟨Z2498,(R Z6482 u111 111),Z2498,Z2498⟩,⟨Z3548,(R Z7454 u95 95),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3809,Z7823,(R u68 Z171 68)⟩,⟨Z1100,Z5261,Z1100,Z1100⟩,⟨Z1998,(R (R (R Z5784 u56 56) u106 106) u120 120),Z1998,Z1998⟩,⟨(R u117 Z2752 117),Z6788,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4290,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1311 u28 28),(R Z5381 u106 106),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2212,(R (R Z5871 u56 56) u120 120),Z2212,Z2212⟩,⟨(R Z2998 u106 106),Z6980,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z650 u78 78),Z4622,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1537 96),(R (R Z5505 u56 56) u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u14 Z2364 14),Z6242,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3352,Z7196,Z3352,Z3352⟩⟩,⟨⟨Z899,Z5104,Z899,Z899⟩,⟨(R u4 Z1833 4),Z5681,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2576,Z6606,Z2576,Z2576⟩,⟨Z3593,(R Z7483 u111 111),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,Z7576,(R u65 Z28 65)⟩,⟨Z966,(R Z5149 u106 106),Z966,Z966⟩,⟨(R u53 Z1885 53),(R Z5714 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2658,Z6682,Z2658,Z2658⟩⟩,⟨⟨(R u14 Z243 14),Z3876,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1146,Z5305,Z1146,Z1146⟩,⟨(R Z2055 u56 56),(R (R Z5811 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u53 Z2822 53),Z6841,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4398,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1393 u95 95) u123 123),Z5416,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2267,(R Z6017 u111 111),Z2267,Z2267⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7080,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z672 14),Z4682,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u65 Z1700 65),(R Z5550 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2413,Z6322,Z2413,Z2413⟩,⟨Z3451,Z7358,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3727,Z7669,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u92 (R u68 Z1010 68) 92),(R (R Z5183 u56 56) u120 120),(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z1942,Z5737,Z1942,Z1942⟩,⟨Z2706,Z6736,Z2706,Z2706⟩⟩,⟨⟨Z317,Z4133,Z317,Z317⟩,⟨(R u96 Z1210 96),(R Z5330 u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2089 57),(R (R Z5833 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2928 57),Z6870,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4520,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1471,Z5453,Z1471,Z1471⟩,⟨Z2306,Z6118,Z2306,Z2306⟩,⟨Z3209,(R Z7128 u95 95),Z3209,Z3209⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4717 u56 56) u120 120),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1762 u106 106),(R (R Z5573 u56 56) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2465,Z6402,Z2465,Z2465⟩,⟨Z3503,Z7428,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3780,(R Z7774 u95 95),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),Z5217,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1966,(R Z5762 u106 106),Z1966,Z1966⟩,⟨(R u53 Z2736 53),Z6769,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4248,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),Z5364,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2157,(R (R Z5857 u56 56) u120 120),Z2157,Z2157⟩,⟨(R u57 Z2951 57),Z6938,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z605 14),Z4594,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1509,Z5486,Z1509,Z1509⟩,⟨(R u14 Z2352 14),Z6170,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z7158,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨Z864,Z5081,Z864,Z864⟩,⟨Z1808,(R Z5664 u106 106),Z1808,Z1808⟩,⟨(R (R Z2504 u111 111) u128 128),Z6549,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3564,(R (R Z7458 u95 95) u111 111),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z175,Z3835,(R Z7837 u111 111),Z175⟩,⟨Z1110,(R (R (R Z5273 u56 56) u106 106) u120 120),Z1110,Z1110⟩,⟨Z2010,(R Z5788 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2760 53),Z6796,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4306,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 Z1315 92),Z5389,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2219,Z5962,Z2219,Z2219⟩,⟨(R u57 Z3003 57),Z7051,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4635 u56 56) u120 120),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R Z1551 u78 78),(R Z5522 u106 106),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u14 Z2368 14),(R Z6258 u95 95),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3359,Z7220,Z3359,Z3359⟩⟩,⟨⟨Z913,(R (R Z5111 u56 56) u120 120),Z913,Z913⟩,⟨(R u4 Z1838 4),Z5687,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2600,Z6634,Z2600,Z2600⟩,⟨Z3606,Z7496,Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z7524,(R u1 Z14 1)⟩,⟨Z926,(R Z5128 u106 106),Z926,Z926⟩,⟨(R u68 Z1857 68),Z5697,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2608,Z6654,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z206 65),Z3854,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1120,Z5285,Z1120,Z1120⟩,⟨Z2026,Z5794,Z2026,Z2026⟩,⟨(R u117 Z2785 117),(R Z6809 u95 95),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4338,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 Z1328 92),Z5396,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2239 u123 123),Z5978,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3014 57),Z7064,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z661 14),Z4648,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5528 u56 56) u120 120),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6282 u111 111),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3382,Z7297,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,(R Z7615 u111 111),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R (R Z5161 u56 56) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),Z5720,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2666,Z6716,Z2666,Z2666⟩⟩,⟨⟨(R Z275 u78 78),Z3881,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1161,Z5310,Z1161,Z1161⟩,⟨Z2061,Z5816,Z2061,Z2061⟩,⟨(R u117 Z2847 117),Z6846,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z517,Z4410,Z517,Z517⟩,⟨(R u96 (R u92 Z1431 92) 96),Z5424,(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨Z2278,Z6046,Z2278,Z2278⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7092 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4696 u56 56) u120 120),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1718,Z5556,Z1718,Z1718⟩,⟨Z2454,Z6342,Z2454,Z2454⟩,⟨Z3472,Z7399,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3738,(R Z7736 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z5190,Z1023,Z1023⟩,⟨Z1950,(R (R Z5747 u56 56) u120 120),Z1950,Z1950⟩,⟨Z2716,Z6743,Z2716,Z2716⟩⟩,⟨⟨Z334,(R Z4152 u106 106),Z334,Z334⟩,⟨(R Z1231 u120 120),(R (R Z5336 u56 56) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u121 Z2121 121),(R (R Z5839 u56 56) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),Z6886,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4541,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1490,(R Z5464 u106 106),Z1490,Z1490⟩,⟨Z2321,Z6132,Z2321,Z2321⟩,⟨(R u64 Z3220 64),(R Z7134 u111 111),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4726,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1782,(R (R Z5582 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u64 Z2471 64),Z6426,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3531,(R Z7444 u95 95),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3789,(R Z7787 u95 95),(R u68 Z164 68)⟩,⟨Z1087,Z5229,Z1087,Z1087⟩,⟨Z1974,(R (R (R Z5770 u56 56) u106 106) u120 120),Z1974,Z1974⟩,⟨(R u117 Z2742 117),(R Z6776 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4265,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1277 121),Z5372,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,(R (R Z5863 u56 56) u120 120),Z2189,Z2189⟩,⟨(R u57 Z2956 57),Z6949,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z619,(R (R Z4606 u56 56) u120 120),Z619,Z619⟩,⟨(R u14 Z1520 14),(R (R Z5495 u56 56) u120 120),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u14 Z2357 14),Z6212,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3323,Z7165,Z3323,Z3323⟩⟩,⟨⟨Z882,Z5090,Z882,Z882⟩,⟨Z1817,(R Z5671 u106 106),Z1817,Z1817⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6570 u95 95),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3572,Z7474,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R (R Z7536 u95 95) u111 111),(R u65 Z21 65)⟩,⟨Z948,(R Z5138 u106 106),Z948,Z948⟩,⟨(R u68 Z1863 68),(R (R Z5704 u56 56) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2613,(R Z6662 u111 111),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z213 65),Z3862,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1126,(R (R Z5294 u56 56) u120 120),Z1126,Z1126⟩,⟨Z2030,Z5801,Z2030,Z2030⟩,⟨(R u117 Z2789 117),Z6823,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u14 Z446 14),Z4358,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1339,(R (R Z5404 u56 56) u120 120),Z1339,Z1339⟩,⟨Z2243,Z5992,Z2243,Z2243⟩,⟨(R u64 Z3063 64),Z7070,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4660 u56 56) u120 120),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z5538 u56 56) u120 120),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2402,Z6302,Z2402,Z2402⟩,⟨Z3390,(R Z7304 u111 111),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3712,Z7645,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),Z5169,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1911 117),Z5724,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2689 u56 56),Z6721,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z281,Z3885,Z281,Z281⟩,⟨(R Z1179 u95 95),Z5315,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2077 u120 120),Z5822,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2917 57),(R Z6852 u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z525 79),Z4490,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u96 (R u92 Z1439 92) 96),Z5429,(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨(R Z2290 u106 106),Z6078,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3183,Z7108,Z3183,Z3183⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R (R Z4710 u56 56) u120 120),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1734,Z5564,Z1734,Z1734⟩,⟨Z2458,(R Z6366 u95 95),Z2458,Z2458⟩,⟨Z3489,Z7411,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3753,Z7754,(R u4 Z151 4)⟩,⟨Z1044,(R Z5198 u106 106),Z1044,Z1044⟩,⟨Z1955,(R Z5753 u106 106),Z1955,Z1955⟩,⟨(R u53 Z2724 53),Z6749,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4166,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1244 57),(R Z5353 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),(R (R Z5847 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),Z6896,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4562 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1498,(R Z5471 u106 106),Z1498,Z1498⟩,⟨(R Z2344 u111 111),Z6146,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R (R (R (R Z3260 u95 95) u111 111) u123 123) u128 128),(R Z7140 u95 95),(R (R (R (R Z3260 u95 95) u111 111) u123 123) u128 128),(R (R (R (R Z3260 u95 95) u111 111) u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z828 1),(R Z5063 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1793,(R Z5653 u106 106),Z1793,Z1793⟩,⟨Z2491,Z6442,Z2491,Z2491⟩,⟨Z3545,Z7449,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3801,Z7804,(R u68 Z168 68)⟩,⟨Z1095,Z5256,Z1095,Z1095⟩,⟨Z1984,(R Z5778 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2747 117),(R Z6784 u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4276 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,(R (R (R Z5378 u56 56) u106 106) u120 120),Z1288,Z1288⟩,⟨Z2198,Z5867,Z2198,Z2198⟩,⟨(R u121 Z2977 121),Z6976,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4614,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1531,Z5502,Z1531,Z1531⟩,⟨(R u14 Z2361 14),Z6226,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3337,Z7188,Z3337,Z3337⟩⟩,⟨⟨Z890,(R (R Z5098 u56 56) u120 120),Z890,Z890⟩,⟨(R u4 Z1827 4),Z5677,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6586 u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3578,Z7479,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,Z7568,(R u65 Z25 65)⟩,⟨Z958,Z5145,Z958,Z958⟩,⟨(R u53 Z1877 53),(R Z5709 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2639,(R Z6677 u111 111),Z2639,Z2639⟩⟩,⟨⟨Z228,Z3873,Z228,Z228⟩,⟨Z1134,Z5298,Z1134,Z1134⟩,⟨Z2052,Z5806,Z2052,Z2052⟩,⟨(R u53 Z2819 53),Z6827,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4374,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1364 u28 28),(R (R Z5413 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2250,Z6009,Z2250,Z2250⟩,⟨(R u92 Z3094 92),Z7077,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u14 Z669 14),Z4676,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u65 Z1692 65),(R Z5545 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2407,(R Z6314 u95 95),Z2407,Z2407⟩,⟨Z3427,Z7354,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3719,Z7650,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u92 (R u68 Z1004 68) 92),Z5176,(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z1924,Z5729,Z1924,Z1924⟩,⟨Z2695,Z6732,Z2695,Z2695⟩⟩,⟨⟨(R Z306 u15 15),Z4125,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1203 u32 32),Z5325,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2082 u120 120),Z5826,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2922 57),Z6859,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z535,Z4506,Z535,Z535⟩,⟨Z1458,Z5445,Z1458,Z1458⟩,⟨(R Z2294 u106 106),Z6106,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3206 u128 128),Z7114,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),(R (R Z4714 u56 56) u120 120),(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨Z1750,Z5570,Z1750,Z1750⟩,⟨(R u64 Z2462 64),Z6386,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3498,Z7419,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3775,(R Z7763 u111 111),(R u4 Z155 4)⟩,⟨(R u117 Z1059 117),(R Z5212 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,(R Z5758 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2731 53),Z6762,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4186,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1251 57),(R (R Z5359 u56 56) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2151,Z5852,Z2151,Z2151⟩,⟨(R u57 Z2948 57),Z6933,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4578 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u14 Z1506 14),Z5478,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2348,Z6154,Z2348,Z2348⟩,⟨(R u64 Z3267 64),Z7148,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u65 Z849 65),Z5076,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1802,(R (R Z5659 u56 56) u120 120),Z1802,Z1802⟩,⟨(R (R Z2501 u111 111) u128 128),Z6486,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3550,(R Z7455 u95 95),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3823,(R Z7827 u111 111),(R u68 Z172 68)⟩,⟨Z1101,(R (R Z5264 u56 56) u120 120),Z1101,Z1101⟩,⟨Z2003,(R (R (R Z5785 u56 56) u106 106) u120 120),Z2003,Z2003⟩,⟨Z2753,Z6789,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z398 1),Z4294,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1312 u28 28),Z5383,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2213,Z5872,Z2213,Z2213⟩,⟨(R u57 Z3000 57),(R Z7005 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4626,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 Z1539 96),Z5507,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2365,Z6246,Z2365,Z2365⟩,⟨Z3353,Z7200,Z3353,Z3353⟩⟩,⟨⟨Z903,(R Z5105 u106 106),Z903,Z903⟩,⟨(R u4 Z1834 4),(R (R Z5683 u56 56) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2581,(R Z6618 u111 111),Z2581,Z2581⟩,⟨Z3594,Z7484,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,Z7592,(R u65 Z29 65)⟩,⟨Z967,(R (R (R Z5153 u56 56) u106 106) u120 120),Z967,Z967⟩,⟨(R u53 Z1888 53),(R Z5716 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2660 u123 123),(R Z6689 u111 111),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u14 Z248 14),Z3877,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1151,Z5306,Z1151,Z1151⟩,⟨(R Z2056 u56 56),(R (R Z5812 u56 56) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2843 117),Z6842,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4405 u56 56) u120 120),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 (R u92 Z1421 92) 96),Z5417,(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨Z2273,(R Z6018 u111 111),Z2273,Z2273⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7085,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z675 14),Z4686,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1706,Z5551,Z1706,Z1706⟩,⟨Z2415,Z6326,Z2415,Z2415⟩,⟨Z3454,(R Z7359 u111 111),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3729,(R Z7675 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z5186,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1945,(R (R Z5739 u56 56) u120 120),Z1945,Z1945⟩,⟨Z2707,Z6738,Z2707,Z2707⟩⟩,⟨⟨(R u79 Z321 79),Z4134,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u96 Z1213 96),Z5331,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2091 57),(R (R Z5834 u56 56) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2929 57),(R Z6871 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4522,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1472,Z5455,Z1472,Z1472⟩,⟨Z2316,Z6119,Z2316,Z2316⟩,⟨Z3211,Z7129,Z3211,Z3211⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4718 u56 56) u120 120),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1763 u106 106),Z5575,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u64 Z2466 64),Z6410,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3505,Z7429,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3782,(R (R Z7779 u95 95) u111 111),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R (R Z5218 u56 56) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1967,(R (R (R Z5764 u56 56) u106 106) u120 120),Z1967,Z1967⟩,⟨(R u117 Z2737 117),(R Z6770 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4252,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),Z5365,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2158,(R (R Z5858 u56 56) u120 120),Z2158,Z2158⟩,⟨(R u57 Z2952 57),Z6940,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u14 Z606 14),Z4596,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u14 Z1510 14),Z5487,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2353,Z6178,Z2353,Z2353⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z7159,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨Z869,(R (R Z5084 u56 56) u120 120),Z869,Z869⟩,⟨Z1813,(R Z5665 u106 106),Z1813,Z1813⟩,⟨(R (R Z2505 u111 111) u128 128),Z6550,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3566,(R Z7459 u95 95),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3837,(R Z7840 u111 111),(R u1 Z176 1)⟩,⟨Z1113,Z5278,Z1113,Z1113⟩,⟨Z2016,Z5789,Z2016,Z2016⟩,⟨(R u53 Z2761 53),Z6800,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4308,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1319,Z5391,Z1319,Z1319⟩,⟨Z2224,Z5966,Z2224,Z2224⟩,⟨(R u57 Z3010 57),Z7053,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4636 u56 56) u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1564,Z5523,Z1564,Z1564⟩,⟨Z2376,Z6266,Z2376,Z2376⟩,⟨Z3372,Z7228,Z3372,Z3372⟩⟩,⟨⟨Z914,Z5112,Z914,Z914⟩,⟨(R u68 Z1848 68),(R (R Z5689 u56 56) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2601,Z6638,Z2601,Z2601⟩,⟨Z3609,Z7502,Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3637,Z7525,(R u1 Z15 1)⟩,⟨Z935,Z5130,Z935,Z935⟩,⟨(R u68 Z1859 68),(R (R Z5698 u56 56) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2609,Z6657,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z207 65),Z3859,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1123,(R (R Z5288 u56 56) u120 120),Z1123,Z1123⟩,⟨(R Z2027 u111 111),Z5795,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2786 117),Z6814,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4346,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1330 92),(R (R Z5399 u56 56) u120 120),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R (R Z2240 u111 111) u123 123),Z5982,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 Z3015 57),(R Z7065 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z662 14),Z4650,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u96 (R u92 Z1643 92) 96),Z5530,(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6286,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3384,(R Z7298 u95 95),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,Z7625,(R u65 Z34 65)⟩,⟨(R u4 Z976 4),Z5162,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1905 117),(R (R Z5721 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2668,Z6717,Z2668,Z2668⟩⟩,⟨⟨(R Z276 u78 78),Z3882,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1165,Z5311,Z1165,Z1165⟩,⟨Z2065,Z5817,Z2065,Z2065⟩,⟨(R u117 Z2848 117),(R Z6848 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z518 u15 15),Z4414,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 (R u92 Z1432 92) 96),Z5425,(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z2285,Z6050,Z2285,Z2285⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7098 u95 95),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4704,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1723,Z5557,Z1723,Z1723⟩,⟨Z2455,Z6350,Z2455,Z2455⟩,⟨Z3473,Z7401,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3739,(R Z7737 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),Z5191,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1951,(R (R Z5748 u56 56) u120 120),Z1951,Z1951⟩,⟨(R Z2717 u120 120),Z6744,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u4 Z335 4),Z4158,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,Z5338,Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z5842,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),Z6888,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4543,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1495 u95 95),(R Z5466 u106 106),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2328,(R Z6133 u95 95),Z2328,Z2328⟩,⟨(R u64 Z3221 64),Z7135,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u96 Z804 96),Z5058,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1787,(R (R Z5583 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2472,Z6430,Z2472,Z2472⟩,⟨Z3533,Z7445,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3793,(R (R Z7791 u95 95) u111 111),(R u68 Z165 68)⟩,⟨Z1088,(R (R Z5231 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1975,(R Z5772 u106 106),Z1975,Z1975⟩,⟨(R u117 Z2743 117),Z6777,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4266,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R Z5374 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2191,(R (R Z5864 u56 56) u120 120),Z2191,Z2191⟩,⟨(R u121 Z2973 121),Z6966,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4608 u56 56) u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1527 96),Z5497,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u14 Z2358 14),Z6214,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3325,(R Z7167 u111 111),Z3325,Z3325⟩⟩,⟨⟨Z885,(R Z5092 u106 106),Z885,Z885⟩,⟨Z1818,Z5672,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6574 u95 95),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3574,Z7475,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z7537 u95 95),(R u65 Z22 65)⟩,⟨Z950,Z5139,Z950,Z950⟩,⟨(R u68 Z1864 68),Z5706,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2623,Z6666,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z218 65),Z3863,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1127,Z5295,Z1127,Z1127⟩,⟨Z2031,Z5802,Z2031,Z2031⟩,⟨Z2806,Z6824,Z2806,Z2806⟩⟩,⟨⟨(R u14 Z452 14),Z4362,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1341,Z5407,Z1341,Z1341⟩,⟨Z2244,(R Z5994 u95 95),Z2244,Z2244⟩,⟨(R u64 Z3069 64),Z7072,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u14 Z666 14),Z4670,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1659,Z5540,Z1659,Z1659⟩,⟨Z2403,Z6309,Z2403,Z2403⟩,⟨Z3422,Z7305,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3713,Z7646,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),Z5170,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),Z5725,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2691 u56 56),(R Z6722 u95 95),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R Z302 u15 15),Z3886,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1180 u95 95),(R Z5317 u106 106),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2079 u120 120),Z5823,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2918 57),(R (R Z6853 u95 95) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4494,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u92 Z1444 92),Z5430,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R Z2291 u106 106),Z6082,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3203,(R Z7109 u95 95),Z3203,Z3203⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z4711 u56 56) u120 120),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1735,Z5565,Z1735,Z1735⟩,⟨Z2459,Z6370,Z2459,Z2459⟩,⟨Z3491,(R Z7414 u95 95),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3754,(R Z7756 u111 111),(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),(R (R Z5204 u56 56) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1959,(R Z5755 u106 106),Z1959,Z1959⟩,⟨(R u53 Z2725 53),Z6752,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4174 u56 56) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1245 57),Z5354,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2131 u106 106),(R (R Z5848 u56 56) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R u121 Z2945 121) u123 123),Z6897,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u92 (R u68 Z586 68) 92),(R Z4564 u106 106),(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨(R Z1499 u95 95),(R Z5472 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2345 u111 111),Z6149,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R (R (R Z3261 u95 95) u111 111) u128 128),(R Z7141 u95 95),(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R (R Z3261 u95 95) u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5069 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,Z5654,Z1794,Z1794⟩,⟨Z2493,Z6470,Z2493,Z2493⟩,⟨Z3546,(R Z7450 u111 111),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3806,(R Z7812 u111 111),(R u68 Z169 68)⟩,⟨Z1097,Z5257,Z1097,Z1097⟩,⟨Z1986,(R (R (R Z5779 u56 56) u106 106) u120 120),Z1986,Z1986⟩,⟨(R u117 Z2748 117),Z6785,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z384,Z4285,Z384,Z384⟩,⟨Z1305,(R Z5379 u106 106),Z1305,Z1305⟩,⟨Z2207,(R (R Z5869 u56 56) u120 120),Z2207,Z2207⟩,⟨(R u121 Z2979 121),Z6977,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4616,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1533,(R (R Z5503 u56 56) u120 120),Z1533,Z1533⟩,⟨Z2362,Z6234,Z2362,Z2362⟩,⟨Z3341,Z7190,Z3341,Z3341⟩⟩,⟨⟨Z894,Z5101,Z894,Z894⟩,⟨(R u4 Z1828 4),Z5678,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6589 u95 95) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3589,(R Z7480 u111 111),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3674,Z7573,(R u65 Z26 65)⟩,⟨Z961,Z5147,Z961,Z961⟩,⟨(R u53 Z1879 53),(R Z5711 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2645,(R Z6678 u111 111),Z2645,Z2645⟩⟩,⟨⟨(R u14 Z236 14),Z3874,(R u14 Z236 14),(R u14 Z236 14)⟩,⟨Z1135,Z5302,Z1135,Z1135⟩,⟨(R Z2053 u56 56),(R (R Z5807 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u53 Z2820 53),(R Z6839 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4382 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1367,(R (R Z5414 u56 56) u120 120),Z1367,Z1367⟩,⟨Z2254,Z6010,Z2254,Z2254⟩,⟨(R u92 Z3098 92),Z7078,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4678 u56 56) u120 120),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u65 Z1694 65),(R (R (R Z5547 u56 56) u106 106) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2409,(R Z6316 u95 95),Z2409,Z2409⟩,⟨Z3428,Z7356,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3722,(R Z7656 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),Z5177,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1931,Z5730,Z1931,Z1931⟩,⟨Z2700,Z6733,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z315 79),Z4126,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5326,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2083,(R (R Z5828 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u57 Z2926 57),(R Z6860 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4514 u106 106),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1469,Z5448,Z1469,Z1469⟩,⟨Z2295,Z6110,Z2295,Z2295⟩,⟨(R Z3207 u128 128),(R Z7115 u111 111),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z4715 u56 56) u120 120),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1760 u106 106),Z5571,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2463,(R Z6390 u111 111),Z2463,Z2463⟩,⟨Z3500,Z7421,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3776,(R Z7772 u95 95),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),Z5215,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1964,(R Z5760 u106 106),Z1964,Z1964⟩,⟨(R u53 Z2732 53),Z6764,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4228,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),Z5362,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2154,(R (R Z5853 u56 56) u120 120),Z2154,Z2154⟩,⟨(R u57 Z2949 57),Z6934,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u92 (R u68 Z592 68) 92),(R Z4586 u106 106),(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨Z1507,Z5479,Z1507,Z1507⟩,⟨Z2349,(R Z6158 u111 111),Z2349,Z2349⟩,⟨(R u64 Z3270 64),(R Z7149 u111 111),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u65 Z851 65),Z5077,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1803,Z5660,Z1803,Z1803⟩,⟨(R Z2502 u111 111),Z6542,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3551,(R Z7456 u95 95),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3830,Z7833,(R u68 Z173 68)⟩,⟨Z1102,Z5266,Z1102,Z1102⟩,⟨Z2004,(R Z5786 u106 106),Z2004,Z2004⟩,⟨(R u53 Z2758 53),(R Z6790 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4298 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1313,(R (R Z5386 u56 56) u120 120),Z1313,Z1313⟩,⟨Z2215,Z5954,Z2215,Z2215⟩,⟨(R u57 Z3001 57),(R (R Z7006 u95 95) u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4633 u56 56) u120 120),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 Z1541 96),Z5508,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u14 Z2366 14),Z6253,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3355,Z7205,Z3355,Z3355⟩⟩,⟨⟨Z908,Z5106,Z908,Z908⟩,⟨(R u4 Z1836 4),Z5685,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2582,Z6622,Z2582,Z2582⟩,⟨Z3595,(R Z7486 u111 111),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3689,(R Z7601 u95 95),(R u65 Z30 65)⟩,⟨Z968,(R Z5154 u106 106),Z968,Z968⟩,⟨(R u53 Z1891 53),Z5717,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2661 u123 123),(R Z6690 u111 111),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z251,Z3878,Z251,Z251⟩,⟨Z1155,(R (R Z5307 u56 56) u120 120),Z1155,Z1155⟩,⟨Z2057,(R (R Z5813 u56 56) u120 120),Z2057,Z2057⟩,⟨(R u117 Z2844 117),Z6843,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z493,(R (R Z4406 u56 56) u120 120),Z493,Z493⟩,⟨(R u96 (R u92 Z1425 92) 96),Z5419,(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨Z2274,Z6022,Z2274,Z2274⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7086 u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u14 Z676 14),Z4690,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1712,Z5552,Z1712,Z1712⟩,⟨Z2418,Z6330,Z2418,Z2418⟩,⟨Z3456,(R Z7366 u95 95),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3733,Z7678,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u92 (R u68 Z1013 68) 92),(R (R Z5187 u56 56) u120 120),(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨Z1946,Z5740,Z1946,Z1946⟩,⟨(R Z2713 u120 120),(R Z6739 u95 95),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u79 Z322 79),Z4141,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u96 Z1216 96),Z5332,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2093 57),Z5835,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2932 121),Z6874,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4526,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1473,Z5457,Z1473,Z1473⟩,⟨Z2318,Z6122,Z2318,Z2318⟩,⟨(R u64 Z3216 64),Z7131,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4719 u56 56) u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1764 u106 106),Z5576,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2467,(R Z6414 u95 95),Z2467,Z2467⟩,⟨Z3524,Z7430,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3784,(R Z7780 u95 95),(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),Z5219,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,(R Z5766 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2738 117),Z6773,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4254,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),Z5367,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2159,(R (R Z5859 u56 56) u120 120),Z2159,Z2159⟩,⟨(R u57 Z2953 57),Z6941,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z607 14),Z4598,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u14 Z1517 14),Z5489,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2354,Z6182,Z2354,Z2354⟩,⟨Z3317,(R Z7160 u111 111),Z3317,Z3317⟩⟩,⟨⟨Z871,Z5086,Z871,Z871⟩,⟨Z1814,(R Z5666 u106 106),Z1814,Z1814⟩,⟨(R Z2506 u128 128),Z6554,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3568,Z7462,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3839,(R Z7843 u111 111),(R u1 Z180 1)⟩,⟨Z1114,(R (R Z5281 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2022,Z5790,Z2022,Z2022⟩,⟨(R u53 Z2762 53),Z6802,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4310,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1325 92),(R (R Z5393 u56 56) u120 120),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2230,Z5969,Z2230,Z2230⟩,⟨(R u57 Z3011 57),Z7058,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z658 14),Z4638,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1566,Z5524,Z1566,Z1566⟩,⟨Z2377,Z6270,Z2377,Z2377⟩,⟨Z3373,(R Z7275 u111 111),Z3373,Z3373⟩⟩,⟨⟨Z915,Z5113,Z915,Z915⟩,⟨(R u68 Z1851 68),Z5691,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2602,(R Z6642 u111 111),Z2602,Z2602⟩,⟨Z3611,(R Z7509 u111 111),Z3611,Z3611⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31357 ok31357)
