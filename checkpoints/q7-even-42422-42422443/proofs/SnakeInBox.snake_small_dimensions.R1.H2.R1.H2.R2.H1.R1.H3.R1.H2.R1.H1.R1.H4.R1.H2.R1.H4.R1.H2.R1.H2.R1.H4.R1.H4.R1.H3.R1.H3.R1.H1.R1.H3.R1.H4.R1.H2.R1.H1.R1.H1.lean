import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s38370 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162391) (lf 140750776664134) (lf 90117)) (node (lf 6641602578041397330052) (lf 117655261069319) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356146207) (lf 102262098362426) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510321745) (lf 140753059471464) (lf 6510321745) (lf 6510321745))) (node (node (lf 1384601) (lf 3227973) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 138550143057966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 9372063008604333998182) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 1153025967741452302) (lf 909421) (lf 909421))) (node (node (lf 11879456909) (lf 3424627) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645356941328) (lf 17046683744) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 52232104534031) (lf 1022421579084578838) (lf 52232104534031) (lf 52232104534031)) (node (lf 958515) (lf 7674728322658879438870) (lf 958515) (lf 958515))) (node (node (lf 1302559) (lf 17046741118) (lf 1302559) (lf 1302559)) (node (lf 1107989974287171734) (lf 9371981911925203976236) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 119311441649815) (lf 1022424879901212728) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852565098911132447113276) (lf 7969930285327948841008) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1204359) (lf 3178789) (lf 1153043564893814872) (lf 1204359)) (node (lf 15503581351) (lf 125353386180708) (lf 15503581351) (lf 15503581351)) (node (lf 140200551768223) (lf 138546787385408) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598678058756990325784612) (lf 1153022669072302092) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 11476787339) (lf 3490127) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884109) (lf 113262180548666) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564270277) (lf 1022435872064864268) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 6789140490831622602772) (lf 1859787) (lf 1859787))) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 7600833264370896437278) (lf 1466515) (lf 1466515)) (node (lf 122609439662223) (lf 1022431474957811738) (lf 122609439662223) (lf 122609439662223)) (node (lf 7852564533) (lf 7674701303260138422298) (lf 7852564533) (lf 7852564533))) (node (node (lf 105014032031895) (lf 1144001175831429150) (lf 105014032031895) (lf 105014032031895)) (node (lf 136901614280873) (lf 7896134300734210031662) (lf 136901614280873) (lf 136901614280873)) (node (lf 12691792317210438467608) (lf 972880880249536572) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304358887647) (lf 1153025970560024632) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1351813) (lf 3359023) (lf 1351813) (lf 1351813)) (node (lf 15637749927) (lf 10603986974) (lf 15637749927) (lf 15637749927)) (node (lf 13624713411) (lf 9371873843126332932172) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 6493929531958414721038) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 918828891447050372) (lf 3244381) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122169870) (lf 16643981376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 1022425976594284558) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 8191291198819703324692) (lf 15906676941) (lf 15906676941))) (node (node (lf 14429642899) (lf 11678048302) (lf 14429642899) (lf 14429642899)) (node (lf 103915996995749) (lf 7600977379558972555294) (lf 103915996995749) (lf 103915996995749)) (node (lf 62128917192781) (lf 1044959919126413348) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023655) (lf 8191291207615796346916) (lf 2023655) (lf 2023655))) (node (node (lf 6509813785) (lf 1035926879402246196) (lf 6509813785) (lf 6509813785)) (node (lf 105015911211163) (lf 963869282075672628) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057741) (lf 1022425980218163268) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249042680) (lf 8191291220809935880252) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 598021) (lf 3309881) (lf 598021) (lf 598021)) (node (lf 11611234443) (lf 126455380754476) (lf 11611234443) (lf 11611234443)) (node (lf 56630151012419) (lf 1144031961552912470) (lf 56630151012419) (lf 56630151012419)) (node (lf 66528037642341) (lf 7674584203072756809742) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7600842271574581174406) (lf 3211625) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7010555477762724118670) (lf 13825343566) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 1022421578950361108) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 8191102048734865047574) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416393365) (lf 786437) (lf 12416393365) (lf 12416393365)) (node (lf 12819308695) (lf 1144001175227334686) (lf 12819308695) (lf 12819308695)) (node (lf 14497120404) (lf 846773493613166640) (lf 14497120404) (lf 14497120404)) (node (lf 141303956054201) (lf 1153022671488221232) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11476967587) (lf 139646432968711) (lf 11476967587) (lf 11476967587)) (node (lf 68723570810925) (lf 9371972909123995729972) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967038111) (lf 124808529150032) (lf 14967038111) (lf 14967038111)) (node (lf 3195149) (lf 1153035866567475262) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548871) (lf 3293463) (lf 8191327260602071187536) (lf 548871)) (node (lf 8412526040113757855876) (lf 125353386082400) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216705583) (lf 112156629106752) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 6789077436038792790028) (lf 827491) (lf 827491))) (node (node (lf 1138699) (lf 3162439) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 112162266251316) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028807) (lf 1022399588180606988) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 936826793993306126) (lf 909387) (lf 909387))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 97318457409704) (lf 138553766936676) (lf 97318457409704) (lf 97318457409704)) (node (lf 100949364644900102929465358) (lf 1022435872735952918) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 811059) (lf 8191246163922941165590) (lf 811059) (lf 811059))) (node (node (lf 6375596059) (lf 86865713807365) (lf 6375596059) (lf 6375596059)) (node (lf 66524816023605) (lf 7896017207143898185774) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116066455) (lf 124806918537272) (lf 135804116066455) (lf 135804116066455)) (node (lf 17181941948) (lf 972874282710007856) (lf 17181941948) (lf 17181941948)))) (node (node (node (lf 1335435) (lf 3309861) (lf 1153049062854688862) (lf 1335435)) (node (lf 3288670247) (lf 138547525812336) (lf 3288670247) (lf 3288670247)) (node (lf 4362592317) (lf 1117018059967332416) (lf 4362592317) (lf 4362592317)) (node (lf 128108474179749) (lf 8191210129628363997196) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7453250302387237781643) (lf 3260753) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 126456320278586) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638143177) (lf 140752723214348) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 8560027921910960783380) (lf 1941613) (lf 1941613))) (node (node (lf 1243022086067363844) (lf 3441023) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 33538930286643) (lf 783713200876404766) (lf 33538930286643) (lf 33538930286643)) (node (lf 8191291231262545068174) (lf 1044959918455324698) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147479) (lf 1153043560733065242) (lf 8121147479) (lf 8121147479))) (node (node (lf 122608365592731) (lf 1026915279751708679) (lf 122608365592731) (lf 122608365592731)) (node (lf 34638710399003) (lf 1035923578652721198) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384969) (lf 1044938474623098940) (lf 14564384969) (lf 14564384969)) (node (lf 140203773386943) (lf 1153035866164822072) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 188423) (lf 3211569) (lf 188423) (lf 188423)) (node (lf 12416589993) (lf 136350046027806) (lf 12416589993) (lf 12416589993)) (node (lf 11953832472922519257092) (lf 1144026463994642508) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394310) (lf 7674521152677973508110) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81604190059559036492267526) (lf 3408225) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 117661435084876) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132727140365) (lf 124804099964942) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906480301) (lf 1153049057888632852) (lf 15906480301) (lf 15906480301))) (node (node (lf 204823) (lf 12483354682) (lf 204823) (lf 204823)) (node (lf 103916265447573) (lf 8412643126002923978782) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553901350691461164236816) (lf 846767996055027750) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13872496543863466164312) (lf 8560081975002093977638) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6510092305) (lf 112159246352448) (lf 6510092305) (lf 6510092305)) (node (lf 846779546229620890) (lf 918833286473154612) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690001999) (lf 1044959921273897028) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260675) (lf 8191327249606954909756) (lf 3260675) (lf 3260675)))) (node (node (node (lf 335897) (lf 3440955) (lf 335897) (lf 335897)) (node (lf 12550758563) (lf 139649520484396) (lf 12550758563) (lf 12550758563)) (node (lf 98531217821732469624815622) (lf 126451354222688) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205353373736) (lf 7010555459613533536270) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 139279) (lf 3342697) (lf 139279) (lf 139279)) (node (lf 8781505959783715618958) (lf 14362083414) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062963875027697804) (lf 1022435872601735188) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114718415) (lf 1153018271696814102) (lf 17114718415) (lf 17114718415))) (node (node (lf 10404224882845061103626) (lf 15301927012) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16577405079) (lf 9150368781461153497132) (lf 16577405079) (lf 16577405079)) (node (lf 52232775721031) (lf 1022425978875985968) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153058410315055288) (lf 1153024870511509552) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1351717) (lf 963883578881130574) (lf 1351717) (lf 1351717)) (node (lf 139100906021037) (lf 927843783054721082) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699579599) (lf 140751447810128) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162383) (lf 1153043563148984382) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3244315) (lf 1044949469739319376) (lf 286739)) (node (lf 10847144904496058220550) (lf 7516979207) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12819325087) (lf 1117004865827602496) (lf 12819325087) (lf 12819325087)) (node (lf 1876195) (lf 1153011673955860492) (lf 1876195) (lf 1876195))) (node (node (lf 5033271307) (lf 3342663) (lf 5033271307) (lf 5033271307)) (node (lf 103915728511141) (lf 125356405981236) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973352521) (lf 1022413881831981068) (lf 5973352521) (lf 5973352521)) (node (lf 109412288176133264657432618) (lf 999877188910809102) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 138553901154406) (lf 1466419) (lf 1466419)) (node (lf 122609573945543) (lf 140752723296278) (lf 122609573945543) (lf 122609573945543)) (node (lf 2023603) (lf 1153035863883120662) (lf 2023603) (lf 2023603))) (node (node (lf 4228112399) (lf 927828393717252126) (lf 4228112399) (lf 4228112399)) (node (lf 11511056563710483300376) (lf 9371783754641110941742) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1108004270018969750) (lf 855787289937690684) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 69826975096895) (lf 140749300269104) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1597603) (lf 3260711) (lf 1597603) (lf 1597603)) (node (lf 3825541157) (lf 94568603549726) (lf 3825541157) (lf 3825541157)) (node (lf 35738222010417) (lf 1144040757645852736) (lf 35738222010417) (lf 35738222010417)) (node (lf 1044961022799544484) (lf 1153035863212032012) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 81000834017446539126980612) (lf 3473751) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189349415) (lf 139650460008506) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980291) (lf 1022407284896333838) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 7674674278363839266836) (lf 7584194605) (lf 7584194605))) (node (node (lf 1237015) (lf 8926396423) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 6862999530218191224862) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092016033906830) (lf 1022418281489170468) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114800375) (lf 7674638258362913259556) (lf 17114800375) (lf 17114800375))) (node (node (lf 122608365592719) (lf 810743599498428462) (lf 122608365592719) (lf 122608365592719)) (node (lf 94905178124558541550600218) (lf 1026916380069101614) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711884953) (lf 140750105829436) (lf 16711884953) (lf 16711884953)) (node (lf 1153061708313116862) (lf 7674701321951836094524) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1237127) (lf 3375413) (lf 1237127) (lf 1237127)) (node (lf 3154485291) (lf 98967589650476) (lf 3154485291) (lf 3154485291)) (node (lf 13758931139) (lf 9150621000632472748108) (lf 13758931139) (lf 13758931139)) (node (lf 9076870067985174806694) (lf 6493947546356924235790) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 113811198713999) (lf 3375461) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015240155279) (lf 13691125836) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827885064449117683724) (lf 1022399588717477908) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523751535) (lf 7305604289999667413014) (lf 8523751535) (lf 8523751535))) (node (node (lf 3825410069) (lf 13690830855) (lf 3825410069) (lf 3825410069)) (node (lf 846777897163571348) (lf 9150548917749667250206) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 941365585509941392) (lf 1022425978204897318) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496542763149099064) (lf 1153024869840420902) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1297089473536049168) (lf 7516717063) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 35738222026797) (lf 1026919677798645812) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332689936415) (lf 124807858061382) (lf 53332689936415) (lf 53332689936415)) (node (lf 3383707) (lf 1153043563014766652) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187975) (lf 3350935) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 112161863598126) (lf 24741897609229) (lf 24741897609229)) (node (lf 127007486173379) (lf 9150621013826612281444) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835899593) (lf 1153018271159943182) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288473613) (lf 3285391) (lf 3288473613) (lf 3288473613)) (node (lf 62125695688749) (lf 136353804124246) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232238784587) (lf 140752723279892) (lf 52232238784587) (lf 52232238784587)) (node (lf 62129454063665) (lf 8560117995003019984918) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 102815008776339) (lf 917511) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819161239) (lf 94564442964012) (lf 12819161239) (lf 12819161239)) (node (lf 52232641372183) (lf 1022439173015715888) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040507) (lf 8191210149419573297200) (lf 1040507) (lf 1040507))) (node (node (lf 88255274378863047984037892) (lf 1035941173053407310) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 138551150198964) (lf 1144016568389730362) (lf 138551150198964) (lf 138551150198964)) (node (lf 1144036915261587614) (lf 1022439175700070488) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3293455) (lf 140750642446404) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138821) (lf 3244321) (lf 1153049061915164752) (lf 1138821)) (node (lf 127005338443943) (lf 139647037456480) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200551866527) (lf 1144031961552699456) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 1153018271025725452) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 3359055) (lf 10403029131) (lf 10403029131)) (node (lf 130304812916909) (lf 138550545711156) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399367) (lf 1022421578413490188) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 6051207677487115059220) (lf 1941675) (lf 1941675))) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 17046683760) (lf 12148170915) (lf 12148170915)) (node (lf 131405666967695) (lf 1022418280818081818) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121131109) (lf 1153049058022850582) (lf 8121131109) (lf 8121131109))) (node (node (lf 52228882915351) (lf 86870479208478) (lf 52228882915351) (lf 52228882915351)) (node (lf 12416622761) (lf 1144009971319963694) (lf 12416622761) (lf 12416622761)) (node (lf 66526963769431) (lf 891816086956720188) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544365527102) (lf 8560136028093227171896) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 303109) (lf 3391789) (lf 303109) (lf 303109)) (node (lf 7046897705) (lf 10603724830) (lf 7046897705) (lf 7046897705)) (node (lf 11806208975238779568176) (lf 1144052852273938496) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 108203214782563847118798918) (lf 6789068429939049660430) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552868493) (lf 3277145) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637904994319) (lf 786496) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695947) (lf 846754801915494414) (lf 1695947) (lf 1695947)) (node (lf 8389501005) (lf 846758099980615700) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256777031044749778950) (lf 11543830572) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 93091568025196665124454420) (lf 7527109338470707314718) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53331750412361) (lf 1022425978070679588) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783975) (lf 8560118002699601379364) (lf 17114783975) (lf 17114783975))) (node (node (lf 999903581552459918) (lf 95665028186119) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 105016045559963) (lf 1144009971320356910) (lf 105016045559963) (lf 105016045559963)) (node (lf 1818778) (lf 1022435875420307518) (lf 1818778) (lf 1818778)) (node (lf 141304291885304) (lf 7674737350748855124028) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 204807) (lf 3178809) (lf 204807) (lf 204807)) (node (lf 3959775243) (lf 113261241024556) (lf 3959775243) (lf 3959775243)) (node (lf 8412634141899923931268) (lf 9371981930616901648462) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498697) (lf 8191048001141289992206) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 113811198828687) (lf 3359079) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105904783) (lf 117661569302606) (lf 105015105904783) (lf 105015105904783)) (node (lf 112713566560397) (lf 1022413882368851988) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 6789140491931134230550) (lf 7449927759) (lf 7449927759))) (node (node (lf 5973155865) (lf 13825531982) (lf 5973155865) (lf 5973155865)) (node (lf 12819308723) (lf 8486529181489698734110) (lf 12819308723) (lf 12819308723)) (node (lf 14564237461) (lf 1022439172344627238) (lf 14564237461) (lf 14564237461)) (node (lf 136905775456441) (lf 6936804530807277813808) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2617548835) (lf 136348502523968) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860077) (lf 1144013269855109172) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418591) (lf 972891875365814352) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260681) (lf 8191246185913173721150) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187973) (lf 3522881) (lf 1187973) (lf 1187973)) (node (lf 33538393350157) (lf 125356003328046) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486430125394151096454) (lf 9298276031209849946212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1049465172316979368) (lf 7674692289463813898254) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5436219409) (lf 3457393) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446953) (lf 15435874400) (lf 62126769446953) (lf 62126769446953)) (node (lf 61029271347279) (lf 1022413882503069718) (lf 61029271347279) (lf 61029271347279)) (node (lf 13577312605488242360368) (lf 1153024868766679062) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12550660251) (lf 16644104312) (lf 12550660251) (lf 12550660251)) (node (lf 855785096216887446) (lf 94565516967980) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122610110881991) (lf 140749300523056) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088513050675347548) (lf 882802290162434096) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125905692565667) (lf 1144027564110495822) (lf 125905692565667) (lf 125905692565667)) (node (lf 1564735) (lf 927843784262795322) (lf 1564735) (lf 1564735)) (node (lf 6510338137) (lf 127558583386204) (lf 6510338137) (lf 6510338137)) (node (lf 3227925) (lf 8191291226307494019142) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 1153043563685855302) (lf 155653)) (node (lf 8412490009117514285188) (lf 1144031962022789206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956079) (lf 1135009369001033786) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510288977) (lf 7674485122781442850828) (lf 6510288977) (lf 6510288977))) (node (node (lf 1646745) (lf 3260741) (lf 1646745) (lf 1646745)) (node (lf 90673421238059478307651596) (lf 139649654702126) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528773) (lf 1135043453861691504) (lf 4899528773) (lf 4899528773)) (node (lf 893027) (lf 7674728318260832927758) (lf 893027) (lf 893027))) (node (node (lf 14026940557) (lf 3473779) (lf 14026940557) (lf 14026940557)) (node (lf 97318524526761) (lf 126459138850916) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232104501263) (lf 1022424877619511318) (lf 52232104501263) (lf 52232104501263)) (node (lf 974947) (lf 8191237156723686408214) (lf 974947) (lf 974947))) (node (node (lf 2080595991) (lf 17046683655) (lf 2080595991) (lf 2080595991)) (node (lf 1107989973884518550) (lf 1144008871808729132) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804250415255) (lf 1022425979412856888) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224653501) (lf 936845485690978352) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1335431) (lf 3195173) (lf 1153049062452035672) (lf 1335431)) (node (lf 8486285992611741450374) (lf 126451354222599) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1144019321196232862) (lf 139646433230912) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 107598678076771388835266596) (lf 7674692288364302270476) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13624270987) (lf 3178833) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 117660227125306) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012101) (lf 124803965747212) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 6936714443421567451156) (lf 1859755) (lf 1859755))) (node (node (lf 10182836929063844724740) (lf 3359103) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550824099) (lf 7895981169550786134046) (lf 12550824099) (lf 12550824099)) (node (lf 131405532684431) (lf 1022435873004388378) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023543) (lf 7969930273233320935450) (lf 2023543) (lf 2023543))) (node (node (lf 122606218076311) (lf 783720902222528556) (lf 122606218076311) (lf 122606218076311)) (node (lf 136901614280857) (lf 927837187193028654) (lf 136901614280857) (lf 136901614280857)) (node (lf 12691900403601495359512) (lf 1022435875286089788) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304358887615) (lf 7969930289725995352120) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1613957) (lf 3408175) (lf 1613957) (lf 1613957)) (node (lf 11879653541) (lf 125354929586206) (lf 11879653541) (lf 11879653541)) (node (lf 13624729795) (lf 1026932871938179148) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 6789077437138304417806) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 918828891648401540) (lf 3342685) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943850287122137102) (lf 16912449600) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388921869) (lf 936826794463068174) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676909) (lf 8560226080294565445652) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429708439) (lf 12080685108) (lf 14429708439) (lf 14429708439)) (node (lf 103915996995733) (lf 918821191845249054) (lf 103915996995733) (lf 103915996995733)) (node (lf 62127843418129) (lf 140752723410980) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023639) (lf 8560226089090658467876) (lf 2023639) (lf 2023639))) (node (node (lf 4362330129) (lf 102263641604154) (lf 4362330129) (lf 4362330129)) (node (lf 855787295844221098) (lf 98962489475124) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1567320846489067596) (lf 1022431477776384068) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 3162371) (lf 8560226102284798001212) (lf 3162371) (lf 3162371)))) (node (node (node (lf 204817) (lf 3326265) (lf 204817) (lf 204817)) (node (lf 11745452195) (lf 11543642156) (lf 11745452195) (lf 11745452195)) (node (lf 56630687948871) (lf 1035953265466703968) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227529) (lf 8560027918612425900046) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7600842271574514024582) (lf 3228009) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781505959783715651750) (lf 136353267253326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062963875027697860) (lf 1022424877485293588) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114718439) (lf 7010555464011580047382) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563877013) (lf 786439) (lf 14563877013) (lf 14563877013)) (node (lf 16577454265) (lf 9372062969021915398174) (lf 16577454265) (lf 16577454265)) (node (lf 1605780) (lf 1022420481317765168) (lf 1605780) (lf 1605780)) (node (lf 136904835801273) (lf 7010609521500759752752) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013838499) (lf 927853682484691020) (lf 12013838499) (lf 12013838499)) (node (lf 11658630518499585720364) (lf 1035926877858742324) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 17114587343) (lf 114357464432720) (lf 17114587343) (lf 17114587343)) (node (lf 3244301) (lf 972881979291402302) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3326231) (lf 8560262142076933308496) (lf 155659)) (node (lf 1368103) (lf 126450683084807) (lf 1368103) (lf 1368103)) (node (lf 69823216705567) (lf 1026932871938015296) (lf 69823216705567) (lf 69823216705567)) (node (lf 843875) (lf 7674521151578461880332) (lf 843875) (lf 843875))) (node (node (lf 1006739467) (lf 3211591) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511147) (lf 113261777895476) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436416069) (lf 1022401787203895308) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 8191291195521168441358) (lf 909355) (lf 909355))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 97318457409680) (lf 139653278580836) (lf 97318457409680) (lf 97318457409680)) (node (lf 100949364644900102929432590) (lf 124804636835862) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 679987) (lf 7969930271034297679894) (lf 679987) (lf 679987))) (node (node (lf 2080563215) (lf 86870478815262) (lf 2080563215) (lf 2080563215)) (node (lf 66524279119913) (lf 8412526041208705155118) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108007568621101254) (lf 1022439173552586808) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140754468831420) (lf 8191327243009885143088) (lf 140754468831420) (lf 140754468831420)))) (node (node (node (lf 1597579) (lf 3162407) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 139646903238768) (lf 3825541159) (lf 3825541159)) (node (lf 35738356228145) (lf 1144039658134208576) (lf 35738356228145) (lf 35738356228145)) (node (lf 1062977070778040516) (lf 8191237151226128269324) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1155085) (lf 3293521) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 12483166266) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 1022398488803180558) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 6936768486617095995412) (lf 7584194661) (lf 7584194661))) (node (node (lf 12147925139) (lf 3473791) (lf 12147925139) (lf 12147925139)) (node (lf 33538930286629) (lf 7527055295275178770462) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781587041621250719886) (lf 140752723329050) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800679) (lf 1153049058291286042) (lf 8523800679) (lf 8523800679))) (node (node (lf 105014031999119) (lf 1035922479140667399) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576050203) (lf 95665028595758) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885015) (lf 1044959920737026108) (lf 16711885015) (lf 16711885015)) (node (lf 1153061708850118878) (lf 8191327247407931654200) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 319495) (lf 3244337) (lf 319495) (lf 319495)) (node (lf 15637815465) (lf 138549069316126) (lf 15637815465) (lf 15637815465)) (node (lf 97926681079912863791333380) (lf 8486529206778466173004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 675618015605342222) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370651179753903570950) (lf 3473761) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015240155303) (lf 13690994764) (lf 105015240155303) (lf 105015240155303)) (node (lf 59929625468997) (lf 1022439170734014478) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135037413527748780) (lf 6493947550754970746902) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3825410071) (lf 524293) (lf 3825410071) (lf 3825410071)) (node (lf 101716973625493) (lf 9150512888952648220702) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912858316945) (lf 1022420480646676518) (lf 114912858316945) (lf 114912858316945)) (node (lf 13872496543863466164280) (lf 1153018272770555942) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1297071879068254224) (lf 113258757996608) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 855786745484361882) (lf 927840485727911988) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701911) (lf 140752723673156) (lf 69825498701911) (lf 69825498701911)) (node (lf 3416479) (lf 1153040264479834172) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598041) (lf 3473723) (lf 598041) (lf 598041)) (node (lf 12550758539) (lf 98967723868206) (lf 12550758539) (lf 12550758539)) (node (lf 98531217821735768159698950) (lf 1144040757645852768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835916005) (lf 7674638246268285353998) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288473615) (lf 3359083) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 125358687682646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062962225558880396) (lf 124804502618132) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718383) (lf 7674674279463350894614) (lf 17114718383) (lf 17114718383))) (node (node (lf 1270031589404983306) (lf 15435874311) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12819259559) (lf 9371729710346070769708) (lf 12819259559) (lf 12819259559)) (node (lf 52232775720983) (lf 1022431476434206768) (lf 52232775720983) (lf 52232775720983)) (node (lf 1121531562716496056) (lf 7674701315354766327856) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 55528894308389) (lf 963883579015348302) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971885) (lf 963872580610555962) (lf 139100905971885) (lf 139100905971885)) (node (lf 122609976598687) (lf 140752723771472) (lf 122609976598687) (lf 122609976598687)) (node (lf 3211535) (lf 1153049060707205182) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3277083) (lf 140751447752784) (lf 548883)) (node (lf 10847144907794660253702) (lf 9060614240) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 17114325179) (lf 1135019264605519936) (lf 17114325179) (lf 17114325179)) (node (lf 1892579) (lf 7231916387398939181068) (lf 1892579) (lf 1892579))) (node (node (lf 1812062219) (lf 3375437) (lf 1812062219) (lf 1812062219)) (node (lf 97318390243469) (lf 126455917625396) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047094345) (lf 1022418279878557708) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 140747018567694) (lf 1958125) (lf 1958125))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 139653412798566) (lf 3959857203) (lf 3959857203)) (node (lf 114912858267791) (lf 1022407285701640218) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859763) (lf 140747555438614) (lf 1859763) (lf 1859763))) (node (node (lf 6375596047) (lf 963857190736281630) (lf 6375596047) (lf 6375596047)) (node (lf 11511308765289616048152) (lf 95663954591790) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1108007568553853078) (lf 1022421581634715708) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14093884496544902529118) (lf 1153043562209460272) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 95668115193886) (lf 7046766629) (lf 7046766629)) (node (lf 4362575929) (lf 139646433361984) (lf 4362575929) (lf 4362575929)) (node (lf 1062975421309026468) (lf 140746884349964) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9887797121270329483268) (lf 3178841) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941189349391) (lf 13690830912) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679563) (lf 1022408384407977998) (lf 1679563) (lf 1679563)) (node (lf 8389501029) (lf 828743701471100948) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256524826167014998022) (lf 10603446277) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 93089501971846011145191444) (lf 7527082316872943042590) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 846766896543399972) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 8560081973902582349860) (lf 16712130791) (lf 16712130791))) (node (node (lf 855771350710796430) (lf 95666571837486) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94905178115550791936065562) (lf 9150611976940543574062) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117012018962432152) (lf 1022424880303865918) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1148553160883421374) (lf 1153025970828460092) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1368199) (lf 3391797) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 102266124582956) (lf 3959791659) (lf 3959791659)) (node (lf 15369543875) (lf 1026933971449806926) (lf 15369543875) (lf 15369543875)) (node (lf 1908841) (lf 6789095451536813932558) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3391845) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458762415) (lf 136353133035596) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947084) (lf 1022401787740766228) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211023) (lf 7674539171474529533974) (lf 7584211023) (lf 7584211023))) (node (node (lf 5972893717) (lf 13691314252) (lf 5972893717) (lf 5972893717)) (node (lf 828761849185206420) (lf 1026907583170740254) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 114912791199888) (lf 1022431475763118118) (lf 114912791199888) (lf 114912791199888)) (node (lf 141303956299993) (lf 8191291208715307974694) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10625756967207314849808) (lf 9060614208) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 68723839311931) (lf 1035926877187604532) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701855) (lf 1022439174492110918) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178761) (lf 1153049060572987452) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253511) (lf 3375425) (lf 1253511) (lf 1253511)) (node (lf 33538124898317) (lf 113261375242286) (lf 33538124898317) (lf 33538124898317)) (node (lf 127008023044291) (lf 9298194966416557129828) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835899561) (lf 7674674275065304383502) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5435957261) (lf 3375473) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446959) (lf 138552827412566) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523139599) (lf 1022401787874983958) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488510992464) (lf 1153022669743390742) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671579283) (lf 1106032) (lf 10671579283) (lf 10671579283)) (node (lf 16577454247) (lf 1144008871808335916) (lf 16577454247) (lf 16577454247)) (node (lf 65426780905495) (lf 1044959919931719728) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007675) (lf 8560145030894435418160) (lf 1007675) (lf 1007675))) (node (node (lf 88255274414891845003001860) (lf 113257214492679) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 138551150198956) (lf 7600977394952135344186) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332690051161) (lf 1044959922616074328) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326223) (lf 1153049061109858372) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 999917870841036888) (lf 1204357)) (node (lf 11745419427) (lf 1035953267547095140) (lf 11745419427) (lf 11745419427)) (node (lf 12819226783) (lf 125351037239360) (lf 12819226783) (lf 12819226783)) (node (lf 57731139018789) (lf 7674674273965792755724) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11476770955) (lf 3408207) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 139650057355316) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564270279) (lf 1022424876948422668) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 6789077440436839301140) (lf 1958115) (lf 1958115))) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 138555109113976) (lf 12148170899) (lf 12148170899)) (node (lf 122609439695047) (lf 846761398985261082) (lf 122609439695047) (lf 122609439695047)) (node (lf 8121131061) (lf 1153018271965249562) (lf 8121131061) (lf 8121131061))) (node (node (lf 52231030431771) (lf 1116979578067157022) (lf 52231030431771) (lf 52231030431771)) (node (lf 16711622837) (lf 7600977388355065577518) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348761) (lf 1022425979681292348) (lf 53332287348761) (lf 53332287348761)) (node (lf 115457101795695841518534718) (lf 1153024871048380472) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 565253) (lf 3440941) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 112160789856286) (lf 11342766245) (lf 11342766245)) (node (lf 1597507) (lf 927853679867445324) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 6936642382528994508814) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 774698310208405636) (lf 3293529) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770743823) (lf 15301640256) (lf 34637770743823) (lf 34637770743823)) (node (lf 13893197963) (lf 1022420479036063758) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 8560136008302017871892) (lf 8389500973) (lf 8389500973))) (node (node (lf 14429659287) (lf 11677319173) (lf 14429659287) (lf 14429659287)) (node (lf 103916265447603) (lf 837756399626174494) (lf 103916265447603) (lf 103916265447603)) (node (lf 62127843434569) (lf 1022431475628900388) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114783959) (lf 7674692301558441803812) (lf 17114783959) (lf 17114783959))) (node (node (lf 999903581552427150) (lf 98965106720820) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 103916399648923) (lf 837768491032854580) (lf 103916399648923) (lf 103916399648923)) (node (lf 14899822746) (lf 999903577525436478) (lf 14899822746) (lf 14899822746)) (node (lf 141304291885304) (lf 1153030368875036732) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 335879) (lf 3211577) (lf 335879) (lf 335879)) (node (lf 11745468587) (lf 117659287601196) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 1144027563506401358) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 8559982882616152113166) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6420178585566483398790) (lf 3408231) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 13825212494) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323589) (lf 1022418280415428628) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 738672808435154966) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268893333) (lf 14362001413) (lf 10268893333) (lf 10268893333)) (node (lf 12416606375) (lf 9150611968144450551838) (lf 12416606375) (lf 12416606375)) (node (lf 1769668) (lf 1044959919260631078) (lf 1769668) (lf 1769668)) (node (lf 136905775325369) (lf 7674674293757002055728) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2886000675) (lf 138547525812288) (lf 2886000675) (lf 2886000675)) (node (lf 35738221977645) (lf 8486529193584326639668) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364353055) (lf 1022435876628267088) (lf 69825364353055) (lf 69825364353055)) (node (lf 3293449) (lf 7969930293024530235454) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253521) (lf 3547567) (lf 1253521) (lf 1253521)) (node (lf 59926672416781) (lf 126455514972206) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 9372063007504822370404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150634525732254580904) (lf 1153024868229808142) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9731956877) (lf 3482023) (lf 9731956877) (lf 9731956877)) (node (lf 62126769446929) (lf 917600) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232238784527) (lf 1022418280549646358) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312604388730732592) (lf 7674701301061115166742) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550627475) (lf 16912449543) (lf 12550627475) (lf 12550627475)) (node (lf 1107989974287270054) (lf 1144008871808598060) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804653084887) (lf 846777891659677752) (lf 135804653084887) (lf 135804653084887)) (node (lf 14020088513050675347516) (lf 1153029268558086192) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99517413531813) (lf 117656670437462) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356244527) (lf 927843785336537146) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510338129) (lf 17181728860) (lf 6510338129) (lf 6510338129)) (node (lf 3277077) (lf 1153035867104346182) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90119) (lf 3227927) (lf 1153049061244076102) (lf 90119)) (node (lf 8412526037914533249156) (lf 1144031962157006934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823350956063) (lf 1144016568389992506) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 1152999579327774732) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1646761) (lf 3293509) (lf 1646761) (lf 1646761)) (node (lf 90673421238057828838834188) (lf 102266661453876) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436416071) (lf 1022395190134030348) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 7674737325460087685134) (lf 893003) (lf 893003))) (node (node (lf 14027202705) (lf 3252619) (lf 14027202705) (lf 14027202705)) (node (lf 97318524526737) (lf 15301738596) (lf 97318524526737) (lf 97318524526737)) (node (lf 61028197523471) (lf 1022425977131155478) (lf 61028197523471) (lf 61028197523471)) (node (lf 974899) (lf 7674737329858134196246) (lf 974899) (lf 974899))) (node (node (lf 2080595983) (lf 17046757502) (lf 2080595983) (lf 2080595983)) (node (lf 1515577) (lf 7527082325669036064814) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 1022431476971077688) (lf 122609976533143) (lf 122609976533143)) (node (lf 17181941996) (lf 8191291214212866113584) (lf 17181941996) (lf 17181941996)))) (node (node (node (lf 1597575) (lf 3227941) (lf 140752387293276) (lf 1597575)) (node (lf 1384489) (lf 1144040758115811430) (lf 1384489) (lf 1384489)) (node (lf 35738356260921) (lf 1035953265466703936) (lf 35738356260921) (lf 35738356260921)) (node (lf 130307766132933) (lf 8560136003903971360780) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11476885643) (lf 3211601) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 12483035194) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564335817) (lf 1022439170599796748) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 7674584206371291693076) (lf 1663147) (lf 1663147))) (node (node (lf 1243006692703223812) (lf 3383707) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12550824083) (lf 8486276979910565527582) (lf 12550824083) (lf 12550824083)) (node (lf 131406606491791) (lf 124804905271322) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523817079) (lf 8191291202118238208026) (lf 8523817079) (lf 8523817079))) (node (node (lf 105014032031887) (lf 94567060209708) (lf 105014032031887) (lf 105014032031887)) (node (lf 1116994424494424216) (lf 8412643134799017001006) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103972048137830297584074776) (lf 103360737542204) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304358756543) (lf 8191291218610912624696) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1105927) (lf 3457327) (lf 1105927) (lf 1105927)) (node (lf 12416524453) (lf 126454441230366) (lf 12416524453) (lf 12416524453)) (node (lf 1017924579749298371) (lf 1035940071327137868) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 128108608413863) (lf 7010438366023221690382) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 17046683712) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132727140421) (lf 1022431474152505358) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484301) (lf 1153035863748902932) (lf 16980484301) (lf 16980484301))) (node (node (lf 7895918115861830975622) (lf 12080701492) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 99517816152213) (lf 9298077834343338311710) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192777) (lf 1022413883576811558) (lf 62128917192777) (lf 62128917192777)) (node (lf 2039929) (lf 1153035864822644772) (lf 2039929) (lf 2039929))) (node (node (lf 6510092319) (lf 927843786880041018) (lf 6510092319) (lf 6510092319)) (node (lf 855787295844221082) (lf 1144013269854847028) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1567320846489067596) (lf 1022435875822960708) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 3195139) (lf 1153035866433257532) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335889) (lf 3359035) (lf 335889) (lf 335889)) (node (lf 12550791339) (lf 136350985551916) (lf 12550791339) (lf 12550791339)) (node (lf 98530627489893313900199942) (lf 125351842578528) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 7674593210272011567118) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187857) (lf 3260777) (lf 1187857) (lf 1187857)) (node (lf 8781442908838841073806) (lf 138552290541646) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 936861435992506508) (lf 1022425976996937748) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040911055) (lf 7674638250666331865110) (lf 16040911055) (lf 16040911055))) (node (node (lf 14564139161) (lf 1106016) (lf 14564139161) (lf 14564139161)) (node (lf 12416508055) (lf 783720899605282860) (lf 12416508055) (lf 12416508055)) (node (lf 1761367) (lf 855780692867924016) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186392) (lf 7674692308155511570480) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 11476983971) (lf 1026932874287022156) (lf 11476983971) (lf 11476983971)) (node (lf 103916399665325) (lf 9371981916323250487348) (lf 103916399665325) (lf 103916399665325)) (node (lf 14966972575) (lf 1022439175163199568) (lf 14966972575) (lf 14966972575)) (node (lf 3260685) (lf 1153040264614051902) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286731) (lf 3162395) (lf 1153040265822011472) (lf 286731)) (node (lf 10846892702916925472774) (lf 126452897726560) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 69823216607263) (lf 1035940071326974016) (lf 69823216607263) (lf 69823216607263)) (node (lf 811075) (lf 8191029985643268849676) (lf 811075) (lf 811075))) (node (node (lf 1812045835) (lf 3260743) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292621) (lf 117659824472116) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286981) (lf 1022407284762116108) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 1153035863346249742) (lf 811051) (lf 811051))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 97318457376912) (lf 15435956326) (lf 97318457376912) (lf 97318457376912)) (node (lf 100949364644899552838074382) (lf 1022439171270885398) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 111830139851395718072385586) (lf 936831192039817238) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4228112407) (lf 918821194462494750) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119897) (lf 837765192497971246) (lf 66524279119897) (lf 66524279119897)) (node (lf 999917878962077846) (lf 1044959920468590648) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 16980476092) (lf 1153040263674527792) (lf 16980476092) (lf 16980476092)))) (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 139646433361927) (lf 7046766631) (lf 7046766631)) (node (lf 4362592313) (lf 126451354222656) (lf 4362592313) (lf 4362592313)) (node (lf 1062977070778040484) (lf 1153029266142167052) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 9887652990688889487364) (lf 3342673) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488437388) (lf 136351925076026) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302231115) (lf 1022399588314824718) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 7674638249566820237332) (lf 8389533805) (lf 8389533805))) (node (node (lf 12147957909) (lf 3506559) (lf 12147957909) (lf 12147957909)) (node (lf 33538930286613) (lf 7600842271570151194654) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781650092566125297806) (lf 1022408385884373028) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523800663) (lf 6789194542823244169252) (lf 8523800663) (lf 8523800663))) (node (node (lf 122606218043535) (lf 94565516541959) (lf 122606218043535) (lf 122606218043535)) (node (lf 94905178124558541550665770) (lf 1144009971320225838) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384921) (lf 140750105632828) (lf 14564384921) (lf 14564384921)) (node (lf 1153061708850118846) (lf 1153043562746331192) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 581639) (lf 3260721) (lf 581639) (lf 581639)) (node (lf 15637881001) (lf 139648580960286) (lf 15637881001) (lf 15637881001)) (node (lf 11953940559313576148996) (lf 9150611993433217990732) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8781695141208057757862) (lf 8191029986742780477454) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81605370723237347941498886) (lf 3490145) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 125358016593996) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132458639373) (lf 1044959917650018318) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 6789095455934860443670) (lf 1957999) (lf 1957999))) (node (node (lf 5972893719) (lf 524295) (lf 5972893719) (lf 5972893719)) (node (lf 103915996881045) (lf 963857188119035934) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912791199944) (lf 1022421580158320678) (lf 114912791199944) (lf 114912791199944)) (node (lf 13872496543863466033208) (lf 8560118003799113007142) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1297089471254298640) (lf 125353386082368) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 1548349) (lf 8486430114392524308532) (lf 1548349) (lf 1548349)) (node (lf 53332690001951) (lf 1022431477910601798) (lf 53332690001951) (lf 53332690001951)) (node (lf 3514795) (lf 999902477678247996) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598057) (lf 3522875) (lf 598057) (lf 598057)) (node (lf 1417261) (lf 102266258800686) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 139646433362016) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659625) (lf 8191147080333092323342) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5435957263) (lf 3391851) (lf 5435957263) (lf 5435957263)) (node (lf 1450033) (lf 126458199326806) (lf 1450033) (lf 1450033)) (node (lf 1062963875027648652) (lf 1022439171136667668) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16040714415) (lf 828744800982728726) (lf 16040714415) (lf 16040714415))) (node (node (lf 1270046982769172498) (lf 15436144742) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 12819259543) (lf 837764092986343468) (lf 12819259543) (lf 12819259543)) (node (lf 48934106488855) (lf 1022435874480783408) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058409375531192) (lf 7969849220534656024624) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 55528894341157) (lf 113258623926350) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916332548268) (lf 102261024358458) (lf 103916332548268) (lf 103916332548268)) (node (lf 140202699579551) (lf 140751448006736) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244303) (lf 8191291225207982391364) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548899) (lf 3178785) (lf 8560289163674697580624) (lf 548899)) (node (lf 10847144907794593103878) (lf 139646903238752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 105015911243935) (lf 113256140750912) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859779) (lf 7674638245168773726220) (lf 1859779) (lf 1859779))) (node (node (lf 2885902347) (lf 3391821) (lf 2885902347) (lf 2885902347)) (node (lf 130304007577765) (lf 12080513076) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047159881) (lf 846753702403866636) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 1153043559927758862) (lf 1941731) (lf 1941731))) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (node (lf 1482931) (lf 16643981424) (lf 1482931) (lf 1482931)) (node (lf 131406606508239) (lf 1022408385213284378) (lf 131406606508239) (lf 131406606508239)) (node (lf 16510632114) (lf 8560289131788860375062) (lf 16510632114) (lf 16510632114))) (node (node (lf 6375858207) (lf 86870344859678) (lf 6375858207) (lf 6375858207)) (node (lf 11511308769138242289688) (lf 1026916379263500334) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1777753) (lf 882808887701962812) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 1153049059767681072) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 106501) (lf 3326247) (lf 106501) (lf 106501)) (node (lf 3825606697) (lf 98966650126366) (lf 3825606697) (lf 3825606697)) (node (lf 4362575921) (lf 1135043453861691456) (lf 4362575921) (lf 4362575921)) (node (lf 1892455) (lf 1153043559793541132) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 3211609) (lf 95117487743115) (lf 95117487743115)) (node (lf 34637904994343) (lf 13825065024) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758980235) (lf 1022413881966198798) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 8560117993903508357140) (lf 7315693645) (lf 7315693645))) (node (node (lf 84023517438318590189256710) (lf 10603446279) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337380) (lf 8412526032412612132894) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412365) (lf 1022420480512458788) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130775) (lf 1153018272636338212) (lf 16712130775) (lf 16712130775))) (node (node (lf 999886538786652302) (lf 927837189810274350) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 94905178124557991190806554) (lf 1035923579323858990) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14966939803) (lf 936853182742134846) (lf 14966939803) (lf 14966939803)) (node (lf 141304359002361) (lf 8560172059089269456956) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1630343) (lf 3424565) (lf 1630343) (lf 1630343)) (node (lf 3959808043) (lf 11543248940) (lf 3959808043) (lf 3959808043)) (node (lf 13758963909) (lf 1144027563506270286) (lf 13758963909) (lf 13758963909)) (node (lf 62129454243941) (lf 7010456380421731205134) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113810124955787) (lf 3424613) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403519221903) (lf 138552156323916) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 1022407285298987028) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584210991) (lf 8191048005539336503318) (lf 7584210991) (lf 7584210991))) (node (node (lf 466969) (lf 13825064965) (lf 466969) (lf 466969)) (node (lf 846776247694688404) (lf 86868935573534) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 114912791167120) (lf 1022435873809694758) (lf 114912791167120) (lf 114912791167120)) (node (lf 141303956299961) (lf 1153035864956862502) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1297089473536000016) (lf 136347495432197) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 33539064504365) (lf 98963563479092) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418639) (lf 1044959921408114758) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211529) (lf 7969885257028256448574) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384583) (lf 3408193) (lf 1384583) (lf 1384583)) (node (lf 33538393350181) (lf 117659421818926) (lf 33538393350181) (lf 33538393350181)) (node (lf 127008023109831) (lf 9371981942711529554020) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129425608) (lf 8560117990604973473806) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 401425) (lf 3408241) (lf 401425) (lf 401425)) (node (lf 62125695688721) (lf 139652339056726) (lf 62125695688721) (lf 62125695688721)) (node (lf 52232238784583) (lf 1022407285433204758) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510992432) (lf 7674692293861860409366) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 102815008776331) (lf 16643981317) (lf 102815008776331) (lf 102815008776331)) (node (lf 16577454231) (lf 918828888426643500) (lf 16577454231) (lf 16577454231)) (node (lf 103367511432038939215151126) (lf 140749300326448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 1153025970023153712) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044227608580) (lf 1135020364855738446) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1135011022429913260) (lf 918836585008037946) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510338141) (lf 140752723837016) (lf 6510338141) (lf 6510338141)) (node (lf 3178773) (lf 7969930297422576746566) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3293473) (lf 1044953867785830488) (lf 1597573)) (node (lf 127005338427555) (lf 1035953267681312868) (lf 127005338427555) (lf 127005338427555)) (node (lf 17114325167) (lf 126450683084864) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280644) (lf 828739303424589836) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13624254603) (lf 3440975) (lf 13624254603) (lf 13624254603)) (node (lf 103915460010125) (lf 12482773050) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012103) (lf 1022425976460066828) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 6936651393026784149524) (lf 1958091) (lf 1958091))) (node (node (lf 12013756563) (lf 3473789) (lf 12013756563) (lf 12013756563)) (node (lf 1532083) (lf 139654620758136) (lf 1532083) (lf 1532083)) (node (lf 113813078204559) (lf 1022424877887946778) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566565) (lf 1153022670011826202) (lf 8389566565) (lf 8389566565))) (node (node (lf 52228882882575) (lf 1134993976576671774) (lf 52228882882575) (lf 52228882882575)) (node (lf 16711622825) (lf 918829987938271278) (lf 16711622825) (lf 16711622825)) (node (lf 66526426882121) (lf 936852083230507068) (lf 66526426882121) (lf 66526426882121)) (node (lf 141304358953183) (lf 7674701319752812838968) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1155205) (lf 3457325) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 113260301500446) (lf 11879653543) (lf 11879653543)) (node (lf 4765294659) (lf 8412643151291691417676) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 5682272792713718054926) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 918813498284261508) (lf 3342681) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637770711055) (lf 15435874368) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663171) (lf 1022421578547707918) (lf 1663171) (lf 1663171)) (node (lf 7315497005) (lf 1153024868632461332) (lf 7315497005) (lf 7315497005))) (node (node (lf 10671546515) (lf 11678031918) (lf 10671546515) (lf 10671546515)) (node (lf 101716973740197) (lf 963857187447767070) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192783) (lf 1022435873675477028) (lf 62128917192783) (lf 62128917192783)) (node (lf 2089207) (lf 8560136017098110894116) (lf 2089207) (lf 2089207))) (node (node (lf 8191210140077751713934) (lf 918833289090400308) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399583387) (lf 8412553066105004310580) (lf 103916399583387) (lf 103916399583387)) (node (lf 1654938) (lf 1044959920871243838) (lf 1654938) (lf 1654938)) (node (lf 17249059068) (lf 7969930291925018607676) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 139269) (lf 3227961) (lf 139269) (lf 139269)) (node (lf 11611234467) (lf 11543511084) (lf 11611234467) (lf 11611234467)) (node (lf 47834058006599) (lf 9150611998930776129622) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243913) (lf 1153006176531857422) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7600770206283894702214) (lf 3424615) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131403384938639) (lf 125358150811726) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 846758100450377748) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 8191093041535610290198) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416393367) (lf 14362001415) (lf 12416393367) (lf 12416393367)) (node (lf 12416606359) (lf 9150620975343705309214) (lf 12416606359) (lf 12416606359)) (node (lf 14497120404) (lf 140752723427366) (lf 14497120404) (lf 14497120404)) (node (lf 141303956185305) (lf 7969822198936891752496) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3422871587) (lf 139646432968709) (lf 3422871587) (lf 3422871587)) (node (lf 68723839311925) (lf 1026919678603984948) (lf 68723839311925) (lf 68723839311925)) (node (lf 14967038159) (lf 972891876976427088) (lf 14967038159) (lf 14967038159)) (node (lf 3326217) (lf 936853182272372798) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384593) (lf 3178821) (lf 1384593) (lf 1384593)) (node (lf 33538124849165) (lf 11677859886) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466157489772093574) (lf 1135033558256975974) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1117020816129196200) (lf 7674701296663068655630) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11879456911) (lf 3506545) (lf 11879456911) (lf 11879456911)) (node (lf 91880723694654925561987088) (lf 16643981408) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232104534087) (lf 846759199962005526) (lf 52232104534087) (lf 52232104534087)) (node (lf 974965) (lf 8191210135125922136086) (lf 974965) (lf 974965))) (node (node (lf 12550627467) (lf 16912539772) (lf 12550627467) (lf 12550627467)) (node (lf 1107989974287270038) (lf 9371972904725949218860) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610110881943) (lf 1022420481854636088) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020088513050675216444) (lf 7674737344151785357360) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125905692598437) (lf 117656804655190) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244511) (lf 1026922976333529146) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332555800657) (lf 1044959923018727518) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293461) (lf 8191327255104513048646) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155655) (lf 3277079) (lf 972891874896052304) (lf 155655)) (node (lf 8412526040113556504708) (lf 125351037239303) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638576082975) (lf 1144016568390123578) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859683) (lf 6051207673089068548108) (lf 1859683) (lf 1859683))) (node (node (lf 7379454317793767374980) (lf 3342661) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238059478307602444) (lf 12080119860) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5973286983) (lf 1022398488668962828) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 1153030365788028942) (lf 892971) (lf 892971))) (node (node (lf 936845489248256140) (lf 3375481) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 797232803100295312) (lf 136354743648356) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100949364644900102929465414) (lf 1022431474689376278) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811091) (lf 891795195766030358) (lf 811091) (lf 811091))) (node (node (lf 4228112411) (lf 810734803405406238) (lf 4228112411) (lf 4228112411)) (node (lf 35737953542185) (lf 7600869301964008489006) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804653068439) (lf 1022435875017654328) (lf 135804653068439) (lf 135804653068439)) (node (lf 140754468831420) (lf 1153035865627951152) (lf 140754468831420) (lf 140754468831420)))) (node (node (node (lf 1204363) (lf 3260709) (lf 140753058463836) (lf 1204363)) (node (lf 2751782949) (lf 1144040758250029158) (lf 2751782949) (lf 2751782949)) (node (lf 35738356260913) (lf 125351842578496) (lf 35738356260913) (lf 35738356260913)) (node (lf 130307766132901) (lf 1153024868095590412) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13624369291) (lf 3244369) (lf 13624369291) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 125356808634426) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638077641) (lf 1044959917515800588) (lf 15638077641) (lf 15638077641)) (node (lf 1071986468854513834) (lf 738671708923527188) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 10182836929063844724740) (lf 3408255) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482805) (lf 9371720695450234617886) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297862) (lf 1022439171539320858) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 1153035864151556122) (lf 8121147495) (lf 8121147495))) (node (node (lf 122606218076303) (lf 918828887084204039) (lf 122606218076303) (lf 122606218076303)) (node (lf 1531963) (lf 9371873826633658515502) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987383320) (lf 999902478013808700) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 140204310257855) (lf 8560226100085774745656) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 122887) (lf 3178801) (lf 122887) (lf 122887)) (node (lf 15637749925) (lf 10604118046) (lf 15637749925) (lf 15637749925)) (node (lf 1613893) (lf 112157703012428) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 7305586271203111387150) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 43433863667727) (lf 3375457) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155307) (lf 113263388508236) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535388872717) (lf 1022435872199081998) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484269) (lf 1153043560330412052) (lf 16980484269) (lf 16980484269))) (node (node (lf 1677910037) (lf 12483338298) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447589) (lf 927828391100006430) (lf 103916265447589) (lf 103916265447589)) (node (lf 101553310987325458780586000) (lf 1022418281623388198) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 66527500640313) (lf 6789194543922755797030) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6510092313) (lf 102262098051079) (lf 6510092313) (lf 6510092313)) (node (lf 855787295844155546) (lf 7600977391653600460852) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1826911) (lf 124807723843652) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 972880879779774524) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598033) (lf 3391803) (lf 598033) (lf 598033)) (node (lf 11745452171) (lf 138550008840236) (lf 11745452171) (lf 11745452171)) (node (lf 98531217785703672605851654) (lf 1144039658134208608) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 1153012773601722382) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1140973581) (lf 3309929) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651726) (lf 139651802185806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 1022431474555158548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 8191147084731138834454) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 15301640199) (lf 1269787) (lf 1269787)) (node (lf 16577405095) (lf 8412499018511429255212) (lf 16577405095) (lf 16577405095)) (node (lf 48934106587207) (lf 1022424879364341808) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315186360) (lf 8191201142220318539824) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8338730055520019054755) (lf 112157702848519) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139100906021045) (lf 9372062981116543303732) (lf 139100906021045) (lf 139100906021045)) (node (lf 17114587295) (lf 1044959922079203408) (lf 17114587295) (lf 17114587295)) (node (lf 3326221) (lf 140750239793214) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548875) (lf 3195163) (lf 999913472794525776) (lf 548875)) (node (lf 88859811084653856798556166) (lf 8926396512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819325103) (lf 112157702848576) (lf 12819325103) (lf 12819325103)) (node (lf 811043) (lf 8560027917512914272268) (lf 811043) (lf 811043))) (node (node (lf 2885787659) (lf 3293511) (lf 2885787659) (lf 2885787659)) (node (lf 103915460059277) (lf 12080382004) (lf 103915460059277) (lf 103915460059277)) (node (lf 7047028805) (lf 1022408384273760268) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 8191327224318187470862) (lf 614443) (lf 614443))) (node (node (lf 5570207763) (lf 3473785) (lf 5570207763) (lf 5570207763)) (node (lf 97318323159184) (lf 136354877866086) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858300559) (lf 1044959918186889238) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023651) (lf 8191291199919214952470) (lf 2023651) (lf 2023651))) (node (node (lf 6375596055) (lf 927828393583034398) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023593) (lf 837765194645454894) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108007568621101206) (lf 140752723574840) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2089087) (lf 999895880608481328) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 139647037456496) (lf 3288670245) (lf 3288670245)) (node (lf 4362592305) (lf 1117019159478976576) (lf 4362592305) (lf 4362592305)) (node (lf 8707908163813707907236) (lf 8191291194421656813580) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9887797105876965343236) (lf 3424599) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1433647) (lf 138550948364346) (lf 1433647) (lf 1433647)) (node (lf 13893214411) (lf 1022401787338113038) (lf 13893214411) (lf 13893214411)) (node (lf 7584194637) (lf 1153018271562596372) (lf 7584194637) (lf 7584194637))) (node (node (lf 810731505810817156) (lf 3539327) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 7895990176750040891422) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125265038) (lf 1022413883442593828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798679) (lf 6936768495413189017636) (lf 7986798679) (lf 7986798679))) (node (node (lf 122608365592727) (lf 1144008871808172039) (lf 122608365592727) (lf 122608365592727)) (node (lf 94905178124558541550665754) (lf 8486529190285791756334) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885001) (lf 140752723607612) (lf 16711885001) (lf 16711885001)) (node (lf 1153061708849987774) (lf 1153049060304551992) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1171591) (lf 3309873) (lf 1171591) (lf 1171591)) (node (lf 1400875) (lf 95669054717996) (lf 1400875) (lf 1400875)) (node (lf 11953940561512800755716) (lf 9298185946023162839116) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076843046387410583718) (lf 1153003977508569102) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 96216999387275) (lf 3514795) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221927) (lf 126457528238156) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947140) (lf 140752723230734) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211047) (lf 7010456384819777716246) (lf 7584211047) (lf 7584211047))) (node (node (lf 204821) (lf 1105984) (lf 204821) (lf 204821)) (node (lf 846777897163571364) (lf 8412679154799943008286) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 941365585509941392) (lf 1022424878693253158) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496543862660726840) (lf 1153022670817132582) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1297089473536049176) (lf 126452897726528) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 35738222026805) (lf 9371873829932193398836) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701903) (lf 1022435875957178438) (lf 69825498701903) (lf 69825498701903)) (node (lf 3547567) (lf 140750105575484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014184452) (lf 3195197) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055131661) (lf 11677466670) (lf 26941055131661) (lf 26941055131661)) (node (lf 118211393151171) (lf 1144052852273938528) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835915945) (lf 8560081961807954444302) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 139277) (lf 3457387) (lf 139277) (lf 139277)) (node (lf 35737416622125) (lf 14362214486) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695823) (lf 1044959918052671508) (lf 1695823) (lf 1695823)) (node (lf 1144045712428351662) (lf 8191183113528157863958) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1270046982769172490) (lf 917509) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 12013854871) (lf 963864884029161516) (lf 12013854871) (lf 12013854871)) (node (lf 47834326425623) (lf 124806381666352) (lf 47834326425623) (lf 47834326425623)) (node (lf 1024123) (lf 855780692398161968) (lf 1024123) (lf 1024123))) (node (node (lf 88253503491431971867082756) (lf 113258758144078) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1135011022429913260) (lf 1026922976333267002) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 140202699514015) (lf 124809066020952) (lf 140202699514015) (lf 140202699514015)) (node (lf 3260687) (lf 1153035866970128452) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211553) (lf 1153043564356943952) (lf 77978150488493595035746308)) (node (lf 11745435815) (lf 139646433230855) (lf 11745435815) (lf 11745435815)) (node (lf 140200551866543) (lf 1144027563506122816) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 792710506405560332) (lf 1859747) (lf 1859747))) (node (node (lf 9597722763) (lf 3457357) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511117) (lf 136351522422836) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512069) (lf 1022420478901846028) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 1153049057485979662) (lf 1941707) (lf 1941707))) (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 16912449648) (lf 12550840499) (lf 12550840499)) (node (lf 122609573945487) (lf 1022413882771505178) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389599349) (lf 1153043560464629782) (lf 8389599349) (lf 8389599349))) (node (node (lf 17044242358287) (lf 1035914784774340638) (lf 17044242358287) (lf 17044242358287)) (node (lf 94300641436780481642561560) (lf 95665028333614) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 53332287348809) (lf 1022424880169648188) (lf 53332287348809) (lf 53332287348809)) (node (lf 14093884496544902398014) (lf 7674692312553558081592) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 172037) (lf 3375405) (lf 172037) (lf 172037)) (node (lf 7046832169) (lf 102265185058846) (lf 7046832169) (lf 7046832169)) (node (lf 4362543153) (lf 1144050653250650176) (lf 4362543153) (lf 4362543153)) (node (lf 57731273252903) (lf 1153049057351761932) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552835723) (lf 3227993) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189316623) (lf 14362001472) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893198019) (lf 1022418280012775438) (lf 13893198019) (lf 13893198019)) (node (lf 7315693613) (lf 7674692292762348781588) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256777027746147745798) (lf 10604306462) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93091568025198314593337364) (lf 837756396404949022) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843434573) (lf 1022424878559035428) (lf 62127843434573) (lf 62127843434573)) (node (lf 2040055) (lf 7674674287159932289060) (lf 2040055) (lf 2040055))) (node (node (lf 999903581552459926) (lf 1035923580867362862) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105016045559987) (lf 9150620984139798331438) (lf 105016045559987) (lf 105016045559987)) (node (lf 1818826) (lf 1022431477373730878) (lf 1818826) (lf 1818826)) (node (lf 141304291885304) (lf 1153029269363392572) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 139271) (lf 3473717) (lf 139271) (lf 139271)) (node (lf 3959775267) (lf 112161729380396) (lf 3959775267) (lf 3959775267)) (node (lf 15369609413) (lf 9150611994532729618510) (lf 15369609413) (lf 15369609413)) (node (lf 66527500755045) (lf 7305604285601620901902) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 113811198697611) (lf 3457381) (lf 113811198697611) (lf 113811198697611)) (node (lf 96218744414351) (lf 139651667968076) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 1022408384810631188) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 1153006177068728342) (lf 8523735143) (lf 8523735143))) (node (node (lf 729113) (lf 13825064967) (lf 729113) (lf 729113)) (node (lf 846777897163456660) (lf 1144001175227203614) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 114912656949392) (lf 124805710577702) (lf 114912656949392) (lf 114912656949392)) (node (lf 136905775456473) (lf 1153043561538371622) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1335331) (lf 136347495432199) (lf 1335331) (lf 1335331)) (node (lf 68723570860085) (lf 1135006070466150452) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232641437727) (lf 140752723689542) (lf 52232641437727) (lf 52232641437727)) (node (lf 3227913) (lf 891817185998585918) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646727) (lf 3473729) (lf 1646727) (lf 1646727)) (node (lf 26941055082509) (lf 11677728814) (lf 26941055082509) (lf 26941055082509)) (node (lf 7896134315035445444742) (lf 1135032458745348196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129425576) (lf 1153022669206519822) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 663569) (lf 3441009) (lf 663569) (lf 663569)) (node (lf 62126769446957) (lf 15301640288) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535523106831) (lf 1022408384944848918) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510795824) (lf 8191201127926667378710) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671579275) (lf 16643981319) (lf 10671579275) (lf 10671579275)) (node (lf 16577257623) (lf 9371873825534146887724) (lf 16577257623) (lf 16577257623)) (node (lf 103367511432038939215052822) (lf 140752723509296) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329235005) (lf 7674728336952530599984) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 99517413499043) (lf 1144027563976278094) (lf 99517413499043) (lf 99517413499043)) (node (lf 138551150149804) (lf 918836586081779770) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332690018385) (lf 124809468690524) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195157) (lf 936857580318883910) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3326241) (lf 140751984623704) (lf 1138823)) (node (lf 15503515811) (lf 125351842578439) (lf 15503515811) (lf 15503515811)) (node (lf 17114325151) (lf 136347495694400) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076773038304280612) (lf 8560117989505461846028) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10403045515) (lf 3457359) (lf 10403045515) (lf 10403045515)) (node (lf 130303739076749) (lf 112162668904506) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399365) (lf 1022431474018287628) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 8191029990041315360788) (lf 1958059) (lf 1958059))) (node (node (lf 801725406134829203) (lf 3506557) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1466531) (lf 139654889193596) (lf 1466531) (lf 1466531)) (node (lf 122609439694991) (lf 1022425977399590938) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389566517) (lf 1153024869035114522) (lf 8389566517) (lf 8389566517))) (node (node (lf 87421577519247) (lf 1144001175697211422) (lf 87421577519247) (lf 87421577519247)) (node (lf 16711622809) (lf 8412634127599762243630) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769417) (lf 1022431477239513148) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304358953151) (lf 7969849224932702535736) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1220741) (lf 3522861) (lf 1220741) (lf 1220741)) (node (lf 12416524455) (lf 117658348077086) (lf 12416524455) (lf 12416524455)) (node (lf 13356277955) (lf 9150512914241415659596) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 6051207674188580175886) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046280383705464964) (lf 3195229) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122169894) (lf 917568) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663115) (lf 1022424877082640398) (lf 1663115) (lf 1663115)) (node (lf 16980484325) (lf 7674737328758622568468) (lf 16980484325) (lf 16980484325))) (node (node (lf 118208171532435) (lf 11677319175) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973740181) (lf 1144001175226941470) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843418185) (lf 124805576359972) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781975) (lf 1153024869706203172) (lf 16577781975) (lf 16577781975))) (node (node (lf 4362330137) (lf 927840488345157684) (lf 4362330137) (lf 4362330137)) (node (lf 105015911276699) (lf 927840484519837748) (lf 105015911276699) (lf 105015911276699)) (node (lf 14899822746) (lf 140752723623998) (lf 14899822746) (lf 14899822746)) (node (lf 17249059064) (lf 936852082760745020) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 335877) (lf 3277113) (lf 335877) (lf 335877)) (node (lf 12550774955) (lf 125355869110316) (lf 12550774955) (lf 12550774955)) (node (lf 56630687899719) (lf 9150621006130030886998) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 6789140487533087719438) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7600842263877932630150) (lf 3457383) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458745999) (lf 126457662455886) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323533) (lf 1022420479438716948) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 8560027923010472411158) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563877015) (lf 14362402902) (lf 14563877015) (lf 14563877015)) (node (lf 12819308711) (lf 9371981904228622581790) (lf 12819308711) (lf 12819308711)) (node (lf 1769620) (lf 1022418282294476848) (lf 1769620) (lf 1769620)) (node (lf 141303956185273) (lf 8560118009296671146032) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11208532131) (lf 139646903238720) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311917) (lf 9298185932829023305780) (lf 68723839311917) (lf 68723839311917)) (node (lf 17114587351) (lf 114355853819984) (lf 17114587351) (lf 17114587351)) (node (lf 3178765) (lf 8191291221909447508030) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646737) (lf 3195205) (lf 1646737) (lf 1646737)) (node (lf 90671650296583557193433100) (lf 136351119769646) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466157489704943750) (lf 9298276032309361573990) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020815994978472) (lf 855762000700489742) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14026940559) (lf 3359091) (lf 14026940559) (lf 14026940559)) (node (lf 91882494649641645491159056) (lf 16912449632) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 43435743043599) (lf 1022420479572934678) (lf 43435743043599) (lf 43435743043599)) (node (lf 958563) (lf 1153025968278323222) (lf 958563) (lf 958563))) (node (node (lf 837756402512576650) (lf 17046683653) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1107986675349635222) (lf 9298194935630231552044) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804250415303) (lf 1022421581366280248) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050138345532) (lf 1153030368069730352) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125906229502117) (lf 117656670568534) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956091) (lf 1035930175722487866) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321753) (lf 140752723886174) (lf 6510321753) (lf 6510321753)) (node (lf 3326229) (lf 999907975236386886) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p38370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24443f480caa36f1b5c31c47d7920a1f5c0374b37915a0734438881e965306445948409166d22de48288b70b4d46d61658222916722cc400c911100146ce0e69197a32e20128d6d1ad024a46c645a87f792261fda8d7c18103a546b624685a6a35746543ea51a9903207528d3c155218d1f86085813482df05bc3f051a588be431a8d1c47b0a61468602880530705240648689010e19214e48c8852a33f241445b519d902a466e48887e8a33322dc8cbc9051031465648987e0a3270144029837e977b0f741e98bbca32301244018134a31f169c3ecc06f0fb222e28c6c49102ae180c2d38549116e2414453518b8fda20964828824a31303fc0435039a07210e28c3c165010d46162d5858ea3070e0c1bd811902ba05128c0c22f03dd45fe192832309614456375911491db1ce437187ac915f243445746918da614dc34888ed0a0d233e46788a0a2fb0414043486d90f621b28a6c6932299237e47d88dea2f70bbc1604923924621943cac7710f2a1c141d65179a0fa24528bbc6f505da0b8a8bac41f205945ce082855722e30214187516fa2061a9a464c919119145b648a8899924a2262870c60b21c145ae39586d70f2545a607e80dca2cf1a842de516588c618e28b1c3230ab6114401951618caa1bd2874c41504ca43a28afc67722bb09241d2515b8b0a0e0a8acc4af09c5455e2518086a21745441e485bd06460c94885480d922220328aac81b22a71f6403751518d4a16f28a7c81910bb241442e48ed91da246444d48bb917621864628860a29b1cf43d5514b882e1ec28a4c6d10f2523be4778690a28f1cec3d551458ede1cb43cb51438d4a16fa8a0c323064a442c2df513f896616da3e5c7cb122d44f629b86f68fa31f4448a877aa2770364296513988ae138a89bc25f21b544d6363878c8f331dc43cc513384d605f41e4513188ea40c2466c6dd0f31154e2a988988f9b1f3446650c580de43141cb5125a24a104435290e8a203104488050db863a436a897c31d08220f12896c603201d44ae20c87b2a2531d0c2c9430ba19a2102184c30b00fa0c22893c413205944960bc85bea1ff05e487f51238e86050c1c1512185da1bda88fc4bb096e00ca88ec7710ef243ac88dc7710e561b5c3ca463d8c1618f288cc6130dca11d439f8650a22f12bc8525115882e1eb2889c41d0f5944463098617044523ae3e888eb0d21443e3488915124a23aa885c4bf22154436053817b221712f401944b1896a12c4019510987d21b1c15251078caa18ea882d0e71251440e30a86170065440618e83caa1ff17842df50fd8e5a17543c9489791f6225a87dc917123223d287cd03711e543de35890e30dea210449288f2a14b1b2485250f58da243ce3b88794a1e30bdc37b50ef8c221afc31650ed8c221b0c85250eba19a248a874c31d219d439e48688dca1cb095415f50e384a20bc415f5043a0861a42870c4630c79437e29986f6a1bb040418650db88220f0a86cc6870d1e1bdc1598508a1af1d0c2f090d58286164a3c9c7710f25434e0b283a4a1a3095417982bea19f05e41e550cd924a2452422c8fb1089432e3b8825508120b143cd884511f624aa864c0e301c2009c03d8144a18f0e5403790c590be1f6647887d8a1870c8438a4641887e11e2167c0530c820b3c11150c1808208ec0ef8204817700f414b80ba8247053c0868123039e42fe3fb816f9226205a0b6c16f001605b285ec0ef039542ee08b8714a1730c5c1e150b78e86051285ac31506f942ce01f8315064204ba818c741206142c62bd8714a15f00fc0b080868c8f184c32386a6a15b077c10150ab8c22185422c451b8a36110c23b50a7a14e42a423e847b0a2210fc27150a9892e126427150a78a3640ba852c25f0d4d428e37284af0d4d4286029823f010d427e08a812ea13b05fc1e085b50d4d426e08a8161025d426612d86c909661a9a84bc499212b14442aa509380aa12740435091852e0c3a847c6130e721c52846c29d2109422e08a834b025d42261dc817ea10f129c3af867ca10b00f405d48239226208a444c911111123fe12f82ab054a0f2404c810101791e0635f87868d1b129c04346838d061e0448a87d110ca23fc1d6868d0e191a0e34186870e1a0eb4480890d10d1420e3768530a10305cc0bb8032a0ff12f423c507d924a219283dc19f070541e683486048aa72494463454d8a9a01fc2a950778a6a12b4269507588de00ca839c1ff054d41c63b884090dbe09543cc90550761412e30487210d6e412a837c1430b1d41b618b83548c571844315506b8e861c5243cc4b30b791f3e3e78878a0d340dc4635067863a1c52832c77f0d0e0eb2831c5dd20c312e42db505f8bba411282ec1ff20b7184422b8632a0b31c7c35d83e10ef5415e18e83c2a0a31dc482b48678ee241443e889152092219c3e5892720af1e5c3cc86fd0d021dea824c3af0e02412282ac92720a7246443350518ee2219449183af0e0a1e5a827c3130759413618e82650785412e0f68622a0930ec4343877aa08f128c33e5045897216fa821c91911d9410638b86b90ef540fe2cc8729207b1c6c1c4874ca0770bbc36f840308721e5481cc873206f249449150358f9a24b2819c1670b7940c630986e704421942817c44308fd40b639e87b2a057172425684630a0d19de03d8081061d19d633a80850ced) (ReplayFast.packedGroup 6 0x1ce437187aaa4cf1aec1ef877aa4cb102c12983b120aa1e5a931c65308b61922930d0eb0ef5497e3738648a4bb078c100525b81fe0b9a92cc43f08ed495e90f920508ae12a42d981630ac547062e092090a6a470448f52558ef645e41d752538dc61ce424d84a90c91494637187390ca21924927c2410cfd033e13380cf05cd4936445882b0895492e85d9249867e04ba923c119216d4916224888700dd490e35f8784a48324943a4923f91b2241a91ec4550ab548ee1c2834ea4731afc3155237813e036a91ac7cb121148ce1268678a463093433e522f909e1f52916c22d0fad48ae0b0812ea4530c4c1d75227813e038a912d0bb025d488e3ea884f05fd48864158448a43f115c2ad521d8f8a1faa90dc8010f9144e63609138a433027c8b45217813e037290ac11902fd484e37592118e621eaa907c6eb228d483637587b0a4170c4c1da52098b82481e35c8778a40b1b0422b862a922314d4488520381fe0382900c6e9228d47f63628784a3cf15e42d951c18f9a18128dbc18d1c9d46d61218208a347092c33c518d8faa213c18051838b321d228c0c25507694596125867ca2c71cc487bc6e90f55438e07e80e08a531a7429450d9887e11ea192c32522c542760d4909ca19700d48e04691895a1a42864c6e121b11a0e3b78682a0cb1dbc83250a7809e47f2848c61123cd422e00f91a2a09f46848c1504985e243da81dc76f209140d63b8903aa05703dc8c649258e5e459248cc6df2195244e02a90a692231b64815490d8c1640d2485c773209d1f8602487e0920b182c8db490380a646d247dc039230123e636a90e291e3014486448ef82c2422a474c09921112396080909087631dcc1d8461d8c12187231cc60b0c7107c601c81f083e700e40f941ef807207ba225c03b0895112601d8448889b00ec22640b1806a02c2056c035015902be01a80ae816700d40594137809204da09ac049026904e60248138826701240994127806e049a064c0470191033602380cc8197011c065420f8096083a108c04b04210836025820c842b012c10a4129806e04a2227c03b089d07d601c81f48427012c1094125806e0492233c04d08cd11a6026846888cb0134232446b809a11aa3cbc7710f2d18ee305863a9073246441c489592322252469c91911a5236649288d8802f23c400b488391e2220a418c8f11061209e47888268fcb23c43f248e391e22392426c8f110991fbe47887ee915323c4454488d91e222323e3c9050f8d220648288e290f72414440482f920a20ba402c90510091fe648287f8907f21ec41f48e791f623ba46ac8fb11f12316486890a90ab243442a48c3921a2352438c8711185221e4388886917f21c447448bd90e222f2456c87111592246438889090ff2314473484f918a213a419c8c5106520a646288288f8b244c3e2486f922622fa415c91310fd203e489886e8fbb244c40747c392221f0a3edc91110551c36481870c80df1f7403747d58fb601ba3e9c7d500dd1f263e9806e802f1f2400b47c78f8e005a3e2c7c5002d188e0f48622a20f1b3c3059106919b1dc446643ad8ee60eb21dac77307690ebe3b983ae87671dcc1d947798ede1de23bfc76f0efd41063b790408f371dc43cd461f8c12187a310c6090c41188e3048622a0ff015483f51ed809e47b28b4c04f22d147fe2f19060a2971bac8a550b780a242da167c23d059d02ee08080ba8c830154320510984be442287ec6dd21f9146e02a851aa15b08ec856509b807e426a84fc03f213d421e1269086a11b0264846422380a6088a23dc05508f511fe02a847e88f3015423c447780aa11da23ec05508f940be02a902e8407010410140c1807a030205ec03d0179079e30b81e6888b1854222412f807e04ba06fc04f01bd038e02780e28ca3184c328414580a20512070c04f01c1036e02780da81bb013c06e40bf807a02fa061c03d018518b6308862c8c631844318464f8c26193a326c6130c99192e309864a8c93184c324420180820802104c041041108160208204840f010410344598086116282cc76f20b118be308862e8c67184431951f1809e47c2888c053222142ae02190aa9c2309e413a8e108f871f0c00b51fd81b602848fdc0a30d4d47e623d86150e2947de7e286031f9547d635191f4a35b054c01d91aca3eb1a840549102a3e73e6c21b8f68a06b1b5c31d48a18ee21b74284879b206a22828f8c0ff0a1e47b28f7c70f0ec947b605180dca3d7013c02982e4a3d31adc0f68280a3cf185c3518205054d479625685350a11477e1cf91dea3c71cd42d58768a34700ac25d91a2a3c3057c0ae8768a3bf0e7404351dd9586292c0e28afe922f16bc3b247d18ede1f42464c8c9122d227e3b7889ea3b71c74359877b8ede1dea8ecc7312229215e42b883d91f620f28ebcf3f1d7a0cbc7cd51d588c6374a866c03f008241b23bec76f0ef9413e12a904e92470a2c353489f8ef64334491486591f6227a3e8c7d110c9474e49087cf0871474639b9066a39f17d452051cd86260cd246bc33511ae23ec42b483b91aa243441d51cba3920c741f851bd85de46f28e4c7370e29471e1ac8714a38b0c548e24841924a21028e2c39b06a5470e1138d5aa35746ac03751c180de46ac05951bfa0fa21ca8dec251057d237646e890d113946ee2d5858aa37323ec46b47e9808e)) (q (ReplayFast.packedGroup 6 0x71405893711f2538d63019020816302c4042807f0597444c18640b1965a02c49349383270e405c30190211c4216cc8149375010201ec0b28f93061a0c3c7d686eb04721ec41658e34a70f2cb49c38f93020a4de42aa5387965a07149b8c2f3085e3fa48899370a7072cb40e2873122c6484c3d7938326d23e4c1799370a707405c3009024a6d7112444387e69c4319f4597c0810b652cb60588e2105e6444c39e90f70f5e107c59685d1165a17245974f558e7a107c3d74e219c4214f47aa911327213d5671084ef016249a423e8f550aaa041407f8f7f0a0639c27aace210a7a13bc0588f871ff607242fc85f50a063a3407e938301be0c341849387011208941258243047a09b471880ad20323d147aa936d0fc538860588e2109821504889939126d615349c7916327194e4603f8085061a3e1c2fc84a51f194e3e0828556a71b3e1c2fc85571f1a4e2603d85b29c4302c471085fb0bf217d48899387a70e4e2403f8085094a0c347c35389a712020403d830d1f214e1e7c6900d1bea4e1a9c4c5b30e62458c9c48f872717040c2aa538982020c3412582490ecd4e1e0808309061a4da414680850dd24d7c2ab4e21839238849bf52d581024b529c2c133002208329c0d1130611388671081c50bea38cc99c8e929c4303f49c18309061a09249c08e21195210cc2fd8e271c620a6414593690a1e1ba4353536d904a20bc0ec936ca70303f49c1830d0492092c04280b124d2071c2fd85f926f24e043988766a7071bac16887b0a70345942aa847d201a40647fd85b3009a12240b286771f5209b411c90caa6ff17d47c84b2d97421734596537d8e7a1eba9bdc6930d3a13a29bcc73d21ed4dde36492aaa6eb405c9b9c6f12051483e042807d0aa902c605881c505e61cec3d7920f26e3107c519536f8ec619f2058d20f24021594058854d26d213047c985f91f1a12942aa80e501fe040c7388e19038a071c04580af0fc61f7c402919b0196140c7bf858102723ba2058d20f01611fa604987e8a6db07c432a8210816302c47c985fb1f0d02c60e481c5061209b4058830d044a092411e936d1c693d5e24487d69c6b09b40e481c7202e3eb47ab85410a8a10cc02590cb1fa20a5c71a40b1820203f49b690171c6a3a5429e8541011602c4065536d8bf64dae2fa9012a6d304142aa808506194d9e356871f07ba1dea9b2c315263d43563a190d4a6c71d0437382210c954d8634b86a505494d7e26b84df0d4d0e0611880390092052c8a9437987021c441bc535d82a6042c2b68136a6b7076403180651066218441482110726195c0f953598b661ccc38a5357823a1c529aac10b02494d4e09292e90fc14d4618a8714a69f078c102534d868a04ba9a5c6290cfd4d26093800b01594d1e1b4835d0e294d161b78714a687043409240b1983e02c29a0c5110b0a11da99fc09901794cf6035806d03e604a441487fca6771f6c10853398116032c0578c1fa32a1faa608cc1f1822170461a5337824e4ba409a533580f6153a999c3210065033604580cc902304440b58135100a2042998c16b101a1f7a997c09701f603723cad03720fa1e52996c87510e6414c81b8794a6571c4c387837ea6531dcc99488e710d624ac3ca53298e061c24993d0f3264b41541d65323897217942df50758b1e162c09f9074a643090c102531f8e6e0dea98ec18b02924c3c08887ed100a04d298dc1d903e6084430c86350cf5455e0219156a633025c8425317918a1d2a98ac70507594c4e0888132a62305841a483a4a61f024c065530d8e821942985c1d9042121fe6e78d550c6e37ca334c7d510fe19a2984c72b22364414482530784aa0b0286cc49721b14c164628928a60707640f753018526080a97fccef0662350297ed2fd079e0f5452a52fd94a60f6c54e52fb85a24be607e8306a5ef0f7c54352f587ba2952979c6bb0efd4bc618e906aa5df43ac3bf52d3863a4b4a976c6e5043e1942975c12725d31fdc40152e78dca1a9a972c0fb01854b8e36f879aa5c30c741be52df8466454a96ec7170ef94b1618e8413258a4b1a96dc7e50ff54b6618983cf075d4b5e1e68aab25ae0ebc1f5831315294b5e555927b14c54b5603d830ca5a7103c13283caa59f454c96752d18e4a1e5a967c8b90b454b3636383e90f0d4b2e1108382a59304640a24bf797f614d45fb52c78e7a104c3d652c58d3e0f2a81dc3d320754ac639b92b0a5871b9439f84750c914b06254867ea57f07b4390861ea57b103495c52bb87ae242a95cc6df0f314ade18a8350a2271cf43759112a56b1c9c48052b3863e088a958c39b0ed14abe18a839b069d4ab612d82e6a557096c353433583da0cd2954c6eb082e1eca953c1c515f54a961dd8714a547071455f52a18e7e1c52937c6e524dd4a7e39887aea53b025c019529b8e66194294cc1ff0c5915d62cc857484d709ac1e352978ca6192a8aad15503954a563eb87eca527031c37091e4a5231c5c904528f8d4a0aa2946c6530c5945be0be817b078245ba945c79f0e294a26228855aa50f11c4019528580f6155a941c31706a14a062e986dd119a06448f2527f83fe1b0c319527d87ce1e3293dc3d104a60ec293cc6ed0d4d0c9643c817d064949de12f83c2a4eb0c5c38a52738d661c743bc527184be42e2937c4750a4d49b63359204a4d716dc34b8784a4d3) (q (ReplayFast.packedGroup 6 0xf2a9f9c6610e9146fe195861e8c47188c3958a7b0e5a4fcc53a462394de1b449fa8793124e1f2c3118a811256235441e91bf27f229c42a086af0dee0bdc89a8a4ea7f31b449fa8793125620f446a89270f96188c54091bf27ef1b143c651bf879a0fa41f38a4f14d60bdc35893d90dee194c299853d0a8229cc53886c5095e46fc14380ab09d14fd62e785d314e64fbc51953f38c264bc2851c61321454fc649488c50e914fbe0bc9322a0d341a430f53ed8caa1b3c9ec53eb84860c1a9f4c0f105fa02b48ca8848a7cf41a43a4523f8e9248fc31c53e3a1e61a2c1d653e18e964f7e46288f6a7bb0bdc14051cd871247329ecc6b105ee1bd28dfc1e903da18b453c5075848e082204ac09514ed3f6625184589717118c7ec4b858da20ffc994493f8cd61daa49ec46321fa175449588650a0d1ad622384ce812b1ad4540809515061c7453c86110e3e095c53547ab8bc6153235ac09515061ad434986c50d8e1afc5388a4f14f229f438c854114fe1cc43da87ab14de0c2417b8f870a9a17bc49dc1c514651ad604a8a830d6a29fc440c7b50f091ad604a8a830e321c6c53c8a6b0c22095a230d1bf0871095e39e9350812b41d4540809514fe1c6453c86bf0f1a025453f871b14d641d454083e707d629b45c28a4e812b41d45408b8b012a29e453e854127c21b443908a6b0d6a24ac49388d520a61bdc9ec86c727ba293a04ad3e314d641d454086bf0c321d145c587010dfa24fc49e893b12824f7c495892714de29f444b886511aa414c36886af0a821bcc37b8653046e0bdc17d862d0c56293c223845303f21e341e683e914da0ffc96c83ad02ce0254347825709a202b43f185bd110216e425f84b90b8e00cc53981090a0e1f1c24484610ccd4f8e83a8a810d7e2e2c9f0892b27c6235452781ff0c5a194c53e93e58da21abc2a086f2a7c724ac46a8b8b0d7a29bc53e82f70da2150437b53d784a60eb283ad075124e1f2c9eb50758e3a29e4308871f14d61c5c53f907522d629ec3999350a0eb24f44a085c70b96174c2e78a75146629cc39a85ab208a05dc38a831920e92e2e5c5892727c31bf49efca6f14fa1b443c990f30b8e174c2e783ff146629cc536817920892e2e53890530f964f5c54091fd27be29ac38d872114fe29e45c5875d24094f7e36293d8a7bb0bdc53753d98f1a4f641f383eb14da094c52753db8ca60bb437a53d98e021e341e683e714de29b41ff83aca7af188c53e53d58ca648125c2c253170a1c5c540871914f21afc38086fd0f1a0f341d6886d125e43cc96886dd0b8e4f4e8308a72a7a30c5484753cf8da21c9433093bf21e54176364905ca79712cc9e4c4bd08b14f1e4958929237248ee462861f0e9607a491d53c5973e24aa9e0c4570d8218cc1a68562a26707fc36182a491a7234c47a4ba5a62e24a2311c6ad0da2188c39287170ef2482453884b30b6e171c3c9892b125223544628ba50ca619849028a78a19b198430f90690e95188e3118a7ea0db198430e506991a624225d2c6f30bfa1d22338c6c109c613ac31581030ce619c40434777855a0aa40fb82610065188e311877714d52e8632a861c973f235437a4b8ba43e29e2311c6230eea1e3c3de92b09713184438a492d8e6e0e6c85a46238c4624b45368b8587fe29ba4d8c71f07ae1dea496c6230b561654356877713622e1453885c1125a1dfa5c2c6d117122e1439685cb279641a43c94b8782f221e24d8c6230eee16ac3568a6b125a1dec8ed86fd0d5a1b445d089b116cf43e43c9492d862e0fe41e690b90d4647223bbd36714dd188e2d585950da22e843cc892d0f9a4f2c53886d10b562e843cc892b11aa4f0435686230ef6476c38f89b08c47188c1ee8a6e8c472d9c3bb83cd0da216ac5d08799125623548dc93c10d5a26c453590cd062e188c09589412266440c8e446238ac641b42238622936326c49e38562936329e42ac803f0c22481436086530eae4ee431986f321760c5c0f185330a7a26c45c3911f09c52d9e2ca85ab17421b443cc892d0f9a4f2c9e086ad0efe1de4302871d0e3e14cc29e8b9f16ce156453c86c10966138a5b3c3cd0ac6115c5c58ba5278a12bc1ef93c916cd2e7e5c28317173e4f3630891c8a79715042e08604a78b0c5c1a88763240a2e529e0c6ad27824f143bf4ba18b8e172c2e7906117414f2636484e3278f115c53c53c18d5a1b442e093c1278b29b41e98a6ea7831dec37e870121e6249c82993c114d94f0e22b8562a7830ebc0b3887914e14a663619298a77f43e437953bd883e05129ddc54d0aae03fc29853b98eae1c529dbc06b00da0e4c9ce8126a76b0af410653b381d210cc0c281caa7630cbc0f753af82361c529d6c09701f6421405e932f01b64eae25786ed26ed4ea60ad90b7274f42cc38a53a584c608749d1c6e705c54a6e0af8581028913b633c929b0cfd1396276869709c92cde07b8b370a8d4e86093939f87224e7643087fca7370b749bb53998c6e083a9cbc6c30c594e5607b8819114e07342a3818109de4cba9c9c0ef006a053c09487fb0fca454c00280aea723224441a538d90021f6c099820d03020abc06d53878c4a136c22c538381de00d4024810b26eb1f4c3fb8124a6e31a6435284e8a6df129c2ab502989524dba297c891101514a6294852e9e1301340248f08965b1b8c3d940b1965a) (ReplayFast.packedGroup 6 0x16cc5468aeb156e2bb40b283890cae3632a3ec3eb28a251c425286c70f0a4244a3e810e97fb51441f586a10ac6058c5fe5485829204d2a41c883100d51f63a294750aaa1efc6fc85e90bea37f28c6c0f5231951ee02680491a095146a389451093e156aa28d471021e1d14a35948328fa1d1ca42855b0d461b1c85584dd28a251eaa42d47d0e8e1d142af931128f5520e087874528d651d46f95481817a51fe013812ea8fb17fc6fc547b8bfe3622a3cc70f0c2618542c8858f0a2211e2a38c10f0e8a51aca389475a8ea51de3088613161a195c58254758c22184ca39c65b0cc22c0aa38cdf928df18046f352a3a546291aa36c70f0e26184c30b8223083a0df2a35c6110c2619d2a34c7a50f7d519ea3386030c0237baa33cde10bfe376aa32c6110c2e091c1025463848e0a9aa30c517265d424603c807d02060414848545f8c22184c91991a32891517630986150af211ea4a1c943128a021aa2dcdf50c0637aaa2cc49f08b1515e120837aa88f13742b151938e1e1c4c8c954438d42362e2de8333807e511a087c6c70f0a043c1998d8aa87b3504677832f1b19362e3df8ac11b164b5e308861320672c1c58a8655161d362e30986110cea37e40e285ff0bea18045248df31bfa379c2f785ed17ff12949c485549203010c01f856286671b1c3c287b5021e0fac4808333038e07240e286130c2a09b45ff87610eba16bc2d585b1141636246fc847b052e0a4411c91ad1ba2328c69f832f009a122401a8ceb22a604bc4038109022604cc6854bff838e072438786130c2a156c2af8def0c06378424f8a112156328c26080b30fc6467c5ff8df90ed6125491585a302261594685847b0ada37425ffc6110c261d7c8d18a0a86671b1c1f587850f6a24041998bfe889f01bc443844e86671b1c3c283e907d60f343508613038a07242ff85f50c02071c1998b0d155645ac1ff892720a640cc96b4333a8861a8c30886d128ae46b4a1f943d07fe0c4c3cc94591252249c1768437046e0bcc42a905325b20eb412c8d8b0ab6157c6ed8a1102420a9c0f483329b17184c30a87610b5e16ac23d8d8b1afe360c0d781b1009a122467d8cb7019204443f687f90fae049401c8332a87b1844309943ca8b31b443cc892b124e235482986f70d0e1aac55383130759515e3688df30ec2363421684370f3243e437c54438c22184c3af875d1b0e156c21b84a3234635b2a1fc6110c26291432a8a42a87b2aa432a8aa6a35b18443098a95152619545484bff8c22184c5898a9b16162c6436787210caa1aac35086010de623dc461861d088e156c3b0875d0b5e28346f3829709d64e3a5fec12f022a16f2508c49f020613742ab4901958a18443098abd157e2aec32a86ab120237e43ae8a1092031b5c2fa860112012f464939053075d284e84f916694231b446f785f90c0624069df916a91031844309807700ea19e2087c3e907d62bf4440943f1572043c3088613120228441768af915ee2a9457d872b0dae0ffc35593c521e52846506875d141a510c30886130abe156c0978113094619e4120932a941b363421b8d729417362421b8d6e94132be432a8afa821f0f341c2875f0ec2043c480ca0907fe2402087cdf3154a0ffc0874a098c22184c5ff8bfd0caa3002480ca0912022bea504c6a10c22184c5fe8bd118c650f488d49018c26195457c46078c22184c5068a090caa284a087c7710c0e18443098af915ee2a3c57d872b22360c4c39086ab125624a48dc88551202187419b810f2359281e3088613140e282c32a8a10a84f1f5ca13522fa45e0bf2a2ac165010e51461249450a8a743041715451848a0a9aa26c1030a9d47563ed87c893fb05dca2649ef8e1e1a6c350861300a2013c02a8a0d0b2614c44fe91d513dd513e1228204a89b05cc881544b829e08b49c154499b1e10dc6bb488195fa1b1c4408b00a88f0454a22c0992205510e30886132883020c0408678a87f1b1c3c2543d924e414c81992d8a3ab17548ea543b894e50e60828554a86f1ba42f7902ca86b1b4439290f29ccf01247338e4e8fb31f642d05433872a22ec2d154318d261a64173542fa1825094a16c6c30c554d16089812e9ccf012c7338ccf268950ae44188b8a85312e429645898b121c52a13c81903a54d161bb9344a16f42dc9a2542583be0802a11c101210909a619182690785508631982470c552e6e2a0853d17350c96192887884d705f41354325803a0c5c19284510ac6507e0b1909ea0db1c64836541d82020414273541b8eaa1c520dec051009e06f2a0ac17922825052a0cd1430791505e18e941582f2450c1e554138b561d92950c613254150463f78812a81f1cdc1be540da4c21e4a311c62314f924963058924a80b499c87d93d8a8071cf483353f58bbe1eca311c623280a29d4391872f27ea29ea9e9c7b523f9188e3118a8327a650062f393ff94664ffc53b53d394ee188c54193d314fe1cc4a00869d280616faa00ca770c46500454153d3a7a629dca028a750b32188c5418095248229ec39c86e3280344aca0052418da6182c32d9240a817236448a5405863a188c54185df0e765014a04c5bf0d421c52a03c91d11aa1bcaa02ca77280705e4a00ca3327ff071453746238c4629da9fed10325e146a63eb91a8a7f71b0c15453f9895a141a9fac61320cd43fe87f81790d4a)))) (q (q (ReplayFast.packedGroup 6 0x4e268cd88010196002c09942e980fe4e22170c2e90d3e0b82acfc6d5058156763359362ab371afc3c65599a1721a643c65597925e1e62acac4df2b2702648b3809aab0f561c27155918bbe16daac7c02b005e56360bf85bcab17026484255898d5a26c27fec71728193a3e747900909ee3ff2ac3c6c9210a1392ac2c5e10b6d560e2f387aeab0305ac40687f4a93f042ca4f5535891610f427a9534aaff051c9aa557d8b0a05122d2d15311721692a8ac4772a2a11eaabcc08b2af155ee33a905b8d82416aabcc0e7015d55de0ec820caaeb10f4241844882df05bc05755738936021aa82c0932a090ab601a80f70292060c02482aca8c306b4a3055718932144c23b556f89ba02f2ab6d15310360732ab5c753275d55a60c181ccaacf06049d642ada2a6201c09942a385461a641565565809a4dd2ab1c5130aa955862978468a9071d0433d535d887a4d74a41844ca85750ac2d0555fa9ee1132aaec1652a61556e24e847aaab312a42d95557840250b4102555589ba153aaa9c0f3098e02baaa8c08d015d553e0a7818f2a7517a639d85e929e955360a48183236604d2aa5c24d010d53364308808a93f051ca66949eaa93022c07380caaa8f4ebc0a2554582ca42821b6c36d06ea1c52aa1c4ef0a8d550624d8476aa7f205c0ea553d834e4eb2a9dc10b299154e604b80fb017954de0cf92c8aa6b15c42325533822606ac0a251c786c6471aa96c247212526868ca882b2a59267e4d0899f010d1ec637487b0aa6309341d2552f894a16caa96c4cd0892003c057552b809a3d5a00dc01b0042021a00cc019003e021a19ec33d0e2954a624284f50a8d54460d19510a69346549a4539da73a04a29b5c013001613349b580aeaa4f13340575525894a14442bc8476aa47229c45287f9232a049ca90c00b015d547e39a873308f55476026843d2489546e19e8204aa33063ca425517887e436423b95158dca192a9a1c14f2685544e1a4909a8137026c04e86a6aa2315f4964550f806e075440b88190fee22ee3eb80070249169e2d388bb072d54363148458aa1713ec0c980caaa130af4064542584765092a83c8190395541627b80caaa07065c15b80c8aa03065c9875375806e4dd20a9c03702a612449ba54ff887a18dc23354fd834a48da964c15f2591146607d90848a1f143c28c86a6a9f712942ab54f9890610f4232844929ef20ac44554f58dd21ecaa53c529095e149c9bd86ed294d53ce1e783fb121553c638b877a8f2b0ffc1298794a40317a490054ef87d644d2a76c5e50b6d0b5628e85230d4d0b2616482d50d4d53ae0d192c8a9d315b409a54e7821a0cbc093428784560e4213fc27f0d0e0a1aa72c49d0c8a41fa9a5c4a3269546660e691990b41538e0af857d0289538602584890c6e1f54a6fc8330421537601c814d0092125496f51b182a604948d885a0a9b7147c8f654d9846210b41c854d78a4211daa6ac5f1097216f2a69c22703b207caa68c24d048a18b2a67c5ab0ac153369748124a84f03d4a1354cb81420b2406f54c9839a42fc09254c7892e148492c468d820a1a32a62c03b091a454aa61c093019153065268a37081228ca6c9cd7f085a364aa1fd2a3038a50faa5fc2a50556040405e54bb8ada343a6b1d4bb1ac610dc6be54bd81de02caa5dc433086a357a6bfc433085235faa5cc09f220552de5048af6a63b03a498e5445a92a5112a58c6a329614c265528af916022ba455c8adb07fe118c98454b5809e01c4175830ca94352846988d7d0662336aa59c0e9198952c61559321055152be1cd9310979b18dc5e654ad865a054409354ab828e527e0858132a387196c6124c518caa3142696d49f1b92122c6f341ef9a5a470c6a04011802207ba981c331260552a607d94a7812e036a22fc45f0395529607794a3811a02b2990c6110c2e4c82a50d4a119be0cac66a54a1865a0cbc69a4d2d846608b46964d37807600e469b549f8926123c6e1549d81de03dc64f549b98ca2bf29a4c7f72691526656786571599043e363810f0f19525e07e82d10619525600f80710179524e1a59310a923012ca47c0471965523604b80dea917522c6b982291ab5522e11b822d1a89517624d945ca91352246ed85f91bc9522630185fb1be1521e4038134a8fb01f403d83a4a8ef356c6b982b7199951d60418085074951c66f086f11add4f3e35593cea5af184430992d699d305240a78d0918d233a2a28c6a10b6d22ce09a88b30b41513e097855e985f195461752d7a5ae51cca3b4be397ba195c5f15345a13e01cc1994c6982b64d120b7c16f0399117e40a88010265043e22f810f18ca31a2988c6110c2e513a634cc6928ea51c422f810f07d61b1ca2893111b1a0e2454753118e8a092498883a502ca157aa28c6a30c22185c153944f141931a6a3a947108be043c1f483eb052e31946b9842f1b7a514420e8afb05e629da632c61118d2195c32d8c6498d318443098c6918c5214683e885098d31984634547588be2ae2a38c10f0e8a51aaa28c6110c262be457b8a8f16022ae455287270e320ffc1c48ba522352ff668c8d13065e334a22fc10f0e8a1844309867528e25144252810f0e8a0fac30886130c2e18545fe90ab0ab2130426e947d0b6611eca43808102ca0814a3a8cef1a8250f46538dd51b1a08c49c9845f1525521e3a286110c26) (q (ReplayFast.packedGroup 6 0x4b62b4fc05300aa1942b4ec6a5054d20c61068831100d5a6e17986d52cf206149834c838d9e320ab4cc0850445593e0bc964ead2f1b3c32d87270c755a5639d858aad27104c9384689831607322a1c54301de1bdc34484d2ad23032cb47d19d039905be04680ef02dd5a360868126a5d74bac099568ba17e0732b44c65b0e4e1d2ab27c31d2c9d57be12f95eead0f124c94a568584164122b41c6d30de9079e18f81e6ad0314dc267567fa6ae05fa89dc4b9227559f625f84bd2b5600cc0fb834eacf7106c965567987f609541d85677828606d28e6c6d911d5215e12983cf0502215c8e656758e82193ab39c6d32cd559c637684b90d4d59be1af82e6a19b020c040867e8e0b1ac40f68661219a187c38288d6acdb1aac33086f2acd714dc3795669a0da234e46986f288c30f44230950eaccf0fec7b15297908a235415f86f504164a5aa2bc31503fe515ab32c25505e611841d656638ca64a62b04c3192c11598637187390c95597e3eb9394ac130974b04565d8d2e1a94155502d8dd6107481644c389861bdab2dc3d114cd5966015802f02fd313e35786ab189d595e1f28b82acab040405f56538d7a239ab28c25f062e0f941e4527187ca49c289ec6d32279450e0c98e409907196c37a4c7da28645041e44c77990631dc32b8c7c98ff198463f564f88260f2c34f9126a19b1aac866564da97e0264155564b87d244dab24c6ab0cc241b446986f4ac8f040406156458d261a7427156438daa1bd2826c66b17731ccc3254b83881e41325b5cbb916d62e0ab20c05508e600cab1fc23f044558f634e85beac77040cac55639a15a0b8c17582432c514fb6355865527da234c95f48d991b223ca9d1c22127452ee617b82ef17714b2e3a092ca9ebb10b47ae4c758cb631d2b1bc0a7013213a27aec42f1eb958d6028804f037558ce082830e96d70bcc5b55631877616f28b4c2e322d20baab17d4210cfa18aab16d627010a128c100862cac571ac414150478c5a411c31954578c5a18cc25190472462515ab14c0fd061d589e31994210401451620285d9228944ee376913a882b099420a83caac4b389c78f962381320302b10d3d92c3f23ac479561da372235430f82750de9586e37382e327b6192ab0cc265217150660bc9418ac2f044c0a241e784c6086c0f356058e4a4f142189604ac2b1acc38e861eab471b54ad15613897e00cab08c21f03cd583e25e85b6ac1b1b24275560b89664292b04c1f703cd581e35586612372235483684c50de558163309603974a50d29e2c6d10d5650d433093c4ac030f6c177825123d145de37393630442194c8bb55eb922a1a2caf555ff84be415aafed03126c657ee24e8476a2c30bcc8b053e1a7c21bd241fc3e104a20bc482c91e9107e2482930d26121e557e64d891792575543e18983d527ad005e00b881302d54c6e113931a8b4f053ca87415982b2169aa19c15928654d663099358abb701fcaed542b891a50aaa9dc1492a755476241951ca9c308b4a7054b580ea52d2a64c14f29914db611c936ca74305449d052418e5e49028fcc05523f11a463578690abab0564aea55a78d5a569aad1c6ad2b451e561e88794aa9b0444aa654d9829253629aec48726b93ff63928ffc855b044415649a181de2682aa7c5f52a9d540e0499502aad30524ab4538382924e0a9d9c15527654ea608993a8927b1b7449e5029849a40a2710c4a91c4157de24f854ea0931b548244123806e048aad9c1512b65539e0a894e6aa0b03b4a82550b81da542aa7fc48f29fd57d63089350aa2f125ca8b54e9829a53a2ac7c4bd2b1d4c0e113930299d3055c6745445807a51126c9c3851b2557ce0a78124a673039c99c5399845a4e629d8c23127614bd61f092f4a527174494955e38202578a901c5172405571e24e95c6ab7b091cade5387894e4e1aaccc3e72b31546e122951aaa67056ca99534b848e4d2aa86c4a32a1953b625c94eca1231a54848506d8d5641b2a58c69529614d961cd9364924b1b64492534189324d02976c74125d9033607380cca603090c980490d8e5624323f0c1470fc124163958904920708f448148ef807e23ba472c24911c929b63118a6c8a33025c28c54cb81fa532a733c0471ccd523607d948ca86f107ca1b4b2d8e722cb292cc49724b1190624b8640a15b010485655f18dda036417555ed879e0bccaf651d387ba0bcc8e99366abdf104c82b55ab863656aa8e6c71b239957b61fd846129e557ae83e83acabd30fac3c355e78e7a1eb2af2c6810d0e4c9a8add0310442456a8c3c249230d578e1218293061d5786125867eabbf040c06155dd8932144423e55dbaa3e156c2bf82e8abb3067caeb86ed246d575e0cf9216abab1d1c1ca55d38e7e193aae8c08500fe0c32901c1ad2405573e3158202ab9b08b430d81d903e1572e07e80df299647eaae4c26705ba47eaae3c64508f1571607f85172b87069c90b55c18d2e14b2adfc6ed0a5556f63148204ab7705643eb4009807621ec3eb8009089156e6080958aab6f03f491b55b58d3e1a9429840018002000c0b555b3865e04a2ad8d2510ce9530e0c294c2ab5f0c9c09455ad909a206a346c24b0d19029605380a50d4d55be081956eab570c64019542ba8561122ad4c6eb08421eb2267c4ad099d569e17b92672b4b43ec37b55a385e61bd2ad0c49908f1) (ReplayFast.packedGroup 6 0x439498396c92c8659e421c822d01da13cc331930f02aa4a52b51d6a30de54a1e372821f0a5a149c06a9286afdb5b7c2f3963ca2df1274123867ea21b1b8c8ba41f7878245bcb2681f722195fae026804b0c795fa622d820b0c795f9e8a9885f07212e963928ba52e6d2e9e36986d5174d5f9648e88d52b4531e632d865518f15f8eb9b854120f15f863748526a42b027c90a57df893611eabeec21b04c60b8abedc2f322795f6639a876aa77f1b449df9148afaf111c2ad57d5a5b655fabe9c4052fa3176c466554b894e552abe7ce9503163c5abe6c3890e361d2abe5c4b92f215f2617b913caf8f172cbe2c72d22915f0e2f3913e91931cdc3b547798a7a1ab430288c90ef15f062f3841f0e7a1ebabdfc7250f255ef606c81430bd65eee20d81baaf731cc43d957b7880a2ac29c2c805105e4e12bdac08b01915ece14b95b8af631284021804f01fa461abd7c3e922693e862178fa0af5b040418757aba27e184492b90b1243d5ea62cc91c0a4f3099493c57a78242158abd2c8d510d55e8e45980030fb15e861e88a68af3f042c9ba57358c225cd25e5c71317955ce620c9738acb70f4cb2d55d584725752a81c0eb2a050c960128324aea31cb4ba8579d8c2249d231ec72b0c795ba639d96e882eb1a8c0ba4c4f8d5a313a89dc5e52275584618f9610a57f1adc95f551b83c6546a9e3c719278d235e35b92bf03da235abcdc14f26e95be6b7c80fd03755e660b383aeaf2f1a742db56d18e725b42bcac53309d14cd60419334af270fe4a7a454381ea150a5eec65b0cae2f72bc8c0d921055e3e2e891c0af1b2354bc4578b8cc24fcc9ef97898da614f437957878d9e1bcabc2c661161530ce615866118654cde0859336af0709541d6513d8d5e44f2b36c6d30a7a59b2bc0c3d3163d5d4e39f9752aeff16dcbbec6970f195dee1e78a98aef310fc22c57778a7a1bdabbac5410d5e1bdabb3c6d10de5594e36e9652a7f3184c3739098a7b714d49fc48b3829a22ca5c0c6f317021342899d29927b644ca22ac55b0abe1154bb355bd83be56f2bb9c4590ac55dc60b38878aedf1a74275506da0da4fccbb6c4470b2a156a9f9c71927e55dae46296fc987b14f42a08c3c978f15045e3561d8e325872bb4c4a10ac55d9e0968086aecb111c2b155e98d8e57a2babc6ed2ead4ab637692acaec719042c857618b321812bafc58f2ebb1cfc320575b8c821582bacc65b12495d5e06c82e4aeab15049e7575388ea164aba8c6dd0baa1e6aba7c25b05c95d3614482950d4d4fee12f93faae97579493057498b6a45baba3c5e320895d1634b85bcacd31984b34561d8cc25872b20d6410ca15d063499740ae871ab43bc5741a6f613ac24f855488df11bc222526380a2013c0d941d1895a1bcc9318506839f073c03181d0843b098c10e573f894e153a9f3c66127ce41b2b9ec4b32b09594e2569652ae77059cb8d57398bce5052b9bc72522915cd630986751c0120ee41d91e890a30c4c12981ed0766214419c57338816543a993c4090dbe095499353f5814a05fa468d07d11a123ae9fa869d2b211b8637084ad11d55cc634f82a8ac27583cb0985b6a7c740dc83e93e2a39b182c8e6463d8dae18f2b97cb8304d2088ab96c66118c55cae2599590ae53101cafc4bcb8c2242b41a74bc997962f22b93c743028617842c757258bbe40b2999c31f2665451e1ff886697ab564434e914697972f5429b8bcaae470304b11809d0b795c860bc971aae3f1cec38a571d8e76177cac885b90d4212fcb3f48378f2a20dab8dc5e10b715bfe1c487252dfd5c5635e97149f3f3d747cf434186821c523d7c7c10f5d5c6681b8836ae2f010401f8354ae2b1b742569328ae271e3434b9590ae23179c816570f8daa5922a7ac5e329e94fd639d93f4ac2f056cb0b4ee388065c22734cee3031639a2b86d70d14b92de63df878896cb2d945bc82ef17555b86b708afeae1b0f7c57f441582f21052b85c6b121e15c2636f90f2ae0f40dca1a57058c22419ab81c6d10d5a4982b80d6e515495bfe1ed9034adfb21a449493e2971f100c5c756fb8da23ff2b7cc1bb036e027c06f56f7832639eab7ac3ff07f62eb2b79c23d060d5bc60be817b22055bbe39d85df0f5d5bb63759098add71cf420f9582add317b43d756e78712474ab72c3cf151d451e2ef9146adc7107caf356e187ba2a3ab5ed6bd07955b7e2f39174adbb0ef435356db87fa0eb27c0c6011f012d9617b82f316c95b661f495fea5d7042c0a392eaadaf17bca7a56d5946650dc5395277863a104c1f49276ada70f4452e470587121c12b68c6e30c914aae363810f2555590e1799642a3231f140a39190ad8b1cec37596c4ad9f235446556cd8d7e18cab64c2f32d915b2e1c495ecad8b17b4b6256c98daa1bda382c3db0e095b1e37596c588421ecab61c41f028617b40dd56c1a2d2086c88652b5896613a28d0c60b256905d6387831d082244040ba91a102e2440ab5fd101225e5af612f83f6ad77106c8bb56b9ab561c52b5bc15502dd5ad632996b2ac37194cb58421d843a586ab59c73707361daa1e3c3cb078e0c5c1fb56b1870a1daab57d1ab2af15ab624987d6ad57106c18456a982f244025c0c653088e18aa5becb7d0caa2e02b53c7330c910b0e025804705855a96388876aad4713d431c5687a61e0554b4356a182ce))) (q (ReplayFast.packedGroup 6 0x28340aa80f51862469460c4b77958a2c646ac8b610e1e1dac38985ab0c2616bc8fc8c8118f62ddc34d86a1179e15542988a0d061e08f41bf951110f253ea5e7c10514192dde6668dd50d361a8438986950c2614ac6f384f718b2305c62a8b770a824fb46208bcf06a61564271536db06e0c22640c611161531ee58c86550c262c4a63ac6130ece3804619cc330cc219546404c338c22184c63a8c7a97c31bc46bb4b618e1e043cc3b810f16321ee4c3e94490c26043c3dc8b191c023564c3e8be130f6464cc3f814316c200fc08991030112363c6a1826d18660a5c0e1842d195236fc05683710fc64db46ae587f822600fc6c79617289230cc14b842d1b7e54cc0d091f4b0f71c3c38986130c2e0df4995890328912f8638983530c22184c7008d431b1e33c41978be09ab32c6430886171ab24c84103810f30f61ee4a24987d8f7218443098c2b18621954b9a587b8e1e61de3de8766b06f1c3c38982d1059a0dea6acd8771ab251c6308861705224e4e12182029ab361ec3df834d30fa0c9c020870f0d421c4c30886170e8a1dac3de810f040642b4121837f0b563564a8885bc9ab3184430a80850e261c3c1bd837f0ac61164260807516323564c1b813d035647d45089393276f51c46fc53938c22184c9db8b13161619546fe4d598e1e1c4c042861323f20dfc1bd82250102108c0a29865021214649c993b71bfa374c6ac863716254ede2fa8b00a72736246758ca3276e4e4ac3ec6110c2e61dc1f283e70406090c3de987ba8922b12c3bd877186561e6154820298671c3c3b386111c0236bc6c78433186630dac3bc6950f1a1ef2c3acd3f0c36371ac39c4a10abd61c600595f2b0df1da4c36c4a9234552e608c94b8b0d71c3c30886130cea0904c34c76930cf12a433c58658d361a8c10b82e4b0c712942aa5861838a2932c2fc61125e12f9e25397e897c32f9c5f0865717c92d8e58e8b0b0cae2c4a5b0cb6316c2196c5af585d96262c7432d8b18b0b703bcc2cc14f039546262529188a62f4c5c48d463da2d6441431e58578d7653c2c28d0130bf64092bdfd01f0c06404ab5ecf871e8a09dc71843c5ad7a0f12bc6c031043e11e2ae0c6932b8154b6361866b0c594ff630085ff2019481e1e9877ea0d74ccc835517b9222237449250038d721c5c32d9407240d3ffe0bf80292c253a468078e9109ee3ffa725ce8d0a063fea636d017200613dc74a4c61895a24f262dc6dd2f7d301e359916b0caa5e3449549c3838a270a5cfc6e30e725a7a3a5c4f71c95109638b86ad0da21c943a58b9f084a109c9f04b9f8e961c5c35686d10e4a50d4b01892b08622e7a3a5c6ad0e2e1d2ca78464b8dce088432592aa9677583c84085b8945f0104a964a2b805e11da4ffc25122f506f65558b3b037a27fa507c05100aa164a4ffca4713fe174c57d49ff96c227fc6308a2b145e31b42e88c5b20be05ec0be93fc93ff173463641bd95562cec2e38181037a104460341bd955605e42e39851037a505450789ff21ff0c7487f4a0f8b8e05e40de94150b96283ac28c4111555487690e80ca97f71d0c18f87149677614420f85c730ae2cec60085d120c22feac2bc41330a161568818714b0a74a8c57d58518b8e613e39e97970f65301e6038b61145e28aca0a569181165a42c26c435085e3ecaab9c0552ae511be257845108dd612e3df91fcb0931efc935584789de172429a854d2011611637196deb08714d42e09012a2b70c7411092d32596456c1bd984182ba53aac1fc6e704424b2c0cf82eab07b0f64129840930771b7c44f583984160de2c1bc37b03420dfac1ad11b220a2432c19c6fd21e560c624c847a8f371cb42ec879aa1c31cbc870582f8f82444ab5cc6a1097e5ae2c0fd1670b7216f425c84bd097e17c4999981eb05b543c82a9750b0570bc489e562187f63dd2887c0fd06191f4635896208e131824359910f23b51c1e3e883b28d071c1c37f87030e121a0ac14d4f32f4a590abf4c6130c2219ea992c3ff113f227cbf4870126495fa687986fd113d5e46bc897e92be1609e356877aabf70ffc98a464b8ca2192c22195fab04b091c1015823813602eac10cef9031639eac0fc73d0e2960762298562a1c31b64870528d8f064a3437a581b84820de2c0cc25f2d51605e46a9132b02b026401941f787ca07daba5c78f0f7d143631e88dd0a1957ae1ff95e52e9657ac3bd5781af022ac2b8bc65122de192a0fbc3172e2e07dac09d1750d36095ac08d1792f05603e3e09268985b198432b8c2cacd71074a7a523f8e52118c36c923e83ef07dcb2851838e52460a94ac6d32cd51b6e36d863886171b5494a8047061507de0fb9270b01b3dec30d8f34b01717245735809a6c62aa2c03c3d307fe498291fc657247d1d2e3688725123a246c48a88d5118a40dc37a874b085650d2b35c6612cd50a1614280f10501453e0aa81d5229e0e42c02c7252e6e4c149f952b988064ae2c01c5d3257960063968af0afff43ac3cc57fd88121e62bfdc25325db102c1d8526f88ea5d4c93792ed0282447a98ac7990f2e1a2c98a57f98bce5b1abfbc92b25794c6e419882926355fd632a8b5cafe71b443cc430b84aa0f4c17991db06160b02bf8c65512495fbe0828550a60f1954bc3529585e61b543b786ab0c120f4c1fd825523b6247448a8921108a2354473907d0f9e) (q (ReplayFast.packedGroup 6 0x4cda6e1c1472f3d1fc641987f09b8315c44084db38c22184c8d14d81890e56ea6b3c6110c2a228ec3984588fd303b4062869b0d42184c32090d909de14b42a38585114650143f44d4f9c022f846f54b5f8c22185424f8b5e9a33102403c4d0380a20464c0a4ce38eba19d260fcc1f015932fe24d8a2e993715b4aa64be58e1e014402a85909697013c94e4b4996925144bd38ce30d42184c6e385bd312232fc02380e917ca34642ff8dc51b96517425295110eba1d846e08d031b9236040a48b4b091208e464d833300a625b431b8d4e99371a8434a8c9b09d600d48aa8437271e359a68cd7a719c61a842de9891197e0454a28803f0c2e18544b290811482062c68194e30ab52f96bd38ce30d4216f408a8dc70d2a370c2718601288a2f945654b51886e509a5a4cb4915fa34645a88dc29a332d2457e8d191b8a17fc6e34d1996925144bd38ce31a3a17842be8d03169629225a4d7a719c62d24a2885e10ab600fc35081630b6601dc4fe85bc969334646e08b49009e5e9c671936d22cd3466a288d1928ba127424c8dc51b92370c3018c64969332fca2897a719c61a6c350845b16921774295855b1a3b058ca974b4988b62d24a2885f11a3a340c2be855a9a3b2d2403c94510b8e1c3c3088131031616442ca8a43300a291a5a8c6011b8d2d265a48dca96975e9c671818303163474c488cbe969351442ef86132f4e338c2f396171a061e946d9818d148a51442ef85e70bc61e946d997a719c6585c681818d147e184c30a847f1b822d2cbd38ce32c2e340c308856d08c637145a481630b66195c2548dc896972d745a884631695626e0899102a93318443099498b1331804565439d82260e72c4bc32718d16256517855ab12717d40a481ccb123013c9b658318c261854c18588f853a081ac0ac6170c2a00f4c0a588d847a0b34888588b90322174c44c15104620cbc1c85887846e54aaa7ec2d129f962163fb9342b107132405958818662049a00ad3990c6e00542344be7849a1d8c5f3587f81ee0732c3ec04b045a1f4ac3dc71328e20d44990586f852e0c22c35c29d0a31619604b80ba9b2703a407a8cb49aff35fc6c98d7caeaf1c3cc358766a8b7195c32a8b14a80b060c0c28cac980f173c60353ed809e014c17553d78dea43ecc1353938e1e1844309986f0ecd4db601f86170c2a027c08a8032a6571c7c3bd51ef902a072a8d2c33300e2562a848cced194a4e0c6864d5d9aba37326dfc4ef0c81365e24484871be535766f386371aa5345e68b8e009a33184c30a847b0bba11e268bcd5d0c6e375a640c2492c6531be7008dcb0c36350a635d78115892dce5348ab107b22dca633d2bf11a2543a61cc101003300648424c318c22185c9c94be5993613246e14bcf8c22184c1268bce97b3325c6cb84c71b3d2f3e251867a978b080c1a382a896fb345c21b8d1896f7062c6574b778482088a5abcb3f30c22d5a5b9c3d118712dae6b78d3f04ee328a5b0c231046a34ba5afc4dd08b12c9e6e886011b9928be30986150b0211ea513cac5144b61845804a178e1e1c4c309861706fa240c99549df8e5e18ea30ec039046246a22d2c247145e13b625484ec873b06b4a7140b981f6021a03cc61d1632184405c87bd0f7e043c1cd94af0ebe01e46158b7716e628945e240798c3a02e43df839b0f7a043c58c86110c2601e46338c6b17b24fb45bd4079b0c20e7405c87bd0d2a043c30e87bf073601e40ba83ed0f190e7630e80b90f7e1d7c3b0839d0f7a043c58c830f0b4a289c50b89df16f9289e51382f7164d289e5af8d72942f35cc5b5842f083636f24efc2f713bd16966f98d6d05ee2df205cc61d0c22184c05c867524661d8c253945b0c3a184c30880b90cea52bc91984a31a6e1274240839b0e8a1d8c3298b611632319c50b8c6b17b21aac3678df51a86375c9f681eb16f6043c6379367123a235437a82fb02ae10bc2d28dbf0ada0d846884a2583da350205cc61d163238045e791ef163232045e794af1a860e6c35086110d2a184c30a86550c36289c5128be51b9607b4250845916fa477c84880b909d12d8630e8b1916ee380461186110c2619d49198763094e516a30ec70f0e2618443098b610cea18743b4986b09520dfca2f8c31184530ce6a18d7704ee32a2618cdfb0bea37fca889166982f350c6c7832f19e118765b08c330c26184433a87bd021e18743ae8b19234a2c0460b82f71862519a8d2cb6118661ef408786130c2219d430e875d16d6305c5804d598c22184c63dc07f00fa19e2618cc3316c21a8c3088613094e19e4120920f2eae2c9e0e28b26982f35b44efc5ff1add18765b086110c2619d43ae855b1632184461586ab0c262d8433a87bd1846043c5b989df0d2a1e341e6875d1866194c8c9870f0e26111c251855f0cf209041bd837f07f2044c8818c1711ee23d44619053257e18745e2870107ce4f5c5f84c178c2630c4367861118561aac37a978905e2305c5cc80d730c931d638e8c598d9e5012619c6130c222d8433a870f0496468c03f84a9061e1da408787bc96c32c643878b6118e92f3e3098c3296c32d843df4b5f8c22184c585865518d607145af4b7d8c22184c5be4b778c22184c615865518612d866ac8b610e1e1dac3a287130c2616bc2d591f9190231ec6c68d411baa00e41188b7726da35cc0268d8d0c26) (ReplayFast.packedGroup 6 0x34f453c8c9a9a7b329c6518d238bfe526a1cfc70f0ed60e7c2b44ce98c22184ca5b4cb58c22184c023896712d6333432a897094f3125453c8ccc993700d430887d721961f8c13682772af242b46584c75846e08bc11a8d412926363253cc6110c2a2d2424f84590982184c6cb84950c8214442778c751bf9234607a82ed03ba21fc0ab86110c2a2d240ac849f08b213045f2948b2922234401a8a791ab632cc24a96ae94f32f940ac86110c2a2d2424f845910fe0774468803529220bb4a4580f502ae130453c8ccd19921254c3e85ff21961f248d4919505de1f6c057800d041929e601a86132af20adc3f187df0fae466c6cb8dbf01992346351869b05da0b946518c8514f2323a0eec87f1692056424f855f17ca1a6c3518db3316e326c46882e503ba323c6428ca3192229e615b85ff14ed0776a488b49093e36cc0ab86110c2a11642608613006a07746b78d45196a17fcabc87e3232a37d440b8d5f039a08ac6c081931ad235c4288864091a3509c2af41dd82ae184430a8b49093e116426081dd1aae32cc2ff9579232a37d440b8d470c4310dc0ea41dd8d461a6c5a4849f1b660b9432986110c2a1164260822919d255e415b87e30fbe29e45368095105e466c10697b5298607640ed81dd03220ed4468862099d32d243878713199217fc6fa8cb706fe10dc6348327229d21fe0ac8b49093e21fc2af86110c2a11642608be5194203bc69187e310ba33a2684c24d22ad33a60ac8b49093e36cc6b68c9b1aaa08a46fa98a71b0d326e24f86110c26090433c487f9692056424f855f0c22185422c84c117ca32840778d23232a326c01a8df31a12365c43f8d5519d261f2691c0af2af2023466398911a4533a665086a30d2a184c67498a70692524c1558da31a7a09f45304d0982b22f946508c9b1b2e37cc6e7804d01de00d430886151692127c22c84c10abe010c0298d09198e03fcc48988d1a4635b40468237015e62cc3f18c691bb61152684c0ef006a184c30b95790fc61f7c8cd8ddb04460abcbda8191031636e41b88d089bb7089411f98a72a55326e30886151692127c22c84c10c2619046e4851109de331c6f88c7583264ce22b4c69b0d46184c30b823f044642841af810524b505665f286a10d2a13a42b481591bde3284437c4c9313105662b48b490c22185434a8be50d4213a422c8497094612040428d6728ce055c0ac85a1116a22e48cf919510de22a440c8c75115203dc0ea8ddb193600d42648dd1009a454c11c82331b12524c69f4c9b8c22185c64e804d314607a4102834d193610cc64b4ddb8c22184c5678acd0caa152263ac0f71692184430a86950d4213a422c84a30902184c6fc8ca703aa62ac5678acd0166171463a854882b3055c2b48b490c22185434a8be50d4213a422c84970946120404280831ace519c309856502b237e46ea94bb3156585c567818108c62cda0acc6950d4213a43878159047208cc64d8ddb0ed636242649233a9322b4a6edd49303de34e42b6836519e9326e64694931925056634a86a109d2376ca3386110c2e326c01a98a5292608141a68c93064e325c3a3843302b1376e026947b1bb631a4b5989769937055c07b86a10fa6465464d85bc9bb7374464e84c92931326ec488c9b1ba23274c548cc0993715942b6945129d6322468598a9195915a65a486110c2a1a545f286a109d2116424b84a30902020c03b8d6728ce010c6ed8c9f1bce37340ab803501de013464d989d0fb215942b685692466341c6f294eb23e9627611c82331b0a524c69d52338aca15b42b48d071bca06b4b0b4c9b822a044c64d8d2097cb2f942af502b830a62725f2d23316922d7c8b38d03066652542608be500aa014c308861312da25a44af887f1aba52ec32b86552055626e028989aa467157c35088811b15421e0c295049937326c6834df58946184430992329b0f18443098df51b0e10dc1ca87450ce937d630990871be956b6ad682fcb16b10dc8d458a3b14a329c6508ca3191a055c2ff98a2819f03a43098b49093e51e486c8d97316a51ec5af98a5019e329c6508ca31912327464685ff0ada628e11987d8819f2d245af98a501d2184430a849f08b21304021869b0c2e022cabc87e30fbe1f5c8cd822503de628c02982af0066021c0648105019e062c5b0835f19f562e60c188b2b163184c5a4849f28f243646cb947b0c22185422c84c10abe2d7c021861729266294c58804f01fe624401990af0112089412498b3316f03d40778c90b16762d4c5987d3232a02bc65085ff1945365e6cb8dcf092a3752c5ac15702923422c59d1530fa6206c8ca81cd015e32240c18c8ab1636294a3d8ccd198e33246588c85195a330424a81570bfe08cc07798af8ada1f62c56c18b0322343c1b08dbc9aa301340258d50b157379c2648ca6b1531324abc58a782ae05546c34d9b9b3610cc6c158a5807200d464658a3844a44440f7568f830a5a3ca6154b381ee52cac50c8170c26185c3e981d503de35fc4818d62b13f32ac6728ce7313b13dc59b5873806e00e466a579f8d361a84a4680db0362149aa5dcdf329763752b34cd0f09123412459c111116556ee3af8bcea84f1a84c4885bca6db013c02186a10c221a5430a84a102ca116405c84e8a53b09348574dcb869a51925f0cbe11c01372628986409b8f1aacb344dc5828e))))) (q (q (q (ReplayFast.packedGroup 6 0x54444e08c85199a33046568489270608e41168cb72a8a32ca4e0c7f31692033c25086950ab2359c35081c909d2041426089c116f64ce4277855496f7527c64449c181d2053c01b8b49019e12842ac8d67039236cc26086130c2e062c0c88c892cd2343c680957912064654c3e8cf68fe71a545a480cf0ab2359c35081c909d2041426084a119d6321c2fa8ced0aaa13bc28b8cab2672062c0c287e999a2544466941c99692033c2ac8b5f0fd20724675860119cd07263f489c12f662d245af80cf03921fcc30085fb199234946fb934328ba1fd4593919b210d1fce5a48b5f039252cc0a787e913825ecc30b86112602033c2508de11a76331469085f5008e3794a2e8db3164e379c119848903b907260a787e913825ecc0808b4916be033c250855900861c4c0278097311a440c084811f02be28bc0438d51164e089412581c926ea12142448de68393053c5a480cf009e010c04b9103021204943fe88612f621fa430b861126022d7c07b81c91a760cbc6c247e993825ecc08086170c224c045a48b5f019e156425080430e261fa407b94b319ce34ec690804f012e6234bd893432206354c6c287fd023e0cbc0af808704964d6c6f347e993825ecc5a48b5f019e15646b384c116f6339c6698bcd195606145fe87f3233622b440a81cd00d6151c3f484f719c92ff60c28b49019e15643099087261e36fc6724bcd8c2e18449808b49019e15645bd8cd516be339c4e097b330e6359c26084a100861c4c0278097311a5ec48818cd719b6047c025822702aa28bc67284852cbd2dee0808b49019e010c5bd804f012e5ec4881810929920604c1b80da96f72704bd981010c2e18449808b4916be033c250804319be461c5bd8cf519fe33cc30b861126022d2406785590202010c250918713825ecc5fe8b5f1a421c4c1a9869b0d42184c0af8a2f010e14ac125823d1a2a347c69484f7179933fe0868185299133d60a78b49019e128465b8caf198a32c46568231145e3304026848503b92dee0988b7a99bf053c02880551a46337c5bdc10b299250145bd4cdf9692033c2ac8d67098234146568cf3090a40aa4e0c1010c2e18449808b4916be033c250855900861a6c350871306aa337c68997b1230e52cc028805300aa14ac4e08d231a8234146568cf519fe13dc19889be9a83053c5a480cf0ab2359c260810b2afe53243fd87ff0fee062c4138871102e33246588cb319764c0c2e283df03a9348ea598cc51a0e062ca9d49c18d421a6c02a852b00a6011402894b3029e2d2406785590e260d543098b271a4634ec6cf8cc51a0e0cc40c593371382118c4df4d238c02121469f8d0b1aae089c6e14d1399be053c5a480cf0ab2185c308930130e6528409487fb0ffa218468981c91a4618042fd8d3f1b1237dc118945d1ba2013469ec48522a5348e66f814f0c2e18449808b49019e1564a5081290ffa21845af8d851a76348c11883909a5f12248a941c996922d7c03280f703920e446c24d139692033c66f814f0c2e18449808559294204a43fe886116be344c03280f71b0a348c1c84d139692033c66f814f0c2e18449808559294204a43fb88170ff22d7c250861303aa35fc4818d232346344a691cd850866367a689c81703aa344c5a480cf0ab261cc6b384c1092661f4c509395291d344e6c684331b55337e5a480cf0ab2185c308930130e604045af84a1008633ac6738cdf0c0203dc689805102be28bc8c3808719ca336c112804d090a055421991a89a272d24067855919a2285c0a48b49019e15645af8ce719d618040808d670982128402197b1230e32ac02a818b19ca1214c4f4c9b8c22185ca45930103dd2f1635186110d2a185c6978bc526212f961b281ef28e2352c21483611a9929e607e94fc92cf1f4c8ca80af00164dd2468c7d3232a554243fc0fd2b851156c3880ae873f35441b2947a83bb04349ba4159821a5592067c87f1692056424f855f17ca010c38787130c26185c0ee839f019e259c4688d3d01de115453c8903047a42bc043815b06f929e66b98d231add259e3088613020a35cc6b785ff296d11565a4804302b2127c308861508b2077422a80cf10fe055c5f2861311a234f401a89671b9232d464d8a792355259e5f281590c2218545a4849f08b221fc0ee8043019e234469e803508aa055c6cb8d5112ce1f5c3f18c9a819f07740ac855f00a2008403991933162524c0674c9b83ba21fc0ab86110c2a2d240ac849f08b213045f280430c26234469e8c9b015e436404494790282440a22ac55f0c22185c11281ef2916524c1028a1700a2041422a4c9b806a02bcabc800d199a32cca708cc092cf077443f81570c2218545a48159093e1164260855f17ca010c30b804f01fe234469e80ef12ce08940f78455040923463878c9a873f077443f81570c2218545a48159093e1164260855f17ca010c387861301ea31d4468804f01fe37246cb839f1aa2259c69e8c9ba3be1daa4b3d891006a1f5c3e487e3015e0224005800d011a626c68a938d19e50e7e0ee8613169205644688dc91b2e127c2af989118ea03d443f81570c22185422c84c117ca010c1cf8d3d193601344b3896b12ee195c6ea4c9b806a184486587d704da09dc3f190ad2aa2344a468cb4902b2127c2af81dd18ea03d443f81570c22185422c84c117ca010c4688cb5073e) (ReplayFast.packedGroup 6 0x1a8434a84e90fd21fcc40f81c91bce35cc5e682351b19072640f81590392077411c82371abd072640f8b490c26124c24486211b9a206402a81c90c81077650380691692033c3f485a7103e1a542ac8d670d4213a40a78159098222ac0ee8dc311762ea45be481f8d2a1fcc3f48b49019e15646b386a109d2207c4db8bcf29362f364e0804d090a2f325e7c159019e2d2434d86a30c26185c112948b26da59bc1114bcd80d2053c0ee8dc31a52340c6874ba99a0633e24e0c0691692033c2508df91baa517451789c0917700dc24986f10a92229c3fc88ba936f207c3f992d71bcd22ae5a480cf0ab21fa434a8d670d4213a4034814f03ba370c6908d031a0d207e06787611bd6033c3b081590fe62f8457d47f3819e2d243f98763179d1fce3f48b49019e128430886130cea19e43ae85ab044a091ca2f90d9103e01a40a781d50b4e205c24287f70fe5207e0348d851a76622c31047f380d234e4ad98d828c431fa4034814f02b235ac3108d848fd3056407b80f51ad507263fc86951692033c2ac8d670d4213a4034814f00861a6ca2e852d012e440c084812480d32d2406786110c2601a486c85ab0cea2d24067861300d243642d5855919d6517467685f515fa319467740699692033c2ac8d670982056466c80f519ca0724673848519d618043f48549115a207c455884f0d2a1a8427487f3039e0754034814905fe33441578d0319a606140c38cab19c203ec04b979e8fe72d24067855902b2336421b8cdb19e256ec3b092d719dd1fa60ac8b49019e156466c86110c261bc46788ce319dd07260ac8b49019e156466c80f51ace1304308861716be321c0e48cef17ce336c0aa84370fd2075440b9195016609b413b982519a91fa65a480cf0ab22d7c6438be719b605540ac8cd9086e1fa46558d5919d612842fa8ced0a2e15523f4c1591692033c2ac8cd901ea33ac6b384c12af2465440b81d5039617d40c581850fd233b20e4cb49019e15645af8c87006a01340ac8cd901ea359c26084a100861a6c3518613046e12243f98cdb02ca15a40e48cd701fe18dc1728cab2af20adc3f187df17521f5c8cd81c12f691fce24481591692033c2ac8cd9046e2d7c6438035009a03d46758d670982055421b952b23521f8c2fa95792aa233b465595c519a507260ac8b49019e156466c8b5f190e128402186a30d2a184c0b290a119ae18dc0e48cab009e4624a2a824519aa09dc53041c99692033c2ac84a102ca010c8508cd70c6e321c0ac8cd91ace130434d86a30c260314abc82b705ca1f8c4db882f010e4e6412281d919a905665a480cf0ab2359c25080430d421a540e484e9020a36cc3f98cef179a33940ac8239045a336caa28cd6979b07245a480cf0ab21fcc64386951ace1a8427484c10c2619046e48bcd09de32ac0c5933882b31fcc5a480cf0ab22f4c66d81550392321c077803509421a546b386a109d236cc6778159020a130402684892a5646a43f1842d2af255446708cab29fa334a5e9c1c91692033c2ac87f3190e03bc01a84a10d2a359c35084e91b6633bc08284c100865ec48c38cab00a2011402a957919a233943f181491ead1fce0ac8b49019e128434a85591ace1a840e484e91b661c4c30987f301de03a46538c851b926234bd88c9d191e61ec1a98c930c6e32341978bd28fe7053c5a480cf09421a542ac8d670d4207242748db3020a010c3f987e30ff204a4abf832726422f94a1e8d0f00a2461a5f2c15919d12f360ac8b49019e12846d9861321b228bc2d5949b1a1d1fce0ac8ce90fe52dee0678b490c262f346e48b7b1a3d2f36660945d19952dee3098dc92b8a374a3f9c7f31692033c25086950ab2359c35081c909d236cc2608043194e32d4abc8d29199a013cae294b9138337f4aa78d0e8fe72d2406784a10ab2359c0e48db3098233ac6518df916f6053c0778dd1009a12243f99579015e52f4664800b04da62349ba8c3103dd1fce5a480cf094215640e48db31bf22dec6e88489194603bc675814f006e05643f191950ff254ac40b987d2afe08e40ea8d0b17ca36220acc1c91692033c2ac8d6709821fcc0ac8ca301de2dec6e889c117fa34925bdcb49019e072465186950ab2359c35084e90982128430986411b92517451784ef199237dc685819d267127065a480cf0392056465180ef094215646b38db31bf21fcc0a78037098212244e08cc92af21f8c8ca87f92a5661f4abf82391aae342c1b28d8893832d2406784a1039236cc0ac8df919461fcc021804f311a52e46ab944b1a1505665a480cf09421a542ac8d670d4207242748db30086184c2fa89c1009e3724c4697b130f607bc0ac95c5297237f46e98489212105665a480cf09421a542ac8d670d4207242748db313826234bd8987b03de184c6e485f50fe6053c08285550a2e37f46938ca51ba603bc244815893831fcc0e48b49019e15646b384c1179a51745bd89c1190a32bc65ac0ef17fb4d0c96d955093832d2434a80cf0ab2359c35081c909d212846d98cb50fe6053c08284c1008603a44e0805102be47d40438109044a04949ba87fb0fca55e4653848919392f362fa87f30d2a2d2406785591ace1a840e484e9020a1304250869b19963294abc85550fc614c43fc8a2f2afe34325bdc7f31692033c25086950ab2359c35081c909d236cc082804328ba)) (q (ReplayFast.packedGroup 6 0x240c65e88ab1a060d94657876b196e207c0c3874718ae2d6c231814318b922ae65e8cc7198201a43878611195a16442b6935d031a32ac5a783330365223e07480cf0fd21fcc660806902b20e7c66686170c224c04658861b00ce01940728cb30c6e207c447866711c2208c640826d2b99223e124869b0d461d146678c81061a043c175841d0f71207e6638ccd0e1e1844309876b196e1d1c63847e981d2033c3f98cc100d205641cf8ccd0c2e18449808cb10c3600f40728613094a223c40f8cb30c6e28743f4488f894a01a407480cf0fe6330421e8159073e333430b8611260232c430d803d00ce0394028815f010e08f4659863711162214226488b83b20194a6f483180d203a406787f3198210f40ac839f199a185c30893011962186c01e806701ca13bc4188051111612940af8087089a08f443e8cb3111253fa445c03d019e185c0ac8611260203a465887f31062340c2778cc100d20e7c666861b0d461c4c309888f06ca23946598cbb079253fc31b888b1552208ca6983d52b99223e07480cf198e01a40ac839f199a185c30893011962186c387876b196e1d1c583483189de03a4660806902b20e7c666861b0e1e18446568831094a331c2c8856d15d520c60748cad00d210f40ac839f199a186c0338831198e15b4aaf8464906303a4034815900ca039440f8cb329fe18dc44788332615207e02987e88393018c03381c88fe7056407298310932197c288805500d2111cc4a803d0e1e163c3f4d187142d1996289865f8c261854ad045a783560b4406d439f894e36ca0e4c1c90269077641881328393201c446846482b362dc6c980cf809e02e603484470d42362c2b140699692056403498b716be1fa2034c069029e00dc0ac8b49019e15646b384a100861a8434a865f017213a41cf88030392169c6fc81dd0396282c6fd81650ad21d842d98d570aca61f43f084891a1628bc6e841dd83922d2406785591ace130403480b9194632d4692804303ba342c0289511297237dc0c98cc883bb07242d38df903ba02e465180692706063c24488ba8b4f072406787f31bf507765a480cf02b207246b786950ab2359c35080b909d226dc0ee8be71bf107265a480cf0ab202e46b381c900d2053c0ac84c10c22185c2fa88bb115608942d38cb5136e19943f187f9025255fc193881f040a1fcc0f7943d06ca343a4dbc225046e08e41198bc51abd169e0678159192208dc2d348bb817201a45a480cf0ab2359c26088bb196a3294a2e8c9c91772d24067855901720e7c40186951ace1a8427480690982184c5bd88bb021655fc0c587fb290a1f942b2957921b2327245dcb49019e128445d8dd3145e343245dd45d1a0a544468f48ab839217d45a480cf0ab202e41cf8d6700d2053c01b84c1009a116c3e984890b4e32d433287e30ff255fc40f87f31a5237f4a889668903f37fc68895111a5519965a480cf0ab2359c26080690d2a1a8427481c90b4e32d42fa81590c22185cabc94bd04da19943f9982518651fce308861319c519966948ccd2b8a37f22d3c6110c2632a46718ca681730724034814f02b22d2406784a116be19940af8a2f1a062c9c2d3804d073e4d0c42d87fb017218042fa8d6b1bca37ac2be881f0b6636143a28437046a1fcc1cb40b99692033c0348b5f0cca340c2d393430ff60e7c3f581c9094228bc593804d02be01440a7803700863784242908722a6332411280b88ccb2d245af81c900d2053c01b8159019e19943fd88ab1bc235bc68585fb009237dc6fd945d164e12148a98237046a37e4add8d8891572d245af86650ffa21843fd81c900d2053c0ac80cf0c0217d46b58d071bca37ac024945d164e207c6c28437046a1fcc1c8481f80d2053c01b8b492b76379c5e78d2e8fe70c9c3088617065a0cbc6cf988f1a7519960e480690cca1804abf8d068ccb01a4abf8d0a8cbf205c1cfcb49019e01a43fb9343039215646b384c108aa55fc1cf8b5f0b4e340c68386011a15169e0e48d210c0234921cfc1c9019e328c6458c890bea544465241c980d2053c01b81591692033c2ac8d67098207245af98b70b4e22ac1cf881710321154648988719390e7e5a480cf0ab207245af8159316e01a40a78d67098207541cf87f708aa55fc64887f3191210bc1b08c98873f01a40a78b49019e07245af8159316e22ac2d38653006e128402186110c26207c0b2856929160e7c3e984891bae1d8457e86650cbe318a455c5a71692033c30990d90b56526a40fc069029e2d24067855903922d7c0ac98b7039a06040ea85a7006e359c26086130fe6207c65a85ab16fa4364964947b115608e421b87d3091235a2455c06902b2357c6c18cfb046e12249c1481fa936169a3f9c1590c43324421b8c928b4f2d2406781c916be0564c5b8069029e184430985a70c421fcc40b81d519c651223f9cb49019e15640ac98b700d2053c6b384c10fee11540948c93064e0cbca328c8c8c43169c5a480cf0ab207245af8159316e01a40a78d670982329c50684552a7d169e5a480cf0ab207245af8159316e01a40a78d6709821284387816517ce329c6b989c1196a116c6948455102e07540e6842f315a38046de8ccd0ec20d84ae285930b6511568ca87f708a907761128b49019e128411a82291b1a351c6ac97e900a616c48ab41c982b22d2406785591ace) (q (ReplayFast.packedGroup 6 0x38340258ee11e1242b41668edd1e2a199450f89e70c360794bbc8f0281c7016470680a100963b8478486c90d860b3478a80e309320794787866513cd038e05086c30d92011c7268f092ef23c0c16a8f0900963b8405086c3059a3c5436480591c1a199426389e680b3015c05080471c9a012c7708f09291a144c78780590d920a7c3618edd059a3c5433280e3143d0b36120849d0c8a19e202cc0470a32393202bc0471c9a015c70680fb05b9015e02c826d00ae011c726804b1dc20b6c77e82cd1dce001c02d82771dba50941938347069a3bbc74f842b27410b7602c826d008e4c64726405980ae02840238e4d05ba383407d80970542016405f42dd80963b840238e4d05b63bf41668ee7085e011c726804b1dc20b3477382af000a016c9f442d59e1e03fc2d341e58932125c78784c71e05015e02b8ef680b3012c7708221205a028402686c9135e18f44d5405780963b840238e4d059a3b9c02c82db1dfa109c02b40598142011c726804b1dc209b413a82791dba383485686c125c9015e0238e4d00963b841668ee7055e001402b805900b6343417e884f103a4fa40e595671c1905c6ad681d281c7186c78180d1892e5de2050c0471c9a012c7708f091a1a028403f80e305ae0b7406887f30d4d038e0238e4d014203fc78780fd1dce01f403f804b1dc23c2468680e306be3bbc21b81e505aa5e340b841e5808e393405080fd1dce012c77080e306be3bbc21b80ff1e1e01f40f240e388da3bf40238e4d014203fc787807d00fe012c7708f091a1a0b54bc682230c8a191c5968f150146110c33289b901c611dc51684092e42271a236c0471c9a028407e8ee71dfa10bc07f8f0f00fa012c77081e59e1207940b8c2230c8a3c5433289d08143011c726804b1dc23c240228d0d08da028428985230a3a3c3c853850d0c8a11d478a86650f6626e44988a01250e1cb448c89c7082205c40db47b39e12011c726804b1dc211b405085131e1e14343228f150cca343429190a7286e28b2332c6650de23b9a286cf0900963b8423680471c9a028468682d503ca148c85385131e1e0134111823d048250dc7738f150de2288c31e8a2c8143037c01580290142028c323969908f111b60238e4d00963b847848d0d05ae0b3416e95c905aa3b9c35380dd29ca3c543d98f09088612ac4f987f308da57f4817446d808e012c026846d2d8a288c51686d90a191fcea72936320fd1ece0238e4d1e121bc478786b38932558a332c04b1dc2011c72682cd047a443a32fc4990b4f144c2a8445f873e2e641fe8b90873f102c2028b8c86ab060c0a4845e850f071451b4159865e3aea091c6610da21acc392914912563ff45d291b9237d035651b81c51539033e3a3943280c75d94034403d807a185c30a8b4a80835f5c034401780ce039403480ef01d20564031949d190a0e7cc468ca7191e199464e843d0c6e005c6448041191604440c180cf08d214bca4240cf8cca32742b8856d194a328428b9862808301a43328c9d087a6244ae28c87194a063c2b895610fc1005e077806302b252741cf8ca701d23214c468c8f0cca327431b8041009e52e400b404180d21844309804101aa286a00bc06301de05640748c85311a323ca4e839f194e199464e8637009e01a438786a30e2618443098c8b002e00fc0ad80cf192e0f2455483a919320b440d595332406162c65291890312090c5ac80d58c363232067c017007e626c03180ef02b203a4642988d191e52741cf8ca70cca327431b80690c22184ca388c8d0c36033c0d58b5903863092067cc8b0e1e1a6c35187130c22184c64c83cb030e2aa45ac81ad01a61ecc68c8bae802f03bc0318c8b02b203a4642988d191e52741cf8ca70cca327431b804f01ca01a43088613019e51c4646861b002e286c2d391031932061c09e8b58802f018c077815901d23214c468c8f191a0764034949d190e04343328c9d087a015c01d808901aa32640c3801681ab01a41cf8ca7191a186c64387130c220b440d5920306c23294649835303120cbc59a40cf99166234647839f194e1a8c3898c970792033c06a8c9905a206ac9018361194a61ec1a794a1031228d206ac6130752061c5548a370c6e035432f8c9c819f6234647839f194e013c30985a719320ea40c38947155228dc8818637027e60c464e406382b203dc03180e500d21a8c38986110c26185c01e9301019e52ccc328d3b009e025cc468d9f2206354c08487f30c36379c410888f1a420f24418989b0b4e207c1aa8ce71b6e1ff419884290752061c430812316620a1c0d68d8520525222447c6170c224c0469d833319ce4c0c13695b8906303dc067815900d2185c30893011a761fcc30d8de729666234027803d012e440c072870f0e26047c1c1824b012e00f438786130c2a0b4406d979f0362556c84981630b1d208607b80cf0c2e056430893011a7652ccc468d5303b2013c01e809722060424c32806300ca039441088270ff6207c9c68d06903f367c01e88308fe703dc30b81590c224c040678d3b296662346a981d9009e00f404b9103021261946cf80630fe6208441387fb103e341c418d89b3102339a40fc06300ca03949c647f383b201940f8826d28451fa642d8390819f185c0ac8611260203a4034870f0c260e7c0678ccd1962186c3f98cc110621fa4663888f00a6) (ReplayFast.packedGroup 6 0x3c0426694951c1526464e28964931b013c0288992931701c4010801f09661b142de92b527ee5ecc846817f221242124c3c965131626344c38991137e1c7c4cb89270f96482463289e2932f174c02a980322d627c481889b4930f261c6328952930f25942e7898d1316013c02885c10a6a2c8c7868e890be2062c4c3871f238248242ca8915139640dc31e899a931b25944c58611131a17044cc89910b9e265c5914999931626344b285c1009e01444ac853513273c340c58e88931b25644c98021003e26644c684b32b1926664b285cf164a184416649939326254c4b289c5131625942e083170eea18442e79843164617c485889cb0f75264e038801f0d824ad482e9084931725944c58993138626724cbc2cd0be1264e3088021003e315c0bf82cd0be216e24c5c96500aa014c027898b138a173c4dd899d1336490c4cc853d186217c44c98b231ff217fc2318e8f132e1d743a9864e937725944dd959b1385272e02a8051184926ee4c58965138a26ec4e1c1c513b526ee1e6896513b2270c4e589ba93b31afc92180730042008c03a83e9040204bc316855f0eba07144ec49cb8b9e1b7420588bb06262334479892720a6242c1d783ad02ce093c34385bd0d3a12cc4a0895323d614d48908972938b26440e289ca931725940398021131626444fa89bf2b360f34a27874500e601dc2ca85b30e4a617c4e288bb120e40f44e5498b8e4a259431e8929118a31744c38c670b2a40f44c54c6780e60084a274c5d98ba2592592c5f1164a2c8a62ec63d12522314039802113763174a274c65896644e24ddc1c5137531762ca8725207a253a62bc3e72b3530c602a80510b56309639a8590983f01c400f9084964b013c02886011d16062c7874b2380aa013c7484b21964a2c842318b228a4b0c548e4451f8a4a147c3534bfd835e051215ac2b504524e125fcc0930312560247ed02d0e7a06b41c148cf919e23f25f3c9012a952f962b8954c97c310a40e748d1806a23425e9c18302692236074968e8fdf4bd497b8a5088cb1fbc44680cb001e11925e7c22f056a55da5e6c43d090611325e2c16124912ea60ec94d30cae08425ccc19303992e4601a80e70f912e36ab7855c96fb144c06e4b7b871204a25afc521265d2d3e08c81a111d12d2e39a91ba969301fc03e867c966b1ca436984630cb6237631c88dd0a0d0df61bc92b306f92cc648086770d1928be7eb8e7f09ee3f72516c4a5271d288e0779550943f1aac39485992f15286e394859927e5074636988d510ca14dc0e84a19895a1b4c2834a15963e170458048d78e6a504a215c6b104a20bc414044278e420f54129842711ae10ac6334a0784a60f44b6d4a05844257c43254a0387ca0d3a500c4371f4127ee246844893f3027c0bf81a7227d27de01c92de93e7252c8aa49eda17e075206bc14d026902a613380d7015127ae2a0853717f127a61dc81190705279e4808087230e092c3b349d19202041434691870ecd271e01d84c7091649124e0c6930d3e0aaa4dcd7e526cd26be7378f73057a3d224d6c6af05720aec89e86e111e526ae38f974293531ab4b9449a787f657e24cfcf691c3209f479a49958f0a1b1c1f643358e420cd20acc1591f320cc475a498f89923dda4c0c313264d056619581589263102449849478b821504809493184aa60ea44fc3d9113d246620492ba92074524472d0eb2e852386bf58666917741f481b85d308164c52455c92b11aa5d9a447d0390f31213e36886f49077099420793a290631b449ec48218e6e4d8c81882210ec60dfc98f841b2535207e0248dc2903b1c7490447f387fe543a3d9ce371fe6131c80c466584ca4b4c18e913104421d04af8904e8cbf1504a03463d8b9e316a2d3c5c7227d1476356877e8a1b0f4cbbd446d8f6a444a16ac6c9054d038e06c95b52be1016639d858e807f022c0738c1f2f69007602c808701c600fc23680d9083600742e397cb08f6088416a95f088db038c01f80d90836171c021c143037500fe2e38059010e0074071841b007e050c286846d21ae11e43099363092e147201fc03f00b2021c02189e90b9627b2021c5cf0baa27ea01fc059010e171c81689f7007e280c2e48a14807f016404385c7205a01e4071841b007e007402181430e86533c286859308f24d8c28ec2cd2a6114363a18379044211e42c94497a6c608843b1837888db1d0c8374427a57e0f5441d42d585c2096c18740e380b2021c2e3902d01c6267c16a84b905bb171c2db42d5931e173c4ca42cd8e864d42071c059010e171c81689810b8e40b402c808701c617642e9906313f5038e07185db0ba627b2071c9f70ba22852050c6ad223901662e3902d009e01540718059014227e202cc0550b8e40b40718059133e435450285c914310796029804f0d4a1a7417540e3809e01442e380e303ca5eec16689930baa2642166c5d90bb627aa0f2c05500a2171c89440e380aa013c2e380a18972420a02cc05500a2171c2eb91291409015e02580471e123b8472680a100ae016470680e303ca1b0485682cd1dba3c5416a8ee704ee26b44d486650c363c3c26d8f0285ab03f4b7941e5808e393478481e51e1e0a7e07f865e83cb079478a866512e107960f280e300b2383402b80a1008e39340258ee1048218943138f031dba131c4d3827725f23b9a0f2c0e300b2)))) (q (q (ReplayFast.packedGroup 6 0x351e11a98b48763095420483b09a8b17845be8b3a9a830f9c5bc43ad86260f3c1d64d3d897a335a447c2ed111d34e602087149a5f17946634d298e625fe2213c313084d159e39490e7118a468431c85670e91349e38c88c32475130e368825305ee0ffc1e88795106e4ca447984c28ccb1b9c132840f04424b4c3329169013e0baa691c3df04a64c92690c73111da61a43b34d1981064a1268ac247049a0d4a689c6af0a825e1a688c6bd21e13436246844c91cb2394be34d078f7a1d9209ec2210279212ebb4855e908f0ffc879905525b120963a1874121b10036075884b108e20948cd88fb001a0322681c0ef06a93406124824505450ad621782b52a0d33fe21681d3232e31c2348c60b08c61a42343c3d70d0d33e62ee821e89e71b4c29e84f299ef17a4b6b8144999b2a9c1ec8b08930f04440cb816a83cb0994969840f03ca261a341c7250e5a1cac3418ccd02eb05d48e84ccd8e56291264cc1210abd1d5e18a834e83bb08a49c287ed0192002c00681dc88e31c44bd592050eae487a09ec6e5261a11c406c841b05d6099c1318cc3006604f4b3d4c5f88124b8a5aec243069d28a6399866b0ecd20de12986d105ee20dcb15468396ba5c8462f458b8e02609a10fd2c32232090410f84750e821b94b4f8ccd0b165d4c0a0815f1932336c29844f38c0a5b3c37940ed8d0609543b786ad0daa0bcc3bf891d122a248442288d511ce41f43e7959f057e5b24b219679145210e407684f3045a5a1a67ac04f01f64a72679c6ad25de5f1a13fc03500720bdc13f4cef813205fa3bec3d307fe43cc49390530f961df4380906499db0fecb324ceb806a00ec25686af0a6e1342673c925220a43f2672c3850ed9338e361825f07ca59440ff905d2c993386948916d25252f3e01c804b23aa2f3a480c115034e05fa2b4c9010ad1337e480989a99b724048c44cd99202615266bc9012d713356480957299a724048354cd192023ffa667c901303d2cee4808b3a999b24049374ccb92025902663c901282931f64808c7c998b2404ba44cc392024cca65ec901210132ee4809612996f2404b9c4175920205d2659c9012cf932c648095aa995f24048c3468d92021a324fec90113f91dde48087768ce324043384cad92024502655c90123e9329648091de994324048bf4c9d9202442a64cc901223d12c648084b0992f24048814c9392024282648c901212523fe48088fe8067240401940879202021a647c14d315d263e647898f1f06131c7bc498f899a263a647ce171c2a131470942779c4e09dc79f4c8d87720fc2645c2e929f53226bff9826990f2404252917c990b06448db4c71829604ca633c4c1308d0c2e1fd830a98bb1adcb0e45438d5e150a4cec04d13391156077845486ab04441aa4c5781de624a325c7410c951c263b78708984b1aac94a4bfb8e3248fa4f2c6ab13c9286629b8a18873f10341cf4b7d8c2e2fea428c3d510a100260a3800891fb1bac47e4a0381fe2df225dc317140502a625d80a8983f0f7cc2b4665881e19925d3c2272aed01662ef805897431794be54b5181d2530a592c6d1174d2c8e07397b480af012402b4a29880e5a6a510c6c328ad27d6052909c93e31a74ba049e58d9e45824f1c7712ca5276e38c93e690a31c8442847058e361c124ecc6b127b9272e38c9604938f1c94b0149c5894e42524e1c03b2a3926fe02994b4937b1abcb4049bbaa1617ec8ce8b98936b08d45a840098216049a002c4c700121f8c0578005001e271a4d8c2932b71267607b8d3c9337131c5114465833a051c085857108ca521a4ccc9991fd2064474a4999832a064c740499787c22a6a4c9c42d1f352646833967e8d0f1f2c829831313621a1c1d6433988ae416c0f497a70671263639695ea93171cf40a185ab0bda163a47ec31f083e098c10d88fd05d5261e480817d0d3a12e4b60421592025bc48b3402392e625940278055004608544c28529097214ac4c3898d0b8e45ac49591b9124e1f2c4c5869b00e6008400f85bd02fe25f43c6878507ce58c409787150f7e1d4c2af498ba412254c35684e3088e2e844c5498d8046015402784b90a561b944b6498792ca1bf402a804f004614a42e38985229224ac46a84b92b7e261c4a985410d5e2504b64894e930f261c4be871d131731944b449878046015402784b9042a13a4010801f27ee307c1f4958c8e973c4c0c58e92899716ac2af42158d261a5c2954023804626120edc7bf2485008e49b89651322008c4c3853d03b6262c10a85cf0c02063446689270f9628a49398a20842b180402a804f00a21d2c78341db83b6254a011c1db12a6262c0118051227e17c461887b703d7062c7884023932225942e78987004a013c03b8e8b1d1a17c40118e8308b2262c61887ba804701c400f8447004612ccac3402380aa013c7428483087a25944c885cf1d1617c40ed86dd130e0854495884510ca2354284868f0d0a008c910882c8047279402a804f1d0a120c01d80511c92014c7328cc5008a008c03a82cd040a26f473081eb03da186cabb86f3038207140c6918d05810856be989c883b725944c885cf0dba261c3b8805500a600940278077098214d42568459131a264c8f28e8b1d0a39946618e83113621942f884cb087a120c821892b0aca076cc01916b08d24e4410a49938a6a263426080510316) (q (ReplayFast.packedGroup 6 0x3f46cb830301b6038401580a308f65f82707ce3b1c1d385607a8e149d3b0ba48b885b29cb70efc38a46f99c9a1be472d86f116a512de294849b096d2d6e42593c90ac52d6674e8b5b0cb62d62753c49b23cd3a8e17391109d4315e43284e9d8cc25fd26f2cde10bea379274dc14902aa3baa1bec73d06f93a6604980ca823f047c64b4c2f8cc230ba72dcefd1cb52d4e5a9818303123c3a735d425285a430271ec1931c7938267048f97086a3d6a724ce4903223bea25bc6e90a5a14a425b847a96a73c940c78ed2969b03d473549db95fa2d343948afd13b62d4a2c9c5e90e762cb42c94e75829e3a6a2c9c6410b25398e7678ee49cbf0434a644e3f8f3e0edc38a4c57831e315a71dc237045e08d470e8f389c7300ec3eb87e3099a549c00792449c1f38747074d839b06081c70fc6170e293876112942f1d05383e11882391e65382621984371ec9110e2218476889f01a46f084cd0072186c247844e819b2e448cd80cc988b31146214e07898a310a6b8c053047a021a4b3c9671d6a08cc7504967846208e475446898d12124c0ac8ea88d133a6c07b89670d123a641958e9c8d1301243448ea31d4e10cc300894b23511a2619583811d7238ec40d86010d11259e7598f731c723ad47508601039a011c4fb881a8a77259c2a284930a76381c1978e1f1de235c473a4e079c1e398c76f8d7183165a424b3c96700b635c47038ef104663b62703d57f0ff6381c73a89f71cbd381e3fb8817031607347eb86011c3935c611882391dbe35c47314967806e207c4b3832f1dda390c70498a9008e46aa4b3c81f006e381c71f8edb0992011c4b34f8184ca105c1754eff9ce2062c7744e8183063ba26b8c18b293d32166428e8103163bfa5d5cd7117553de67bc8f8115f93e666bb87148df31be43d28f989fff122c2264d97809e365a72ac0e51c06013c043499b9e3638644cd8f7a9c8b391472a8191031a38f27f8c7bd0f821cc4b6b4fef9fde40642448ffa9fdf124c24290049b8306646e04fd78fea1fec8cd87e52a9214dcabc4e1581de03dc70a4b418a8214f45a04e0381de03dc0748e02802b122400a4d4d8e6e3532736c18b031e39b20f5c1eb1d193a6e0aa81491d35108621081ba9f43013c07d80869f3339346dc4f83828a1cf48614e6b81d203dc7354f818cb65cb27bccc3f0cc230f24f6c14f13da04a27bbcf771f023e227bbc6030bfe3e0a37dc18d25d51be67228db88d031bec34086f89e0318047c34e738d5a1c5c9eb4b95972a297a4d2c4a3087e034433584789347268c4d982f11349386e7588e1b1ce63c047754f739d36062c71c4f5785da3d5a5cec23517393d5e21a91f29e9f1b9cb4f4ba39e4e060c7884b9d82a24e741cb42e584ce47ec172420d97362e8c5ce41d783ae08327a6d3bd0f3e4eba7a4cf490c02180c80e4f49a02217fc80542b582920ad27a3c1852a913c5630c80d0826f042c09b4f09829e5a2c0944f07a4b2158a781d6c701bd323e0248c8e972b0bdc1788b949d2f3c640c58e969e03022c7194efd8326062c78a42b5831a0ad2065c0cb233647ba77bcec91d9e3c624d1c2f705e6268a777d56b02893b8608185569dbb05449cf81289dab060ca4f4ecf8b6615943f0c7e11d974ba4abf4ebb893616040af85b29d3f00ec9224e958f4a1eea748c6950d42139a747c3430e293a2607987c90fae466c3f195490a6a02ba743c3450e293a1614996549d073a0c742823704523d32742ce831e8e08b47af4e83845608e411a8f489cff3d3c1148f608193072c8ce80c89cdf591c84286c1013518760aa861c9ccb08e4b5640118462536442c885b1002208c00881329cc3051ca5594cd072130fe58a85410a7a30fa72cd2fd150a29441e88a869cab3b3c0c58e549c8b061c0c281831c89077615b81dc9c9b06140c181891c9939465208a47016228e271aca87146a07145474e33afaa02b20cbc197293d119628184649c5b38d47288e33098a38b2728c4c709923fc271acfef1c6213348094e1798da13ec27a8e869c2301f41be499f846208d479a40058916001213bc99f1c2209da709c4510065111622280329c1b0cfc84d4e0b8c261d049a84df584b637ce30886c30d4d227e129889e9be31aecc1e4cdb809e336a232c0e708c91d6e3ad951b0e2937be1218291061d376e0f08200916712444594dd38d421a6c29540158fb6222400a449f8206127caaa4dcf894e15526e6c157233132d622c84c11969370e07f804f02ca2f9a67bc1df059e014c2518629215a5d3425893c893d3042ca8c438397064b4c18e8265083a1cf4375837b07060b8c17589e902ba03f467b95d6931b0c4c1e7871f131936fe25e84bf198536f649e86f119cd36e6728818b1d9536de34a87849b673d041978fa49b57020c097884a9b475d143c24d9781fa021a6c9c05100a60de2622c6551889363682a97f29b0f014c1208086936b05544da4d8383c6081a5d5ce35202d2e8e5d58537174536062a0853515c1300657d8acb0a6e2b6a13ec27d0c36297a5fbc53d15152fd639a918497e727ac5fb8c0093d727ac5fa853d17e535fe78d8f270de23caa6b8c5fb0bf240326b6c6990d264fb2672c65319c935a676a818b1cb119a630d848f0cd1359e2e997f29ab74d9485691c49aab12f425f80329aa70c641014d4d87361d9a6a5c41326f9) (ReplayFast.packedGroup 6 0x55024f9cb41168614dc5a3494d929a27ca70fd02d06f9386ea888f3692470a644914e0f9c1e38ec79682331ebd37960af8f829b3f54447114d8b87ba2aba69dc75d1c412cbe0428b2e86831a4c34f869b06820a9a629cc530e2932ce3098739211e314e1a18ede937f43642b149918496365a3bcc1c71385194674792251e624aba26acaf715fe0c2c53b445394e2150453b41fda3fe07f2220c16528ea16ca1e2d45d1ba50a2e257960c851328ec2a08a4083fb07f4229875d05124a643ae92050a9a1ed43b0859505163bc47048294851718444df41fd88a61d7414492050a9a50b494c93970f6a1d842ca8ea31de20a540fe87a51d5907f62ca84530f6a1d741449205253250b42ac93972bc63a8c14a8ef10a9a07f42d785b11caa365c92c86110ec209b41458f4d1c3610cc5ee429595722adc55a8ac3150e2acc2e085c90e3e1de2144c2950f420a2422987b50b621d4c2d783c50882156432844418a9a1b242d7855500e2018c0f0856309aa1c5422890a51db21a9a1e2c28908a61d4c1e289910ab211046298cab8d2a1a8427194951b15314e3a985b1195530762f38cef0b792646229875300c6158c2ca87610f6a0a2414a85c70f4a0f1460e85af0bce4f2c2de80991321307676d87511de23ab45598ab9156a2b0c55d85c10e3a1de21e2c2950f4a0a2422987b50b621d4c60e85591d1e1a5438986a30d420f14271812b069a0a9ca2285bc983b114c03189bf8f6a095c8e546518a9a4e2c364844109d61a847474295a8a2114c3a982891e720a5479893610b6d11061518f331e610a5622985b11e721d4ca288e8e83c3483c2aa854d271601c436482a31db60aa427581e10e2a1144102831b0eed0a2e22997972f710a2622985b10ea61d842d7875d183a1e943d084410ab20a2c14a82431e62578c1448e1f0ca226fc095808718a60c141be4ca182aa4312145c4530ec21d4c3da8c1d0f4a1e84220828b0b623284146829b137e510c91290bb19661a9a655c2572449328622987610ea61ed460e87a50f42110414582ab08a630743b087530f6a1e943d08441051616c479d428b8b620a2c14b8e8f137e1c4c1e2812b18a63cda227cef1089d314ea88839d19550f1684f83c4888330743d087a508a616bc3da87530ec2018c6298ca104865d3414489bf0ac61c549e48441269e12d46584ca18f4250e41ab8ca12cba1d442f38ef11a753286031828d0536026c3538ee5297d314e03185af05320a2c35389bf0ac61c549e48441194212d476143c5878a0fc260ec4530b621d4c3b085af0eba314c79c85591e863c142ac943904863cc4af1946d0c2a139423b8ef10c26367c6f28d851aba10cc60e4f43a8721d4c3b08f4302023d6c38986a1069e51fc77e4f5b8ea63cea7a1cf3b05571a5435182aa9e774abc9124f3988a616bc74dd60f227e5dca69dc32b1c69314e22985b10ea61d846298f05142e3a3a227cde7002e327c69d8e9b089d3a3e747922498a7114c1488c529e6f24b471183f098a7018c3da91c52395114e22991350f81310e30885591e6218ca61ecc3d18a630f429b8c429e671a5435182a89e63058c85d934d0e293cbe00f817e9e0b31a4c0996169dfb561c05e4ef5948a290c51f8a3d17f6292276dc697251d312e349973097df10640dd4b5ba2ea4b22323c6610cb6312a229c6470f3a114c0b18b5b025e42ec08787c096b753bc3e044538c8e0ba43d0806308a60a84147809b0d4e12cc05e4651a4a6110a229c0630c8e1e745ad9253173e3c1cb6892510ca2158c9a584528ca32d6c323879d0f423c1c32882211db52d6e323879d0f42018c3e097af0d8e02947108b5b247212842d980730bce333a5adc6470f3a1e8403187c12f5e1b1c05294ef16b6158c25087150b6602049a78bef0b792d6e323879d0f42018c3e097af0d8e029414586a710f22d6a052d357014a179c0bf4ef19802360429e8ac69ddb51cc81944538d8618cc153871508a609846614eeb893611f2772c4d90ac53b7e0b192248c8f191c2dc4edba5aa57442d946478f82613c363810f2f5e1e8c3cf80a526ae107c0bf4443acc25b4422186468ea31b24274474f8e9e1bf43a84ed984c23b0e65883f09d6f095c1f847198d561c62755c61300fa090406e80e10dce0b9238cc71920d24fca131c2e105ce014c352826304ce111273cd81d006505660ac8f2f1eb20cbc7554e2388264b825f7c6972d392f7675b8fb91f863bd47e08e791c4612242324bbf977e14f45e14b95955219545f74b6996d22e525edcbdd0cc22f6a0acc6f102b130fe61f8afc9d6b057ca3a81430b653ac63ae95589d5b3ad47ce84291f2d0ace13782b3007d3a96c2c8c79a17e4d0a195c32b1d623adc1978f3a972b3e9c7a1832f1d852da66148f7918f22e5417b82f30cc22da263fc15126e90cae758832d06563a920acc1591e7931e67568f5b065e3cc2639cc7918fe31ca609cc130a82308275cc71f304d3ac679b8eb106623e5a70fd557269e387a751c44700d237bc148824301fa5094100830924ba098c37587150f3e0baa1adc35b0e2a1a8c7514eb5885a10cc7d84e7d831a062c73e4b4396822d0a617cbc713d6083418986d504aa1bd4bd283b2979301340248f04978f2f2429e8bc68cff12a433f95b101023a9a614cc2f238630a2759d20f2c653a7633b8e9c9d53))) (q (ReplayFast.packedGroup 6 0x3f147c38ffb1e8a09d4590401b82b2165400d8c8b0bce178c6d1853b1de237ac6f28ba296670b448714a299eae47cc2198f60852b1c4c031834f025d006e0ac85950b5e2ccc32987630bce006c9c793931bca178c6d18ef116862e8c5148a3d1476291451f917b1481006e59985b10e62006c2f185bd22ce1c5425e90b30a9a1d8c77885631c1254341ab82949687171c2f18ef116852cce2d881590e621d9c5998d8522ce36e69128d9f867e1c524f3c10113cd36160318d83a38e1d9a4a3ca4b1476251c5204d6b9afe060c5d1811b0de23c626a9c24524b934ee70c8e370de238c2070d11306f9006e070801b05972cbc17482ca9a6f01dc03985b2803705646d1801a9a57290c1448a490cc2406265dcef1177f3bb480c4b3996723aba00dc0e1165e0ba464581590b2a179c2f1801b0a763bc45d14b458f0a1a4cb714b399d921bc47624b33977e1eb2595cb4516662ce4afc8b2a996708d48aa40e181c2058c39891671d1d304e8098f910de2409a5ffc2972c8d2d1e5a38e5d03163b5a5fbd80d1f292f7637592aa97930bccacf401b82b2538c0af8de5003612a46a742cb82b20b2a5dfc69d0b792d1e0c281831c9d27266dc818503063902070d74701c205644e487311b460c2488a83f2939305646d1854d01c216bc398834187ee0fccbce9275062e184c5df411b9d023c6a070d7470bce0d043d485af0e6205646d180e129c637941b0811b258e184c3088767168e0fc2070c1590bce0d0439880e1222a27225a1cba316852efe6a78b479a2a19e25a1ca43147a28ec5208a4b0e3a47024e4cda307e20c9c2a68ef11e223b145d192ea81c3368c2a689f9139203848718d591a9d27262a68deb139227ca4fcc7310e2a0edc75b49c9a80a34aa1a0c73102b21eb434d8da31bca1cc43d686e90dd6272499790e306824b141f849c98a9a39144f98f111d1a3b140cb8f26878f0f1c1f949b580c61c524b3c12f244a009c84284e090ff095c1f64159a3fe0562227c4af0d8a13a20eec14b03b907f60d092c8817f026405f41ef9e0606d20dcd13f2c4505660ac81b903fa0ba4061958b10f106e60ac8bff037226d44b381ef139206e443f812b02c605642d987c100ee0f9c66885b883df27240dc8cb31dd60d241a6887f2c2e0564645879d165e34ec629947b28da07bc22749c98ac606e425090ab04ad26d64da8e9104ad26d60dc844700d2095a4d1c1491c71259e0ac81b90f821e3434a825690ff179cc0981b98372058c84f85b902c6427c3ce91671dbd1be6b1883f48d134d8c7764651a4b2115c92841b98372056432881590f81194636282e930c64ad229dc32b148228fc2e48a3c837306e429d81590f82566c4258e9a8a77018c0ac81b903fa11041f6853b1c7e018c0ac8de5165e2cb470f453b83fa0fb40dc964e8657292c5208a3d149228ec38b91c08373056422087c10f4a2cbc64581fd0372566c7788209065506e60fe83ed0f3a018c83341598b5e1d4c2d881b902b2156429d938b0ca218b634a86a109c514ee0ac8559037216c43a9865109c31a5435084ea83c7078c1a8426b8fde299c1ed8a9881ab03545524159837244fc0dc87b50ea61d840fe87a50f4218b470d81592b1601c4135844580c6158c27080a484d7026413480631e0e4d5c13141598eba07f40dc87610ea61ed43d287a10c5a386c95b8e1b240a05641358eb3236a0caa135ce1b02b25444902826b240a360c0318f0726ae0294b6889f928620cac907837c84d709a410380631e0e4d5c195986300e209ac131c4b11c2611120acd511240a056443f91b504c614cc7018e750a76259c3444159a40a367c0ac462d90f206e2195cead052b0cac54341599b0639640ac826397ee2a3a0f1cd5306ad06e62d887530ec21d740fe854d03c6588c06185190182591c03e802b0052009caa081b90ab204bc1318f05036a1be44f98a3917923824629834d1a5a379c6c28d6b287e34dc4da42638ab21d74b6887a50f42098c111936483731d740fe81e30182009c01480c300fa591c28c96230a9a1ed42d887530ec218b40dc93bd036a1be44f98a391c120fcc1fb83b706a62e2410141b98c5a07f40f180c1004e591c28c96230a9a1ed42d887530ec21d745a181b9028a1be414a462d83fa078c06080272c8e1464b11854d0f6a1d4c3b087a51686179ca718e45052b27cc7048a3883c715343da85b10ea61d840fe81e30ab20a543168115213e2d1c5ad8ef10b6e12f435080a719ae49d40bf807500e25fe418789a31c12263c4e44b5b87720fca5a3c5b1213e3c14496462d8b720a560f185b10f4a0a54a88892d213d0a560fe87610ea61ed40f187a50c5a15342ca8ef11d5a0a544a78d3d0b7918b61f98c530d46386c1e341e38f6a1d4c3ae81fd168e2efc6098e3b0f462d6c2a685af00c63c1c9ab8ef10b6e3a6c38a8697014e18b41df81e302fe32ec0d28939129225f41ec8bdc9c772efc5a3854d0f6a1d4c3b085952f721a6c38a8ef11d5a0c5414a4e2385e60bc452a4c13968e16e25dfc7b503fa0fcc20987b503fa0fdc1f983170ea62d1cbdc869b0e292d1e2a687b50ea61d842ca87a5177e386c5a34bbf8f4a15343da87530ec207f42ca8b43168f3bc475692b705292d0e1f98b430d460f1a5a1c3f324ea0fda08fc713023d0836609820d17e626a45df4b41ac1e) (q (ReplayFast.packedGroup 6 0xd5c96485b886af14ec4f983568b4b03c40798f8688cb207c63f8ef2888b385459c8e5f1afd11064ca83f0868b0d1449b43579fde3c447188ec51ff6405c2328e8c83eb462c0fa43459cda450c77342759dae063c794420d803644fc00d8159253e08340fe80e12426458c913854d1de207ac728420d80360564b1e921083c3006c2dc40e1803605647aa401b82b2006c0708163022a083413a812f0ab207842ac809905d234742da8efc83c31cc42d781e10c5a591493a87ad035233ba13ac20d01c238ec2f18274852b297c32a8b7e84eb006c070820d0ab213942d794390e62056459087ad035212cc27586c909c2314cae281632a2236e4798827714620d5c52a420d8bc6083400d827505d2570a13ac0e1041a322c00d81632a2205642f385b32ab2494c13a86110cfd09d600d80e1041a179c0b185b324a655642ac8c8b2a22056413a86310cfd09d6070873d1e61083600d80e1022a058c0ac8731041a04bca4a94452c4616bc4f38c531b723cc425d9361183908362f1801b01c2083404f81a702b2045491391d902fd08361068159003603843988441068a1b2c13a87a9022a0a5430989f488831e143c4869518a50a56070801b04ea11141a285af0cf2091c3d48763041a04540b186cb08820a544fa4441803609d41068b5a842b085472d43458e6257d42204275888a08342d780e10ab21cc400d951102b223b43d686930d361ba438a8c530a9a3bac1a291a30f4e179c13a43458ce618cc1a2925c888b05646a6844181c2507c00d420d81c2058c00d815908821d8c22287a90c4a083434a86a31ab24e4cbab85a5054d08360ac801b01c2110422286250352194c2d785590e62058ca8881670e2a0efc3d38c530f120a8c176938f2346092c5cf8087060a4abc2f18c4f07f238b459581eb13d62f1c10683cf185d1e9e1a28247269d18963d4801b01c2045430886c313e9111622087630b5e1cc447687ad0d261a7c6218d212346518a220c5590e6250b43b3951308821eb48e3949305551106680869b13821c541a5934e81c3006c22080e1034e178c99740e182b2006c07084450882018c3128e8f11da1b8c39c93570f4e228a48bcddb0d4d228e04c82e921091e9e36489f4888b110422284a503c1111631280e100c60ba4220801b11461e9c3d48e910889228e0708625240a05642f3801b2a2216544768563088e32145ac89db204e180480c462581c2189233fc67f16b23de40f5467f9d2e27cc80c465180c64d5c0fc462580360ba499f844083f34e5c0fc8e788883006c22080e1034e0ba42f1921688831104070862524ae19fa312c5e301c21104902862509660ba400d951130c61d4427284a10ca20ba4c318b2f02b21654187853b1de9189622080e102b217bc17489f12dc5110607082e900361104645951102b218940d496590bc6485c4518eb28c4b0384174801b088254440ac85950c4a179cb2c88a3a486228c2b146258b8e179c2f192170c491d6e4cf8fae8de33ba40c68f748883038400d8d37042a11043d38e5a8883179c070801b05d2178c90b8b2f191654442e381590b2a23b4710862524864b34acc82091d3a304c69d911310de38d42208b688c4b3214195453b9d2e3bfc37881ea87df0b6c9134107a9422a1a070c0e1094a041c0f0c5e32715041e070815900361cc4252810707de1ea40f043ef91da1eb42f1854d0aaa2c8422b8c7a86fb0df477441078036038408387a90e62078620981e086fb527c75741078bce03840ac87310ece041c640801b2b8a54443d685e30d261a6c38a854d0f0a0df4902875b190a387a1bec3bb07dd07862f180630ac6153426d80a4820f041c3b180e1094a05640f0938f020a092c72e830c83c3056407084a5020e1d8c39885e30ac61534907806308ae47f469089f903c1041e03181590e62038425287671b061eb42f186930d3e1a6c38a85630a9a50e415384572a35038600d8731020e0384031935719de1cc400d80631cb60df2070c159003606a448b876301c10d5e8f984351dfd041e1be87a9020e245c3b187310036056429d84b323fa26d43a88713023a0efc5ad89f502fe1b04014982506ae39648eb8e348a770df43d48107122e1cc400d856300c64d5c38a89f5077e1894b2c8fd886fb245c3b1815900360386a8888ed30360382191c3230065041e3988917003605640d488ed2b521d8ca88810704960df2083c01b122e06a42d881a70ec612a4a8881070a753a46b05958a9b0b02641dd817e922f1cc400d806326ae179c48b906719dd09d66428274922f056439889171b0a3a421f7c33b07dd3ace4a38ef103d5245e75985e70e62006ca888159122e178c3c480630e2a4d5c4a38ef1077e05fc04f81ea922f05643988767122e3acc3d485e700360ee4b2c85b500c6158c38a80a508b20cec35f86c30df13ace2f38731003654440ac87ad0bc61a4c3758785244e32144a34ea39de2404a748d37b0f593a3e254867d048e55ea740d65b14a60f7c5574cb59c6e3b2465a8f2a9ceb1b2414786a69cbb4e4cb76830e96872d0c7ca4e55885a3d8271dcd1d0ab2139200dc8790035387e13b8a309c371b241544e139f5e3e5480c90051fe63c640a580f91385379678c8ee90de23c425a1cf4b0c6e3dfa590c6932edd138e271810309d514ee6c3837883bb03ac0ee427593e6) (ReplayFast.packedGroup 6 0x3a8c77888f083fb28f457385d315b507ae36597ce8377063c6f240c18b5602fc060857d03fa0d040dd80510b72046407096230132583c99f83bd053a00ccb088b48837706ec5b38c13018215f43d380bf068217d40fe85ab2a7207ac08c80e1169e617c4cc8d2a86830d042d580c10afa16a42c180bf06a6046407082cd07720eecc2f89db249e0dea1a9c0c10afa16e21a0c1fd018206ec5b380bf0afa1e9c60985a90bea07ac565811901c2583c716985f08b107f6060857d227d07ae5b48a40837703042be81ba818316ac5b3853b018207ac2ac8341283e314c1a192a10af6418c2db869703fa18ac65d4341818202fc5b385ab0a7607ac1a083530b7a1a5c0fe43539ad6251a1a0c0c116ce314c2bd926a83d7030429d8559096e15ec89f40c18a7616ac5b3834101820d4c05f8b67128e1d448318ef11e2207ac0c6818f244e485c7f0901705b62d2416f857b1d411d465d190631de10d4e2b28b391bca04deabf87f5100204da060c3410a7616ac5b392430b521e142b186930d8e1164068802b005e00c40608e1506a6304c59c8de51fde34ec437804902165e6c7c3823720310d4e96086750482101a1a0c53b017e2d9c8fe85a910f212cc89f857b06820d4c3a8453b8b5602fc5b38b81079a2dfc5cc96ef20c644fc4f985c7190a14ea5cccb67170221e45c8c2cd19192e068fe8b7fa0c615325b4cd7f1ad606242be87a696cf2d9c35085ab2b221efa5b3c5ab017e1efcb8e8e3f11d52d6e79281871fbd07f62ac8c530e7e07f25a6c0e9173126ee07b89ba96571b4464440f381e6620a590c0ef2a99130e35784c29203027c4804a05822e2f12500c14917a527e6356978893eb011c5c849eb830e2f82296c40f22b50fbe0d283ee878b0f142964137828e04da4edc7632ab927462f3964e93831abc5c048dd8daa4a5a468c3bf25151ea60a697a28db31d0450246a5894a2742319c22d1751164e36c88dc88df03bc46841238e36048a22fc6cf2005101e39f8cca875f315429b8c4883373dd478d819b1f250e7e7348191031a390209fc40b027d0d4e38a93571b090cee22f839f080e10045f8409b81361ea20f7c3fd2f6d04fe6c683ae817f02fc09f83490c660d2491580270b5631a4a8989c10f7e51f42f6943703dd04fe05f835308de0cec2d585a9009e05940c086330d4a039470a85631926025c28c95391a1258242288b39006603d407b813f1cc511be19d89f301fe53ec9e18dc3258611bc2d585a902ca06042b194471dda3bdc0cf8cb48677018c2d587bf0ac617b4b8f833b06b23ad42c9435386a62d342d589db0d4b018c2d585a9017e06043198327067642c435292a124611a966098b390f4e17d47844633ae4211021a9c5e10377418c89f854c817f02fcb8d41599bce21bc65340bf82b2069c05f913f2a7105664f585a90b5617848319585227e1a5c350854d017e4cfcb11949500fa0a740dd81590ab2314c319873f258232ea0ddc5e12c1e5c84ac2858319ae11020acc353037502fe83185e1227e15344f585ab2b0a1a8434b960f0b5a1a942ac909f18a638b41a689f50e7e160c31980bf0cea0562352c9eb0bc249ac2d486a493eb01542bf8cd693e3280472a8f7493d727ac0d381a5033e027c4f885ab0f7d27ce07f986293e31cecb6b96c7165a384406f49eb8b56276eb6187be93831cec39a87be8a5b1a8434d852c937f38747074003800652124cacac5156a261e2e78ab891e3405c762954f1e210d4e0d4913f24d6583c0bb8c8d0d4a0d4ca4a8cb091a7024c4c348a38c0261fa3d4ce7521091e9e80b93731f251a962db81791d361a5c352844120e60fca30fc8d30c3d1d6e7128fc31f6a001607780048c8f2a7cb658a88817f191c05f467fa1ea43e4427466d81a219b486c46259c1631a22dac5b51c56131471745b5899213347f642e38d261a64171455181ee03d47c244339f8210cc7d243058aa228e2181c3050606021a2a8ca49146a5b2c51b42fd81ee03a4745400d801a0bf229dca4b149a292435696fa896f18b462944459aaa16f21abcc0b0caa3032165cb670ded078e0f1820884eb03fc91b420d84ea060c0c48f168037111400d40bf98a2313200dc01b227e02fa0acc75b1c2503867978cd0817f056400d914d017e03842ac820d02b2006c93481fd0c5632ec252855100e216e408a8d4b19a107f6254962f0ce902fe00d80bf02b24df40fe85b883c312a48b240bf859614ec08080e102b2006c93480bf114614ec00d8159017e03841068c8b096d02fe31281590036038429d8357041a0b2c08092690b6a38840f08099017e3a149cb867e8d97064c0c78e4e8a770b2c29d94470d96006c0ac90f70e1e1ba429d84a50596083417480e124d24eb43d446cb8f4e14ee0ac801b0596083436580e124d2388403193ad0a75228ea2389bf294d1ea684580bc8f4f129400d82cb041a0ba42a884d70b6d1b2e07081590036394225bd269096e1ec2339ce171c9631b2312c01b227d0b2e00d913f059512de25b82d10612574496a8ea88b6b1294bf743579666483487142cb86ae0834165435786ae11160ac801b26f10d5e2a680e1003605641ab844522261cf487b88f0888b03841ab820d02b2006c93482e91c4216d459c8e151ad635fc22280b11d4916d6889923686af056400d9269096e3bac070820d1c42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19da594cb0115f62b2c2618a5c8cef44d49fb878d0d2e16f408a959b213e36ac9158d190cee1164704958f29da3002517c52517da306c5e1885116e121be5c88bc4850f0a1c10a874ba3a22de2143c215050e21bc3a593f716511d2e4378a2f226a5e843a54a2fa7ee21bc89a8a2f16531e34a7687890d2e15342af85bd0b6e2de45f9811503523ab43aa8d9f245528be1ff959b0f1a53b49fb855b0e961a5c2a680d107a216f42db81a9034e298c52b8a590a8228bc2ff8fda90df21bc562474ba7ee1d2a437d3f710de14945bc486fa26a21bc5f58b6f17820f543a5486fa26a21bc5dd92fd0e9521be396913510de1e323a5c74b0bca1534507cbd717c121be34b94ed0b7a16dc2a6855f02e606a40d3812f0cee50c454392fd13022f5c5cb8b9b1f7d1d2e5078bf08a5731ec9b743c1862604fa143c2152b361e345e393f70d261a5c2ad855f0b6e034408a85f12cb205fca2c809f0a5508563de82870e9632740bc8ab923ba2ca45128b3f15d21b443568fcf193a05e439683c1148210147d992610e3a08542388af687831b440b38a41159610148a28fb312560f0446a8b5514ba58944378d1096ab1cb436886ad148210148a2926112561c7438f88d515ee44cc71a4b3fa54e2d52594cc132e1a49c46718b0115f60fe457b89cb23a22bf23a5c2870f7a1d2c55c84db16022a941ff8fb316522cf643c81a9227d2ca6a76854d18023f123a5c2870f7a2ae48ee84db1482289495386ad0da22a94574898d0bb22a3c7fe92b115f9136e4da8aa4858f1ab43688d22850f1ef450e8bd3050e32740bc85f10a22145416384db17a62874ae28d1929d62ca480f90010e963c4c2b68a3e965347742e081c514750b1e3de8bd3143a0a1c64e81790be2145428882c709b732740bd817d04c6156c13484db19890b1e5e98a1d2b8a2e8c68c901f200253ac59e42878f7a28045948e8116521ef45008bd3143a0a1c2f2854d09661b245b38b3f086a0b1c7c84b67973210d45b382c7858e4da2143cb290f7a28048ee83d3050d2ca63de8a011652300a500ca011f9d2ca63de8bd3143a2b0c59485e50a9a2efc7e78c6b157e2adc90f88e50e3a2aea5dfc5e514022afc54e8ab7156a487c1eb8abb150e287c18a91c915812ca63de8a1d0be212e4ac78bbf2f7e145c28a8b292132096c6f994590ab52efe5d18a9d158a28e49d5840b08462efa59ec74b1e2615b459e4bd3a7fa5efa50eca1d17a5304eb708ab887471aec691430387460c0a606c7ef1585302e7408c03953a29541ec8ac297e33f1c2fc8fcc97c33f1c3018fbe978b2f142fc85fb200d2e462fa8b90941f17d45074bd78bfe18047de4669846619a212ec25d00652f4e80f85f920492cfe2148fe69653108c7498fe706762ca459f4bc7a9aa16e25e2d12d20352efe2ff8fe497534d1c4644ba3956617045614b998bfe10a47f24a1d8bea28725c8c5ff0c0240225c0d70d15712dfe0748e9896d31c74a064b678bfe3e3259cd651035249c250ec5ff2041283e2ff8fc8940317fc7e549b587a62bfa4c8c9912e022fb41eb8bc29323300c5eb83cf1841251e5218a490cae291205bc0b704c51b2e6c08ad08ce701a426684c5193d193e0a1864988360de22d6c72507fe0c4cbb5903c8af703fc2aa456382ca4572274cecd0316394a25ac2530e0d0f1e787818d1fbd0ede034848f0906375210bc21706f10ebe4369596868305fc722432b87f65e0a181c3a1010d056682a8c5e817f08d48d34043817e010c3098069088e28042d581e10c5a2ffc03484470c5a18443098eed02b237e214ccd171439010e83182990bbe0a642bc857b0b8e010c50080bf0b2a16a42d587bf24861e148fe95e10d260c0c3248bbe860730fc1d7980518790a6605f82990e760c0c18492a92d8a5c72181c32b017e0c0c14c873b18a6158c2d48291272e4f242db432b853202fcb8f85ab03c22cb437183b722ea5c72181c04305321cec629971f0ac6283c05f8a0108a21b14365982309d212d46614299808616acc2440a3a3da0b22021d063017e16a42d680a30532028c021857b0afa02fc2d587c114020cac6428303128e314c4da83bb16d20fca181c5c70b2a0c0a195cb910146010c2be85c70b561f042ca8b47060721e419540a38bc2010e2d685a9017e010c0518299809e2ccca65921916cd028e02185ab0f8228042dc8b91227e2ce2021c0bf0b5a16a4021804f01fa028c53c95d72df20c0c0bc83f2814702fc2d685a90086013c07e8d711322532c2d587c101465ba40db83c70b06160414c83030c9e1bbcae540a381fa0b4406f80a30b7d010e0218a010b561f0405f96772f6644fc70181a106820b4c2ac8c531c5a15fc3398c3a96d30a5c14c92b496cf438c18183c68d971bacc37937a875f1b2c1d7853d18812d667d4842d1fc12ce64cc894685a7614430085f5202d0b1e16382d30d4d280605f84a528724e3c2ee913e91e31ab4ad2851c8ea30cbc79a46cb8a820eba315cf611dd23984757453b81fe53ea25bc88908d10ef61de8e5703163b421dec1850306391a1bdce4d1ad2063c71e41c1864e081a09ac815102e20048ca9521026903060888a00817f03045b380bf0b5607021a9c069088e4e2c270854c838336dc03486110c2635dc6fd9735046e005ca4d8b5918e617d40e085c11bfe270c2bc8dd68683) (ReplayFast.packedGroup 6 0x533c3208b4a996b097c3638c4b1db61a9a5f1cbe31629245e83a82470d82245a5e7c229179d1ec62f78ff10f6132c603a8073074a364a64fc3e927ed327622087889933094c3b991cc991b2de43df8440991305e42204c858cb65d0c87d89f899074964b684c7faf86153263dc5c7282d0ebe20483af2f0531de32d8d1292071c9438b890298e71efc3c3428b88ae416c14e828a98db179489f47518ea23d8230fc6ab0c3d31562f28c4898a300c423d4c4f8da6196cb514c4da4e20c247ba452d8e8214b2624c179195a5062620c653187b1b9cb53421b83ce086c148907b05c12f2620d82e697731ac4178825105052e2e35882f71062320c329980888ff11fc5c547198cc21c625c2cb850dee02ac2559794971f5e94b644b6584aa102499449b5a5aa1a32337cc7318ed086610c866f1771263617986af11b9258612a83fb179124f638b8748827b1d0409e46398d9e196cb4b863901c7082c22d80e291b3082c9b2413d9e9e04f2450c7252e110ec620483b08b7f42a423e44d583fe54b20bac653285901e60ba943702ea274456d8ae902ea2bec36985bf15f21cbc20f80791572135457e97590cb6439c46f88f7121e4f64be68a5d29de2a3a26ac7b50e62560a03ccafb15fe1ab42df8af9154a2b6c5748ab9136a01e457e9759281653c203cc1750e6201e40c097f915fe1ab44b08a7709aa2e3c3088525151d224e46c8c828b7f61140ba433799320cda22fc45f155103b61fd80ec82eb304c2df8aa516022ba40ba8ab9112653bcb6948938e5a2bec55c83ff21ea24bc3e7892720a60604a778a5d05ee20dc261927b2d6e10e22dfcaa5151e0c4c5808afb0da22ba4396807903022ae41ff88472dca43d49f1816713025794493889320a61fcc1d6868f29da21e42df8adb0ab62b2c6008447114200fc26844dba40a2bda0bacaff15f61ab458086d100f2136c4c6831715d21cb44b28179082a594449e8ab90f7a29dc5b28a5d02ea40d4201867f19ca2bf25c9caf70e3a2e4a26dc4db154a263457f8b0115d21cb457d86d10d5a2ae4c03871715fa30f42dc46518812194261fc86d125e5c224c6cc3f2d7e263261fc179131b2bfc5478b0115d22a944c68ab8982705e46094c23ae325802609d15122012eb67e58ef90ad63f425c7d5ed2c3660a24f7c7330dce074635781d08b27118c2c9493f84360de243fc65b1ce507e6399893e80f327bc03c8d37196e27bcbf689ef083e01e44f78b8f1a6e07e42f389fd10fe5dfa0fcc9ef00f22e3c69b85e702e605dca778b2d1b56507c71081f91d352e3e4f780792f8128be5c78bac93df01e457e859513de2c0457d8c13145e0fa41f387bf1572297454792430e0a2bda517c59500f22bf44f78b0118261efc22091fd29de28ba609cafb2b362bdcc0285c72efd27be03c8d3715fa2c0457d8aff0da21ab44f7817502f224f20bac7170e4a3ff40ba926093df2bec57f86ad00f22bf438b8b010da21c945c98aa4927b304cb288b8082eb171c4f7407980f2179c611893d02ea21e4517493d96022ba461f8afb0da21cb403c85c70f26249c8298ab918461b1c08797af226a53bc3c28aa5079a2a3c3ae875307fe242c1d68c5314ee1a3c57485e510f22b6c7838c0124be24f457c4c3f80f2308c6208a5d15fe2c0457485c715f65f1449387cb20b230fa620cc2300f22bfc5748b010b8e2becbe289270f96310459c8ab926ce2a3a620c5c716022ba457f8afb2f8a249c3e58aa52b1230fe5478c3d92ca179443c85bd15b630042558d3d127a1ccc57c4b93b00e2ae25c7cb932dea2e3a0acc40902b2242a611cafb02f22a9458086d115d21cb403c95110352059c55c8847125a2a3a5e8c3ff17a21e621d8c3b12ea119c622b8670978b317c5cbd055172d01e603c801b15f527be1fc8cc68ca35c241d8d055076101e62dc84db12ca16bc2d8817924d65dfc0bb913f00f23ac43a98c530ca228ba26dcab915fe2c040b38179154a136c8a394ed178901e603c89ef13f919463288e9a8b7f4c8c5e2409da27e4cfc05e809d0b7d033602380cc97db0c74a074b9397da308c2048b92980b16fc6df9408975b2eb461183fb180928be5178ab8983b3e9421b8f84973710b41aa4b9981160adc60e45f3973217cc5cd4c3b830a4ce2616c22b046a3d2a491c923049258a2614cf23030e3f6a613cc29184e30b458a4c2f810601ec2aa4c219bea096ca294c1d846a4fa260dc08d012638125cdcb9b1f1d300e7cf8f5d086e3db25f9ca03005655c25f8c10526dd1d663ac871497d761347b484291ee92f865f0818703063bea5f0cf21031a3b4a5bfc18516fd2f5e46994112a012f1e944803297472e8c57f4bc596022ba42ea8ada81c304540704bc39252231449591b920d92f0633093c6977f46749874bbb8cd65aca5d1ca8f07c22972383c71f06261c1a5cdc5ff1f152e667c785f91f112e5e204918097235df42de4b71ab2a4212365cef10d952dbe36292b4932f2c7c4cb8a6896cf12cc25c854c96ab1bb46fa48ab91565fca59fc103267d1d2e1108378850f1d2c2ff82869653024404788e6819703a4065498fa982102c2068a6c8e970a1c3008fda850f3f8c3018fdc842b010410a874b050d19de17b898e850f0a1c33b8214945f2ca45524677ab361e343c491350ab61a5c3df855f0b7a04840b38a2f0a4a)) (q (ReplayFast.packedGroup 6 0x2da083ce011bd637ec3008606816f279c1558106816b0e6c01e80b5264202fc0208761016e2a1a083c0690c2236bc7008ca904fa350a05bcdaf19e20cc46a140b5807a01043b0876302ca02d405b81070e1e01a42239321017e184408786a518de25a2087c6950f0e18443098bd9021e047c1ed92ff0fde0a5205bc041016a00f43b18761017e02da05ac03d017e1a5403484470d4202d427394b1190102d601e8041264202fc3b082490ec643745c180b4820f0924bd640b7a6421a5438988ff016b1a543c38069088e18446d78cf11a8631bc5de833117bd00f605a8069088e18b42708103008202fc3898207020e0d440b184a50d2a1e346b1834f047e464c0438225025600f42d598150d460f2430986152fbe185c05b8cc1076e0c9c3a280171816070211fcd6300d2111c31684e102061294123894f010d041e05f82071ac601a422380b509c2130402086130c2a041c3ae89bf00c64d1463485ab002e33ec4e197df1a3e0d546824107817e081c6b180b500d2111c31684e10206010434a870f0d461d9ca3282a5020e058c4b34207816a01a4223862d09c2040c02084a50d361a8c308861302ca1d8c2b48207047e0e8418189d3139a273c66d91eb0caa51dc4d9423f8082059405a8069088e18b42708103017e1a5438786a326220a944b38062840f01043b080bf06a50706034803b194235f2087c069088e18446378b04816b02fc0208713021e1d8405a81c106ae0d3a05ac041021e1d7430986150b565f7c1db85b10b5e018c05f87611ac61d1403484470e261a5430b801703820c9c1a7812b016a2f2cae7948b1aa201f406182070ce62b2c56786011ab9081e034803b047d02d679981fb292a021c05a8c968383018c05f86110c2e070410382051a463cca0e0c041021e018c05f876103810d5e25286a30c221a5430b94fb1dc201f4c3c423f9942362208fca89152a2a3c8d685411bcd043e05f810f0e1e047c3b394930d2a1a8c152823f234a459a1a9c70f0e2636bc21a8f988383459c0b187131b01047e02080bf021e1d8c0b187130c22184cc338247069e284a087c10f00821c3c3b3811f094a1a5405f86a31dc2070208fc10f0e1e1d9c34a80bf0d46047c0e0c2a91a6208fa08fc0410b561c3c0878767295e184c30a80412fbe043c38787670d2a02fc35182a52c46047a087c0410ec60d6a05fc04100d2111c34d86a10d461a5430986150b565f7c05f806302c6043c31684e1283a129414b8d71187214641249863061214c41758d55142d043e0318041017e51c45ff810f0eba28b40e086730b560e5c00d8ad0838301a43088de11a7e37e4651861b098e2b32087c0630e1e043c5ba8766821f184c02080bf0c2261b205fc069088e02fc27081c1008212941a9854b06ae1a6c295810f16e114ae8ff87bc817f01042d581c1094a184c30a97df06ae1d741db8761017e01a422386110d2a185ca7d8ee10a7601f40728cc10a56043cae78b610c422acc55d8abd157e133432a8ca68c4301a43088613141a52dc0e38e390c4114ae02085ab0382129435086130c2a5f7c34d93bb1afe0d5e3878b9d008216ac3b1806306ae130430986152fbe372c5b08dd700d200ec00b951d02aa363a1abc1c10c26184429540bf8c26185402085ab2fbe1d14034803b1ba235bc00b804d090637ec3b08a0b017e36220e0c069088e1844309862d11021de40e08063188a19cc6078c0906ae51ba1cbc069088e18b435091670b6e62441e2895313fa17c20e0c779110201a42238d2d002e184c30a80410b565f7c3a2803b0c22185c6e88d6f276e37e402682371bf61d846c4815522a619a48c6885f1a7e09b40e083968ef3220400b8069088e18b43098615008216acbef8c170ec2282c5068c470ce626dc61980690ef22c9a623c06300d2111c6554c45a92a510a619c6110c2631146234c1791021c3c5cec76700c62dd6a899166910301a4223862d0c260104308875d30ce220412380631bf6510c3398b750c0237aa5bac6a30d2a0a9c6198b7486b70d6c30886131b050d6ea2487450e1e1c4c7cc8cf11b1e305c5ce423f8d461a541538069088e18446b5411f80821d8c3b0869b0e1e184c30b8d4f15f62c344b98d1706ca08fcb1f835b2546034c08f4d5f96122a9c1e98aba9a6b01dc038854e9a6301a422386950c2e0914ae74bd9855601a422386a10d2a139c3088bd91a6a2b3454481ed14ad0d6e1af835a96c3357c5b0822f1a613306026804719811036201840d147136363e9882b179936166fb85fb1bc1360e12398669b030d3c84f4d7f8f561ef26afcb611abd35de14993ea9ad731bc6198a5e9ad301dc03a97e899f705240aa8cfa9aab06bcb0b4d4b8c8619d2642c717190934ee28b854c801b03a415c800c985b30b473f4d3998960a8c76d90ed040913a627481850306390a695c61309724b9a691c07d01025202677c11519dd3486021801a9a331d0c1bf4b4ba15211e24d2d4cf134a2d2a684c3b907d91d460608f1e8c5718ac3a88eae8ac71d842b14d018b2203442ad4b778c8a2dda672cd390ab65d742c64cd798d22fd20b8c0f502e10a8614782a10d4d1ea602487a88007012440a88191002000c3eb46b381fe1aca668c14317e932d60878cb49997180c4594baf8cb619845d74cc7aeb65a52662c4910fb132ee24c8554996f) (q (ReplayFast.packedGroup 6 0x114c54083d300b22a0c1ff8a77206e41f488d95fb14f6172c2e78a7519f229ca229ca6d00b22a0c1ff8a7708a60b3453a872d0b961e5c49390530c4629c4a778a4f2ee249ea311c45329de01645418a6d149e130c53e445394d629b41e7831300b22a0c53b894108a629d43a18b7d20c6181c53983210b9e1b74222816717a1114e53683cf0626016454183ff14ee250439685cb27c61e5c4838927207e414c53f92d90eee059c190831f0889113e39a85ab0996181c2c8834318d101665368059150229bc1e994010e7a29dc04a913f12d229c453586b924120c4c48e8865089e059c92a83f907fa2cb4a7a87af146629ec539898b122229d2227d401227e29c42278059150229dc04a97ed208a28ccbc78a72889f29dc537893b0b2a113c53a80590c461cf44b483f1150229f43568a6d14de0f4c303831116d602544a0913f180a114c0b38fc124aa5e4c2a6444fae4e4ffa02cc44f14ea177c5b0972700b222042af4b6194fa010cbbf444f94de29dc227893b8bce24ea227c44f16ce16da227cb6b16c229f42b2801b14ee1ed453f859914de2d9429e845314e6113c37494370bc619cca144b6596ca40225b5ca770b921734b6a4b6596c229b43d285e71fb60ff45194b61add64ffa070c0e10abd2c9e47681af24d128b63f88b22942f27640f4928c9427284ca2d8bb50cc22eda509cbb3175e2ec212ec26104b905360a6810b26a5274e03e9236841b274c1064a0d87a624c2505c26f11cd27f681c943493cf5c1c47949d3a46e07aa2c9c72f0b25273e3cc94351492176c57146b5895a225c35a49cd81fe485a48bd7211541005e00b8916937f005cb6e42a1802e0a824dbc017244926ce00b93a69247005c49149a3802e3a1a4b4c01726a1259e00b941a92a3005c9fa490d802e314a04dc017013523fe00b954691b3005c79840a5802e0292468c0171ddd227e00b8e6e85cb005c1724893802e33da440c0172751147e00b851e906f005c93c4779802e5c7a166c01705991dde00b91c88ecf005c6694759802e445a38ac0172dd91c4e00b93aa8e1f005cb384707802e582a36dc01724e9143e00b850e8593005c16446d9802e54f2353c01726ad0cf600b833c8d47005c8e34589802e1622350c017275d1a6e00b90b68d2b005c8334673802e4eb2334c017273518b600b937684af005c12b4621802e4ee230bc01726bd185600b90ba8c27005c8584611802e1a9a303c0170e2917ce35697668bd3199431145bf922a40dc48e88df2d6a446c48683f911b111a621e84688b5b005ca0145698f2645ac3968aec8a971ab435c8ad08a632cb42f48cc68a57005c4684525802e1492273c4e7156e28fcbe98ad889cf176487e8a3c89c30c541bf44b78e4e196c44986da88f308fc55f4435802e05849258758878b005c93a9224876f445431140a3802e03f405143af846e48ba135c26b18190e8651a8a4b07ba28e21cbc01717510db6392980083df0d6c0f7840b15390d6e51c83ff146d0d5e00b836c86ab005c9784353802e47421a7c01725490cce36886dd15c10cc6201840915390c0e05f8aa0856b005c9a342ab87ae1c1a152c6df16c90a6636f83ae852b16542f9427da05e16fa008c149002103b60a480ec80d3106c034423f87a6451a10cc3cf0b5900f636a803c840f03d415a420587a220da0fac6e7043107060238e88823f0c5c66c410f84963aaa008c18d0021032607480c881db063467f40bf87a603b205cc14f16f502d62438c8e80d3096c36c406389021122020c6bb113d00f61fd90d0802f018c01e86110c26005c4b489790cae25b200bc06300a2005c01e8d6900aa014c03484471a1e37540a480410982138464d89c28083018c01e80411a6e159405a8d6900e2007c03480bd194e13344a940b5807a35a402a83b700a2005c029804500d200ec6858d571ba237e40a4822d087a18dc25b87c880c701a4223806301721382031c03d25ae02d40208063017e043c00b803d1a3a01a4a218ca7099a254456585f51bfa28b4a2e857d1ae60edc6878c751345043e01e804100c602fc68e8d5920c65cfa05fc0b500d202fc6f384c5313102d6020803d00d200ec223801700c6058c05f8df9091e02d4260862d09c2129468e8103066615940438d25044a043c68580490292486c060410f8aca01a42be8cbf19be37dc6e8809729f2140c66440b58082018c0b180bf1bf2043c2528a2d023e043c02080bf1bf202d40e0807d29f5070603186110d2a185c30a8205040604ac1a68776823f005c034844702062cfca2695392bbe021c69284ef199209b41128d2303f60614987832730ea07d469f40b580d2111cc3a80b4821f01046f080bf1bf200f403486110c26047c6c2945d021e14d42638ca32a72374c56f8ae30cae2b72087c10f1bf1047e6748df8821f00f49194107820a129465740bf807a51aa05bca4b146e0f4c51c40b58d46184434a82a716d6297a01ec0b5232600f405a8713017e041c1a7804100c6058c1218c870d2a1e3405b86130c2a459cc4883c50b5616bc23c87bd00362bbc55f8b0d15c2118c6cd410780c631a401e80b5142d02de01e9393016b00f4020870f0ec205943b18249016a524c05b84a5020a15a43528cd500d2111c308861318de0a6205bc0410ec21d8c08380410ec61d8405a9493017e059401e870f0b5e) (ReplayFast.packedGroup 6 0x3abc85a8379125a1d0406d834d1e6a5364008885d04da20640e590bd01ca562c70c40db9ed21d5c3c4823b2e5e302c0ff8675184e3e52048c9f1064e02447b48789181a2b0caff80b387ae2a72048c327011e27c46448a38811f060406d811b1dfe0b5c774818f1f2657147c380dd013e2dd402486f116d635e46ba814501663e4478091a90446075422a8e19102e206c2649195115252f405785470a921ac4048808f2d061b4cb0f40b3838a088c0a2818101b6046c77f8ee9031e3e4cae28f8701ba027c5ba80490de22dac7c882731d5e042cbcd80db1dd206045b5811b0de23bfc024818f1f26027c5ba8145038a088c7c882731d5e042c70c83852b8a3e1c06e818d1af235d405983cd087203cc43b40b381b61bc477f814508aa3ba40c08b6b023601240c78f93013e2dd40e2822304e63abc0858e192b8a3e1c26480dd1af235d47b480b30ff657ca139ce192b8a3e1c26482d701ba544c4778f691e6a09cc3eb90cb11820f7c2e24273844e0fba059c7e5115202cc2a38549015e09cc36980910fa1115611683ef86be3d2a079c4c908aa57cc45287fb0a8e15243f286d301e602bc3588b288447036c4138efe828b060406d8eff0446036c774818f1f263bfc0c0811b05ae18640a28a290de20ee44808eaf02163e447b095c51f0e037404f8b7500922dac264979b185a0e1c1f795232a85186606d811b1dfe3ba40c78f932b8a15ee7808f9085af00d4111c6731c3105160c080db1dd2063c7c98eff0236027c5ba8b6b03aa20544448f612b8a3e1c06e80490c3a3cd440c804f0de246a47328225185a3e540ef82db07de088c5bb84ef06e618d47bf86a708ce10ec01940dd892212142458f8d1efe3dec290857924b1036e0c080db1f26064c0c481951ce23c6c7ba888102320d8404f8eaf1ec205fc1dc92831ed228a41968a8681b72dc47c682d703022dc47c680db0aca16147bf88811d5e00dc09d8487009a2dac06e87d8827703dc07780e91f0e3864a308e7081bb060406d8b7b056a30b409d869a81b72dec0c081450106036c7c380dd0427145c2bd40dd96e23e3406d8f8704260604b0b8b7b028a05747578e671ce203a40c88f7506e230b406e82d78bfe3e42109c48d090e3dec7bf81d7887e4d0206ecf61006e2dac05cd15323521fec05c918e81b70604b0b8eaf006e2dec0a2815d16e23e345b580f70c0612440eb802b0062036c7338e71030a064478d8f7506e230b45ce8b4f145246a206dcf8d0922180c07b815d1ec2585c757803700f602040418b6b29b6036c06e86ed0a423dfc818804d04260dc416b837713e2147c30c8239133e3e5431388ff0cf5186607b8eaf006e46a2109cf7f009a40c41578f8d092202040418f4b185a1f544198213174e2d0c79a94410cfa18a43138df52562589a0ebc18116f6051403d805103ae3dd40c381911e3639c404f95d9246e5f7401941d796e23e3424880f703022dec0a2815d1ec2585c757803700f602040288b6b06e23d2c616804b0faa1f5c8a9883310321f8c3fd81d71ce2061478d8b9d169e28a430c4b9d81ee3abc01b87d70fc63864c548f9083af3abc5b581d70052025c04f8e191e36528ca73968d04da3cd4193820083af036c01982af03ad2dee08c8f1b030e3dd4350c3750d412dd607280f701ba145c7c34b7196e20d5c7ba4b71830e065478d95111f252dae0aa81491ec20ad47744619830218645b2c6731ce1209e0c086728c3303140c2819303223bfc78d8f931eea0d84a888f611f1a05547c885ff03a9092e1268c90848317d45a6410f8982092c0878f7b099a0902087c24b0982209c30c8559021e3e32120d5391c31043e2ff824b049a3d840aa82471e6a00e41208f4b00960894a9c8e1901de2d940878f151efd1866260824b049a3d840aa82471e6a00e41208f4b03b2012c1128eaf104e56cc9d887f704da4b9470c80ef0c321f4a413c24b049a3d841238f35104e20a43fd8b6b0ab256cc7574b6b849609347b08155048e3cd401c82411e96012c112807d1f1a4dbc7c3849101ee1f5230cc24b00fa043c30c80d11efe12149b78f86821f092c1268f6102aa091c79a82411e9607640258225010201f40f881f304da0c9c19792e51d5e386484f810f1e352d9e260807d26dd043e0778225015600d42ac8f8d0bfe2d947bf810f2d7a1244264846e96cb121c05a956d0fb23ba40c085652c2d043e21f85131b924e1c08781812bee13040b74a7f84a20bc446e47ef981a0f6c3f78a988a1b29fc2868ac296c304046bb4a8187a6253a53fc3d307ae2a1a53ec40907f62b1253dc5ab2fb10706264816e808f022c02380ef006a0704ab64a75832210bc15c80c894e73a543d28b7894e31444ad048ffa3c223fa537c1a111010e5e1cb888113490cf65c48631285a5a9419e8d5294db17b403c4a6b8a122194bfb433789860cda527c71d304d134647384d10566142250bc6b105ee20f446a8a1693b30b3454743378da21ac41e88253040a0bdc93d89d908721bdc118849302aa11ba10cc2190b2a0c4c1e796fd10aa1c6c1c4833694671c5c392970293171c945e094349177174c20583d711761a1c48a892720a1162e82987cb0b160caa49dc7b52599241e3da95e88c471cd4303445394de0256536809508a62a041e98623122a609c53e47afa43e310c9e1462394da)))) (q (q (ReplayFast.packedGroup 6 0x43e0008e1901de00d4004819b02aa3c6c7bf804d070a08940c081ad03563e4c4f885f522aa05bc244810e827717148ce950480033e440cd815500123c6c0078f7f009a08940428181264651347c38f01090a03dc2e2956d102a203400040df864e0e42007cf7f03360e14112818109823e44007815501be3c6c0cf81a1034639c44f88f9301d2140c2fa9339182a04ec70c852909ba3dea06fc19b02aa3e442608385044a060406f814b0bea17fc7c98f8d035e27c44e18ea50475052e0c0816f039a386440a881b233622a409d8f7b14223e1ca8295291ce206b47c9413b809a00ec241956c81bf059c07b80ef02763e1c70c84d70b75003e7c884c11efe066c0c08ee90296002478d811101be3e4c2fa85711b8205bc5f2800f1c3203dc0e48f8709de053206fc18103360e142608f911dd2052c0048f1b048239c403e81b11eea27c45cd8d0301ee38647c380970a2e085c06f42419dd20894074824101824c74aa6880309de3c048ca89c314463dec24f8e1884833ba4088804d044a15b47c689c31ef609042ac87f51d5e466c232845d261d066e112808100fa02140c08f6119260914126819b06fa110422a861316863e1c07b8f3500723d2c0258f911e0255b40ab814f1f1a3abc2ac8bf72c8a18c43268c628c273e1c07b824d06fa091479a803900fa02140408c931e96012c1128f911e0255b40ab814f1f1a3abc2ac8f7b17ee18c470344559ec211047c380f7049a066c1be82451e6a00e403e80850102324c7a5804b044a060422a9153103617164518f9088ab01f403a80850292055c7748f8d194a3aea220c19b010a4e2c7b08245049a066c5088bf71ef60df47ca807d010a02046498f4b09de155c26084411efe10f492694fe88833d84126819b14220914042807d0aae137c3178f9117ee425c7c985f515ed0df67ca8493091e3e1c5088f7a83373d841228f35007201f4042808119263d2c025824d1f2a38640cd837d08823e4c0d781a903623ba478d8e7108aa124c24a848f09123e1c7c68f7b1efe15e40a2445581de089403e80850f920ab4237919b1f0e13047a384ef0a9d11067b08e1901de091479a803900fa02140408c931e96012c1268f95044a06042e28f8d0882123c7bd85591d5e002478d810d1f2217d4a644441830208947b0807d010a02046498f4b0096091479a80391c3203bc0cd837d26fe55b21bec14906c23ba20cdce1901de091479a803900fa02140408c931e960764025824d1f2a08940c08f75088239c41be8ee9035a067c7c98f1b011a17147c686190c26053c75785591ef611543ef880d1f224dac0cd46198926123c2448f871ef63dfc289843f0b025502309c4411ce203bc7a5804b0f9211bcab687db098217ec1088f87053e2d0a2e2c157092a17e4ab6437d8302089403e80850102324c12682451e6a3d2c0ec8e191eea110473880ef1f2a05241be8f8d29ba201c2c1c139262615ac78d81a71f250df60a481311c3203bc1268f9500fa02140408c931e960914112837d1e6a00e402585591ef6123c8a987d3100e208c98995cd1e36544c13b44559c32023407795271f2111060778f4b011654243f6882f2769066e78d819b02d50fbe1518c4b1db630821c5c0e9177e2d321bcc819071622da16fc08f03990b663f6919f0b410b5e1a58e6a84e713bca80410f821e3e52120c5592afe3aba0a6c1b7036a523416c82df0c2d02be2d2808d09924cc405741458a224962079c2411f21036e08d881680133e440a681450bea3e4ca888ee901b63e440a28f010bea3e4c0a695110122059400481a9062a184c496952e801305347c881451e0212940488165011e24dc0048e19013258ec081956f24fe021c5f38a43048a2fda004c08f14723e440a28f010bea3e4cae28e7101d20534a888ee901e6024404582730fd6552427782d70fc61fe40048eaf2a263834303836317d50b5eabc84c10a9909ce8ca87f72a4e002411dcf7b0ab23aba0a2c091029a03cc11d86a3011e28d416b95131d5e09cc0a292eb1dd10b5e5f58a38847705340798091011e08ea139c56504e508ee54780790aca08ec75782739b8a3ba42c18968847723bc70692a10ab240a43188bf715ed05360488f91011e3e342ff823b1dd209cc16b8f930ad601e40a68eaf1c1a53b467242d784e608ec7748f911f1a17fc0ab80f30122023c0d481a71ce203a40e688170fee0024757951317d62ae2139cf911f1a09062ff808f148108ee15a8090844703dc0748f8719b639c20a2c36106ca54dc11d8f7481e70c9c048808f01e63dd406d8ee9028a088c1b2953704773d2c73882e1057a114a111c9db0b020d945a195d306ba448c52241458122426c2af40db8122426c06d40f381220c9c84d8eaf06c23ba476580f282371fdcabf40f3811e0c9c04883611dd2426c08d40db9d5e023ca4f4091812203cc19380db14520ee4220411ba9563aba079c09107f2059c7c8808f01b628a41dc80f3146a28dc12b8a4d059a28fc396811b124e473c3cb411ba0a61f2c93d903b146257a452540f381223d840aa8f91011e06940d081a91ce23ba47c980e9048220544008f93271204e427785030aca15ac7bf8b411f19036e0488f91011e28e40d480da81233e4404789f1147202440d180db9f2617d455c409193e202445438f751ec205540478ee925d6) (q (ReplayFast.packedGroup 6 0x5ee43e0406b8a4a0fb2031c6d107fe0cdc9ec404b8e8645dc11090310dce08741338473080e330c0a092ca805701e45204013861a0002007c34b28490026025922c8003003c000800901de03a401540098002023c52080091f1a3e4478084a500123e3400981670ab23dec7c880631ce2024c0008f0100d6585c7748bd711a613bc40987e510f2549ca268e1880d73e442fa8f9300123e340318e7101262dac04785650afa204477440638026018c7c380091f1a00045b5808f1f223c040e08e190ab24cbc7bd84ef0916131459b406380123e340b38001094a47c410985ba80273abc08693430fea20340008013011a024c015cb651c31004e047816a801303cc000c0911ce200ac7c386b300023e340098ee9012239c40318f1b034e3e4c2b585f90012386407781811efe121c6e64063812239c40158f8701fe002470c80ef006a01ac8ca80011f1a004c7748149009206040888a2309820a7c7bf84870ada53a45908807100217e48a988151f26072c0d8851717d65cfc7ca949f13ee08b47578f35017a3d2a015c00900d646540008f8d00263ba40488e710302018c78d899b199600ac2b2856d1f26531c7bf406380023e3424886030012386407780131dd202447388181034e3e4c2b58dcc801300047c680091f0e180c0314009812239c4004856500023e340098ee90ad63e4c2b68f7f298e3dec035882b053e55c4023c4c1008d018e06e800980c6202c45e80011f1a004c77481490302002478d8ccb1f0e28447bd8f91091a17fc2d0406b9006018e0008f8d00263ba40a480911ce206042c1400180c615ec03180131dd2024473880010302336c0b181651d5e3d84085806b13e252ac4048803100221843fb8815311252b4c2d8f351ed261ac70c406b812239c40d8937f1f25018e0098ee9012239c4000818100c63e1c66d816302ca3abca5580131dd23abc0858f61012239c407f880310021fdc40a94ad1ed201ac03280ef1c32025c9a18f1a812f004c0488e710302069484689f10c5501ae0098ee90216024473880ed2ad23dd40d28f1a80c7004c77480631d5e03dc0a480db05bd018e07b80131dd2024473880631f26069c78d80dd2a99018e007816300263ba40a4818100c638640b784c70ab23dea031c0131dd20244738800101f63e8466a84a11efe3dec2b895350a5e0302009c0911ce200040d68f93012e3abc0ad810f0446336c7c385fb1f22004c07d8fa119aa12042508f7f1ef613d421e84c50a8e229c43d80628027024473881ad1f26067c78d81ab012e3abc087815b0002336c7c385fb1f22088c7ba81811c32070426480af00d6288c00987e30fbe1f9c8ca855910f620344568871102e3dec0b685470b8627ac22583ab09f213c4384410f9f1a024473881ad1f2617e40a18078812f02447388121021e03dc0778f871c32025c5c6800102be088a087c10f012239c40a781ad1f2606ac000818130b207344f885f90bf605747c68cdb1f0d043e0488e71033e31e478d40918122003a06ec56500f102460488ee90137060404288030fba234a048c3570122059c0628f7503660af47a583651ec205544f8809a81870d0c303409b830203a40b380c5036602447ba82bd1e96026c40a880d1ec205b407480c302ce03140d980911eea0af47a5809b1032217440b919507523da405e899f312e0e42061c091012603a40c08eaf021a030c77480dd0fea1fdc5fc880d102e3e4c0b49859035e588206ed3431d5d030e75780c3310a200a061c181010902460c08b510fda201404880851dd102f61a6942504da0a74a528e18812302441b8809116a2466c40a80e9013706041b28f6113e205540e54091818a114c20d82e0810b0524989407d893a2ddc3228c50808f10ec4fd402b8ad617dc459400f80123c6a000c0011e36066c1c2809080070604a4f4001800201f40238f91000617d484b8f928007003c001804709ba3dec01d802b1ce203a4733819b02aa0004112818100f255b42b2848d2a9a3e342c08ee8808f00ac738819b02aa00047c3857b00f215940748093137655347c985851dd100ae0cd8155001e000c0008385044a01f40c085190d921acc7c380470056523429085231f26026c2fd8a291571011e07b84d91f223dec300803b0916258cab6402b81b200040cd8385010a18b433486e70c9e11f2007c0030982066c1c281811c320234007815514461f7c8ca880d102e42f44f881ab1dd204440b5400f9ce2399c70c8003098200040cd822500fa06040aa8c3b02de11bc277853919763e1a001c001033601f40428181001e39c40aa80030a9e13bc2888f9326fe0e2a001c0e902aa059c112807d010a3e1c06e802b000613bc987919b102a1712015c0471c31000e7c381550126030c05e802b08ee15940018ee90b0a16047c98f8d17560b64a85400381d2055408894850006201c9d983811ed20a7479a40dd8926122c2488f951ef63e3433685790b71003e000829f1f0e54e470c819b044a060406e85fb1f2606b400740ddaa72055414f8e190b4a00d47c3816f12c655b429f8afa801f3ba406e82ac8003000470c80ef006a00240cd81551e36003c7bf822500fa02140c08f91021e39c409d8f870a9e13bc61d930f0fda54ac5b38f94821f000470c80ef00123c6c046819b02aa3dfc0878ee91b822e6c7c981b11ee9) (ReplayFast.packedGroup 6 0x8402289490026106c2298255083e261436f83cd129e0fe402a805300a20bcc9968439070a0dfc188932705321cb42e3912912bd011620880128043004c010801f211224dc00e897d009e0144120804512f2034411d83ed00e600744be86c700260154211825b206225b4387895908c630c44af423b802600744be83e9081e24e44a78071009e014403a8453060e0bbc4e440d1808a25e402980510e6e0e6c27040738f6a2d1a022c01d12fa24dc02280d1129d01163a2894f00e601c4027805100ea01dc4a183a5071213a2009c24d0476252403980550042007c03b894f002625e44b2804502fe179c2f085e5130a257c2d9895907fe32c42cc8e0b1faa118c4b64045809e014414a4013803a25f44a7824d0b8e08ec4a4807300e20114027805100ea01dc4b980130f6a26141ff97f31256249c497883d11aa414c3e78063127253bc4a192d902ce0a567229263126d004e4a7801d12fa1e140098d6d1281093611d8021003e013c0289635068224da11dc23b126e05e4931423b929e07144b2401d80e2008400f804f00a201d411d898512e6007449b824d129e1014bf989270f964d9c4a282951c8a05fc9388939061e0bdc1cf4295929e25cc126823b130a007449b84052fe6249c3e59367128a1dd4010801f009e014414a817f168e0c543bb87b8852b253c4b9829f07720a540098b8312810a7e4a78973049a08ec4c2801d126e1014bf989270f964d9c4a28071009e014403a965112720c3c17b89c8852b08ec3ba83530f71093600e8937047626142e98964803b09340b3801d02f2252200ec94f12e61ab411d898500e601c403a8077141a08fc00e8940849b08ec4c289730da21ab4039807100a6013c028807500ee253c126894915020ffc50689410836192400e82e1070a223a126c41124c5090602a804f00a20ef211dc973047625e438b8b9f12da1c9c32d807500ee19f436786ad00e2014c0278051129e0904229830d05e6004c4dc93e1135e1e7c4a2838509c1090611d89790e2e2e7c4b6865b129e316449c86cf00a6013c375825b2e9e0bac176841710fe2a044a4423b929e1cc43568775048208ec22982f3049a25241fd95f90a4a2512126c07100ea08ec186804f00a2093420c87a5068909360388965173e25b402a804f00a201dc1cf89370f622fbc2f689590aaa257c29e84631ef908ee029804f0dd63e04010801f009e014411d817f126e39143d2837a8483008400f804f00a2004c4a083b72b5205fc5a38936802701c403a82af05e6004a11dc04f00a2179c210422393f2233c50c421d8bbe44fc2d5839717e9085e3699776840b02bc0edc7310f6a1da208ec11d064605fa0e4d6f71fa1070639293f1286905b6063816c83670bbc53141ab9c46114a0d2c2951f1217d47c541a1895e1b24308419b8d5e15045c794f283131abcbe693df2ce505be788856d1ff502ce05983dd07a62a120b6d7db119e05aa059c0b3150d05ae36984ad0a6e14220b4c5db0dba031c535414d8d721b743b785c10b9e482448e8915112e219481b907723ca23349408793007e0aec38186e082971b4435882f704a61e541e8820511e62e120a0c58d2ebe156a09dc15501ea351a087ce7d1c9103ee78e81891f5903460e280d081e70c1452340e194920e2451a40a9ab2602a2011c5bd097a12fc82f88790b72177c3b38d350045036e07080d101b63272068c52501a201e404840e181a201e407040ed86120002068c0db23fa2ae40768a4101e62c0420287890f0a490c3638af715f6297402182f70ab64f14068844f15f903ce06d8bd481db036c2f0926a81bb0e14af640db81ba01e406d85e12efd037606e8aa501c30d4c04840dd81ba2c0457d8ab901b64fdc56584c3226a297206ec7b501222bec57e807901ba5c8455240dd80f25b142298ab92d96276206dc0db00f225946a240db948202443da8ab915f62c0420280db2fe624ac43288d501ba2ba407085bd01221ed457d8ab91602290420280db01ba5fcc495886511aa2ba407080f3124e414c3688783079a059c0768aa507d226fc41b8a5d0dca114c9ec94b704a2285a079c5f10b6d03b696c927b151e0fac52e40e195f61a7425c84b315b62b2c60086af2ce62864630865308b65a9c57c40dd8da225943118dbf06220f342de963102ce2f4455240db8bb2176c574906315b503062d888d0817b49a49008cc68123290405e97af29de2bf455c8a8f154a0ff40488b010e4a0862048ca41017a2ae4bd78aa507fa2bf4a778a8f07121b1c3c2913523fe2bec69096cb0122157c53b94690f3a18544db922b0e2a4cd46008f9c817b02f42db977f0d3a030457d8d21224e0242060ca5d148202f489f8acb0d7a16dc25c8adb2efe0f3425597230b722bf458087710bb6316c36e892b124e24bc82987cf01822a3cb998aa507722ae420283891b7610e45058e288183290405e85b709722b6c58085db15fa316c49390532efe0f9c06040bd817a2bea060cb0114822ae42028a5d12ca2a941f6927b059a059c66740bd8b8e2bf452e80bd16021c94b9b892b125246e4462906d03b62bda05eca4115fa177c2f1801b15b62ae42af855b0da60bdc44084472c922bdc35f924324ae566c3d0879d0f4a30042a686070c2a2f841dd8950815f16ac00d4097b0221dea048c0e10b71023e375914b082e))) (q (ReplayFast.packedGroup 6 0x2904229837b147a173c51c838b146e099c518840d119a24ac46a838084cf02a45268a4106f628f42e78a390432114c0a58a35071628dcb7f826682b30f540ac437b8432114c0a58a35015229341bd837d146e28e41c5c313079e0a621bec37d04cd0e0652080a9149a086422986df07d24fdc5238a3b05e65dd21bec0a9149a086422986df06f6290451c840d0f3224a4462814b146a1c94be6903f0ca628fc961837c86f729040548a4d0b9628fc67c905f148a059c1bd837d81522934522872b0432114c0a58a351472103488d8929118a1d0c1a997051492251cbe6437b81522934395821908a6052c51a8a372982095461f920a843329040548a4d0432171c2e790611479086610c8a3886d74d8c5224219843228c41b58a37029628d40548a4d07fe1fcc436892f2fe6291a10cc6c704b60dec10c8a4686f729040548a4d0b9e0dea10cc21906d628dc0548a4d029628d451c86d1079e0c4c5e882d982ce1cdc3038321063e0b6210cc6c7015229243df82190f150dae1b58a3107d22e0a1b5ca3904ce052c51a836b148d0dee3878a3c86d70e240548a4d0e4a1c6c36886b105ee4f8432d83458cca291210cc0a9149a1c940a58a3507d228e451b835b0431052e0a594ef14610c96af485250f7d052e520826d0152293451c814b1476291c36882f72eea23cc81b97c706170b3451f414b94621b1451c8a470152293493e8a370296130c51d417d947205f41858a31183e1494524417d82fa28ec35c8775146a0e84995430b947205f451d86b9061628dc90385c114810c2e0be8a3b19c6290c40e8a40834b29243118a3e82fb291c0548a4d14724d9c51a913f0b8e21e40b3823f146e1b6c39184712292290c4958929237223148368266814f583c2dc85b70c0e029c009411d8e6a047446b40f390f205f41928012815328e4051c0950146292c1ef83a1016e5a4c51840959472291c054873d01e61e9452080951462028c3e0830b015e0692185c73d083a03ca0d2c2f706120692079d4f501e50b969ec8a3881e728f451c80f312d228d2079c0a3149602545189059123a235452086bb148e0bdc10b4095812a03cc133c353149103ce3a28266812b28e405180f3012a1cf44b48a3507e240b40518a4b0e3e291cc13891d11aa178c20e902d0146292c52386ad148228f429e82170e2a1eac2178fb084cf028c3e080a881e728dc5208a4707f6028c5258933126a1ab405f830b2bf217045218a3520ba28ea054ce510bc6291c0518a4b05ca292438b8267147e03cc3298a3d0d5a02a447b88f521ce1f2c492877b148a1b8c96380b68153028c52580f30ca628e4ad180a885cb1cc40798a47015e0a263b484350abd08162598c65185e0c120f3c437196504768f18435099503ce51e8e51023a079c51d8267147e08142e380a314961c5c07942678bbe39420f3ce5103ce177c51f41e7823a15940f3820594921d9400d8a4683cf48145218a3d1482287c523411d947a3944398873b0e72292451f8a45023a28ec9028a4317f61664520411d8146292c3988a490e2e1cec51f85c701e75ea452040a38146291a054d1130129028e52082051492028c2cc8a3f0bbe29041028a490146166451f873b0b2a163c44083570a61028e08e80a30e721e740548a448147181c05180a9148a2cb412b80f30ca60dacb3040f3814602a45228b2d07f208145248a39146a03843a7890f12122354829913f051228ec34086af05e61bcc04a868b25520eb451b40a9948208145248a390cb61c9c054890f11aa344c89f8a3a815340f41bd40a39482081452480a3023a1e940548a3b03ce03cc52288d518ed02a608e87a10152028a0f3c11d0f4a1e842e382051492028c51d80f303a253d451e40f3948228e448794ef11d628d481f8a3e8153081438a870729de0d12051c205149228e451886b105ee16b451b83d10e7a095c51a80e107da03cc42b870508c202540f48a4307f21bac81690ef03ce5b3435f80a52c5a181c1be8221206210fc06880a904ce0b9405182ea86fb45949188f5886f7095c51a411d94720dec08e8a3086f70814af4911324ee0d160798452840b1ed43988a390c0e0c4410286930dd61e1c22983cd1a420bcc0ed8001070a0c24676893b146d081639886070f6a08141ac87ac823b0bdc9c080008027004c08e404b8026012a12ec01304b90d060098c04820f004c083433780263122191c01318a90c3e00989b4860b004c33842df80262f1a10ac01304290b66009844484c7004c13142cb802634ba15dc013190d0ab600986a4853f004c598429580262f9a126c0132539047e009811e8483004c69e423b80262cea0fbc01303ed06d60098c7c81a3004c661409b802632f2043c0130d1901de0098cac80eb004c2584033802600ca039c013010d01c6188860680ab1ac453f4053863a0dfa028c6d10595013e35593068047008ca6a4045a0f21e4a012c65b1749008627f961e803f1e544798830803b102cbe84013802600744be8973129e01c400f802500ea01dc3c6959b226a1b1449c9085061e254c22c85570ced004e4a7801307f200744be8053009e01441e68021008a252420f841b130a114c36f805512f21c944c08ee3264e19444a2892b12521c2c188816707d6211445781b51272171c4ff9035070a34644b2809b0aea257a02ac73712e6) (q (ReplayFast.packedGroup 6 0x85c55b821b080627fc8de87bf2672082c5dc936507b62a321cbc37b05ca2a8c20882af00aa249c3e5878f15e61ef455b936705e6100c6268a8c85cb256c4ae82e507522bca172cab700aa24bc3e7892720a624ac46a883d0da21e3c4ae82f300c65dd452d809b159101561bd878f072e114c1d097f321ea446c2e385cf0e462bb48928ad915461b9412a83ab15e60e7c02a8ab714b6263417243ab86f60e84bf985c7224a2a8c1cb845312b625741d4c0bf156d0e861cb845308062ada1cbc37b0da2106c1d483a10ad245241cb813d26c640c411086fd06da2bcc56c86530cd6116c9b2853d04462bac5468ac90c3e4fe40f68a5a87430e841bd43a986f65fcc88d85cf15da04f456c439f86f61b44495839f08a60e5c576856922360e862e3912515460ffc55b439f92560dec55b92b90b9e53b456c439780d204f49b18a5b15b2194c31e8af11c160d4cace8a8d15462adc2138aea871723543c78ab707162b2404d8a5b06f61b441cf8ad9227614cc1cb439f8da214f41cbd70b156d0e2e46a837b0da21abc2a0970b14b6096cb5d8a5b0d8e23549f286530a821abc4328897055e0dec0c086d115da4c1c575942d21b22e8456c85cf095a05ac01f89c08083102c02043818b82240c2a086af0da2231c47986050dee1bcc24a815701ea08dc967437d86f62bbc357853d0da60df439896c7156e016405882f32d921ed447a8af30f9608642e088f126ce2a8c1e68a8d054e44aa1bed10d15de14f45788ab701621f0435784ad0da62bb4393865b0de606244798a8d29de296c4e88c9915450dee05b81c5156d0dae7058b1282830504634855e85430a7415084d92d990d6e22d96a686631b7c2008aef14c62a545828c230f350c96969821a863f0f9c3df8780857f14f439585cf277d0a3e4b48a8484fb14d448885530c09097638b859904b9098e2a687c1202d09762e491c084370bdc076414b851e4dc204dd13f10f21304172825d02ce171c06d827d2db21b44363878d079a052c0d1809b08a6086c19890712fe62a74550892b05e614f48fe884510ca235486487bf0ec260e415f409b81361cdcc25421b88a60cc48388287153a4da41798f6d0bfe3dba04dc14b02e605dcb9e86c709820b943c6827d0c96244c04d803104c5026e0bb809b01a2086a0a5c6c7098209743c683cd02ce171c06d827d2db253bc0a58e35038a0f0454e427d993e09f459e842284fb1b1c3c6913f0982106c17293f90d8e327c2f88743008609f2185caa907fe2af2133cb9704cd0976172825c84fb12ccac78b4b06ae164212ed84b0d8e4fdc1f5827d0c4616ac265844f0ab60c8418f92892456190412e807514f618fc308427da7ee0fa455883eb15362b9cc2580db158a1b1c13e864b24da2a0c58582f329e61aacbd2821684fb2b1413e8a250e6e181c43c8321063e05dc13142e585ca1c4c1928a2729de0d6cb25830a86b753bc54d871315061b5456282f30e6e4fdc1f48ab129e60fec12a886b108a4394105835b16261b9446e904d0d562c2a1adc71315060fa455894f310d623544f2828b16150c961728c9f05ca1c4c1ad898f064a114c06d814b30060dac1e693f686d7249c8298e35038a242c54e435b98da0b921a2d43522362c3a185cac515062ac458e96cb15350b9655980db038a53b451d42e397b62a5a170ca1305e6309a0fdc39903f61d5a153c69f0f4642e200fc6d1003d0a6e0a1967a852f1ed43c440bf8d5a02fc10c88f50c025b2210cc3d30b1506962e59183260a45aa0bec3f9009504e6329936308a503860a491b3027102de0708a450296292c0548a4d02fa114c3a080b7146237c434a8a3682fb05f432981a482fb02a4526814b149605f448e88d5148e02dc51886d105c90696070836a8097012c22940e1815229340a58a4b148e05f448a903722360fe436880b71462247446a8a39081a0d6c1ef82f71062114c5c1887f0ca60fdc52485bf125a35342d580c0816f291c07084530296292c0be8915206e247446a80a9149a1ab436880b7223643cc522872d20624d8c51f84750ca628f4379853727f228ea05bc0a9149a02dc1ad40e1816e28dc0a58a4b02fa245483e90370152293448c8409146a5c24396830a816f291c18e82191472052c525817d122a40dc0548a4d016e20ec229840d1dc6228439681a4816f086405b8a3904be052c525817d122a40dc48d88c5123a237c8dc80a9149a2914341911b1dc60fe42299271146a1c7c14b8a4305362924070968885370c749e642978caa441cb0a820b03d20b8c15342198296292c0be8915206e247446a80a9149a0bb410c8a450dae446c1fc95ff0522291c35686f50ca619549cb8a42843317a451c814b149605f448a9037015229342068ee311421cb418e81a4816f28e412f80b70296292c0be8915206e02a4526821908a63b8c341831d05c20a6c14b8293079259348518a3d0b9e2902170c21908a602a40a58a39148e0bcc3de8000843319cc05b814b149605f448a9037123a237c0548a4d063a19942078b83148a1a0c14b8a4705c24ab410584e7220e1d0c5c48a42816f052c525817d122a41f481b80a9149a086451b8a39016e57ea133c6df2ff908660a58a4b015229340be8915206e086422992b9147108660a58a4b015229340be8915206e45ac1a2414b81520864526814b146a) (ReplayFast.packedGroup 6 0x24ac493892f107a235482987cf063e4b0c4ab8063122d0c7e18f8281125e1f3c49390531256235441e896b00c65c84554431f850224ac46a892f0f9e249c82988df107a03b4bf58063063e3344b908aac863f0a0449787cf125623544939053107a237cbf5806303b617ac48b428183b60a04229838f07fe0c7a1c7c6d10f320a0422981db071e17ecbde8ada871f1b4487986fd0f32076c2b2970b2b4e23cc1608795071d0a060ed801f0ca603b417b826d0f1e0abc20192b90612086c14087bd01b617d42fc85ab1f110d1657292c316210a0657192c30689076e0ed8453050209b410d878f01b61ef2140c6b105ee173c10b90f92571076e00f86530d620bdc3689363075202dcb9081db01b6173c29e821700a223cc39587951551076e13683a9016e5c8420d8281028624b472c801f0ca61ac417b878f01c60e141db84390756076c2e7853d0e5601421dbc6d110ea21cc3e58795155e416454243abae4210e41ff8aa487530a0400f86530d620bdc3c784052fa624ac49788d50f9e085c06d80e3074309b41c2839b0fde10e2140c01f0ca64d8c07686d11dda0a0458d83a330be2ab2140c01f0ca64d8c0768b0f0e563bb427786b105ee48e432090d7016e176c028853d01b5038e39a9876803f1ac417b884f11ea23cc81b828101c65f4c05b82cb0f9623dc461801f01da5c840a1841b155a24b45429367257e2abc553959d01b60afc55442cba1fa0e5a071c2810d620bdc42788f3206e23dc873801f0742101405b831f01c643a455040e3880a02dc1fc86d1027a15a42e3879105962aa448280e30c750e8614086b105ee213c479903711ea1f2c00f867f2fe61bf4396926705820e3e2e98055016e0c7ebde89168583036c57f42818d620bdc42788f3206e210447a88390da21dc422984031dc6094495c90490582446c38187d10a020a042158bb90326076411395490fe20842140c6b105ee213c14088f3206e114c2018ee32092082c42086d104a20b0495c87710e061f44280872307b60c7c88c896915150c7e88d82cd15250a06479903708a60626771872d00aa2ba2076c6b105ee1c940c4801f0cfe100c076845283131d14136865303120a041e6838f0f021a2410d42818e8a09b43c782810f7e086a140c6530e8a1a240c4865b0ca61c9435882f70da243bc0f4831f03b643cc495883d11aa0a041298b8a863f0624329865b0e8a0bdc3c78265063e4d8c549838913fa1014b5480b6871f1d14ba54189831209b43c787450f72086c32d86531d02076c5198307a6c62c420edd36306150626136830703b61fbc0c4430784da1e3c3a287b9081e086a0edc26d0f1e1d143dc821b2c320f340c4c26d0f1e1d143dc821b0cb6194c35886d126c62c445198ffd080a171ca0b80b681db1ac417b884f11e640dcb9b85c70e4a23dc46297cd0cfe101405b90e707f203b45428e0b1552241431c845b1542175486a807481db1ac417b87250cfe0fe420280b7109e23cc81b8c7b2e6d03762cc87170e521d142b28ac501ba0f34076891b118a460c81e8a9b0312382c5b141898b322b14394856501ba0f34076891b118a40f454d87172306194c3ba929907e606249028ad683132b1412e8ae727de6182076c7452522476c56b9257161503763ba8ac50e2e0374bc083dd07be2a6c53480ed0e9a24243e5929115ae2e1cc3040ed99c62c2c1c284bb03d21c6458c40dd8eea1d143dd8ac51f962cbc17481c7144a03741c28389071e10b45148a9b1f660c543ab92b70c0e106c5b08d1d025a15643a083072ab21d6c93f8b6281bb3f2c38b87450e9a3e6c48481650f9654bc96e86011f8901d603a8aee81475b7c04ac1c5016d01d603a839f15ea2a8c0518af101ba2adc1db809514b5037603a80a315e20e7c1dd40a380ea0e7c5518ab70146114c579895b12ba02fc57440a395ea2adc57481c51a52028a03ac39f15ea01d457887b515de444c55b845305e603740764075873e2bd45518ae9156e2bbc00d87450e7a0eac52d81db17ba10741d084b915b2192c0e280a311fa062456480750c2a157a0c4caed0e4e2bbc3a286af0312344c54688f707d60c545108d2715d50e7e1cb8aee87170e2c1cf42a787fe094c1e8971483ef0b9457a40dd956e0abc0ed890701ba2a320edcaf108a61e3c1db81db151a07dc1d48aa283ef0facaf486c7054e1c1c0fb41db8f1e0edcb6592771545037600d893b03b6037455143b795ea0edc55183a907771d14c178af4876f2bcc1db891b118a1c5c3a2969308262a341c4968915da1f0447643b78d5a4d9ca788a8d07a65a4c55143ab875602521d4c4532d960ea204ac45304aa0fec3b9826d07a20c2410d83b715d20714b6f8094876f1ac417986d50dd21b8c3d187a115b22bb46b28f710cb612dc27e87d0875740b457483b707561c9c576852d15460f440e285e701290ede81686d30bc62b621d5c3a127b223dc46297cd0753095c54643a18ca6196c9b18aec872f2ba4172c055124e1f2c49582e508a60e2c57986ad20a62adc9b38a8d072e0bdc52d96571546481c1ff903b0b82059c43c8ac8872f015449387cb12560b94229838b15e62adc9b38a8d0f1e1ef435688d50da25dd44278ac90ca648149b18d4d1dd90b9602a892b11aa211441e837b03021b443c782af05ca2a8c20883972db2296c35882f12eea))))) (q (q (q (ReplayFast.packedGroup 6 0x85a0c4c3210c0d04f62e385c90b9e2bd42d5886e80974324229403f807e1b1c52a803d0d7e2aec304813d158a2654025825306a62a72025c771095a1b4c35789e3208624ac47a90fd2fe645acc158ab707f2012c55e413d8f6a1b1c09e846d0356000209ec7b52701034e2608e2d2c8e3e1a01fc1bf0982153401f87830eea0b0406986c70d2e071405b9585042a1d8475696ab1c1100fe3ba82c1098215340df878901a61afc36386990d2e1a4c01e84ad0d5e0b4c5e985ab0be200fc0d48da2807f07146f68de90da63f845ac842f042e3e1c47a83092c8e248c82182af2c7238c47468f4504e200fa069c7b5027a0a5a01ec4c103122b9401e8ae301a62b9c3da87890a9a2b6c09ecd2117a5034e55a81bf0d5e1b44031892b11aa034c09c8ade81a706245728ab5003e296489a83e915420ffc0c48ae5156a007c52c81bf00c624ac44b86af11aa1b4437b86f30ca61b1c9838add226a0fa455092991516197417d82f9124e414c4ab8955075a1a3c12c89c1015a1f8c3eb81c715b500f60df86af007a2b9c0698aa1027a114c204943512562354b648ab4827b00f457381bf0d5e087c09e976681a700f457380d3007a062457283e90d8e1d14639403d807a27440c48ae5156a06fc110803d08265b6452c8d1111ee439c05b825108a610040ed425187061994105969715bd076e17b81bf09820c242a68f6a807b2ad401e8251016d00f655a81db08a62a840df86af2d9223cc420803d04165b2c54583fb09820c5420f912315b2006c2a68adb0b323f6a0edc6eb03b50996b6f80b684a3071456d42218d9a1b4457381db956a028c56d41898d5e06245718ab503b6088457382510daa40b402c425183122b8c132866104a22b72132cab5037e062457187172b4e2964357822115ce1bcc47a87cb20820f341e995ef1541094655a81bf03122b8c38b95a714b21abc329865b25322b7c5459367123a235409c42218e2e1b443928425003e018c06c98070cc229644958a8b15422b741f2825f302d076e2e3818915c606fc56d92910b82247c3e6976103b5087e329865b26c62b7a0c4c18915ce2ad406c821e827b04f4479407782f201da0c4cadb0b822b6c55a809512ae255469489d10311087e2928a8a83b7171c4ab895515b2177c2f08adb15ce02dc1c090372fe645ac95e840b15be114c3328aa0837f130477841898606114a0a1c73b12d104f681b80631569038e55a80d9a6ce43ac03140d394b203b455a4063803e1b440c4845301a6038c1fc840507fe02dc0a180d900c6294c09e825b255a439c17688f70e1e44ec35490de8287034c0718405016e0b2c1ff83f9154231ec0df40e38da243cc396839681a7062422980e3080a0ffc05b97212f7a034a071c18908a6038c27797d3016e050c0ed841b26c60a6c3a5831513b65c9a071c6d10f32171c3a180e320a60b341aa906306822a84b508a8a8313038c829818920c6087ca798221059a2a2a110c0e3043e086411092b8843f087c0c4906308060944550421f8312418c20186d12e420d4c4e740e381c606fc2e3912501c606fc05b85d906aa0e5a0dfc31d0da24ae4bf9879308a60fe4202868304ca1994c1f92d281c71b4446d813d037e034c1ff87990b8e038c47a81db02721abc356821f0443173c160421fa27e2b1a09cc6f32d9204e20edd11b0da21e6456f85cf15f1034e00f8a5315425f4c05b825107f2100c229825b01a6087c0ed40d38dce0884818829b05d611cc06980d084a31b443cc821f8b9e2a920dfc8db20c604f600f86d10f1e01d439690fd21e61e4c77183f907fe07bc2e3845314a62a8409e825b09725e4418540e390861b443c7853300c6038c03a872d21fa43cc77183ff03de06fc22940e3a0c6038c10f911b15be14f457c421f87fe2a8429e8aa483b75fcc8b5830a81c71e3c071973725725fcc22983f907fe07bc5568143092e5c9a071c01f01c614f429b84fb154a2b2c52e896103874fe422940e38bf62b6a031c6d100c602dc20297d31ace1e6c1cb8adb0da202dc20287990b8e446c6b3821f15f1018e03184110183060487f80550055018e2b281c2803f038c00f80b700f2038c17280e3003e00acbe3892720a624ac46a8845107a1ac417b872d0b96014429e8533018202dc0ed845300c644ec0bc88791de1018e00f80b72276255c0318aa083b7038c00f802b0a8214f405b86b105ee09b4368878f055e100c12889ff0586086c99c80630f7a0a0c1e693f7153e0c8c9fb8ef08183007c05b80e310e640dc06081c3af8e01e20dfd13b154103060718396803f101400f8873071e40dc6b382c0803f038c1cb84050da21e6c00f80ed01821014368879b124e1f2c49588df107a1ac417b872d0bb2014424983df26ce476c21c827f037e070c11c839310be238c47091528183249c829892b11aa211441e831f080a0604071801f0ca603b417b897b1636018c1d08aaf03b6232413680c125920c920edc31d0e6e0dfc5f6820b081e23e422940e3850202dc071831f23b9038e14080b7080a0d1488d892f0f9e007c0ed865301da0bdc3c7877507be10e41c280e320c62b8a1a2c281016e007c32983452586071457c438f8da221d443987cb206e60cc9334345868a076c1aa8aa0868b007c32981db050202dc36883a3068a0c7e0e280da8503076c00f86530502) (ReplayFast.packedGroup 6 0x157a04fc1bf007a00fc02c84c10a9a02542ad84470abe2c7c16085cf2012376404f8af30e6a188c2f080a3910234040628a0503f1027e2e78771095a1b4c35785650e5a5f1c2f880511256060444b886509a102560df803d007e0164260854d163e0b042e78771095a1b4c35785ab15e61cb4be38c6100a224ac4938b1110ca235439981d10a121a7437385bd0b6e114c2f890c9057206a46da904280b3025402c80af0e6200fc01e86d3037e1abc0518ac3013e226447986f31a22299c05e8b090caa04e458840bd8ed64a642af80a78c2a48aa04fc09500b2028c1608731015e1dac01f803d013e2c444888af30c46177c65b833f19ad028e357803d0ca659cc04a8059007e130405185df134a050c66b40a391ee439c3298af3124a2c4404fc6e31586028c160409580b202bc398803d037e1abc260809f0a9a025406980a7017a194c3af967311ea22543e589bd0efe111c1e685611e0a043c1be8c670b92088c2b68f0e821f2ba40158ab90bae10ca05ec0590e62027c01e80af01a600fc053810f017a23d2053c5c100f2029a05ec7cb112a02f44de927313561b6c223833d1521043e02c8731015e034c0df803d013e029c35786d30de61bdc11b818100f234a41be845318ce166c2cb97db05ea2532069c059015e5c9c10e40bd8d5e22543e589bd24e61dfc223833d1abd025639887690eca49a480b8653012a10d405e4095895a02542e4837c813f0164057809f0e620a243b2409f837e0164260854d015e1cc43d285e70c0e02dc2af81171102043c5f09217013e01ec1e2817e812b2ba40158af90bae164a02cc0d312ee25d401f8b1b012a171c01e84ad0da606fc357816b00b2177c578816d1136219444c88950f96232c47986f30dee179c57e80b70b820714302877f09a6150c2cd859704f20eba0b6c5c7095a1b4c283845b08c640c4587416b82d6177c578416b8ede171c25686d30d5e05ac587869108c6141c44e889921ce23cc87082b10ded05ae2e387390dc6074448e8afd0b8226ac9e88a9681a713042a68095007e00f40df80d300b205ac2e384ad02da2c4459a85df15e505b616085df00362bcc2cc900d0f4a179c143855f016e06343128f0a82d7171c01e84ad0da606fc357871702d609742e092912382321448e859f112e219446a84cf0a0e59b423494f7179905ae0df803d0b8e12b42ef801b15d22cd457c903124b2156a069c095007a034c0b685c7007a1b4c0df86af14da02dc063816b113223cc61286f330562bdc329865b14ba177ca168c8315f105b6670816c81a70254069816d8bce02da069c0950b8e00fc01e816d1585025604a803f0f822f5204ac4c10a9a00fc01e84ad037e006c04a980f01a60df457440d381a617242eb802a81a72cd4804859915f10256260803f007a06fc5788afd0b92098a01fc0d3007a06fc01f8095014a13042a6819b0da6371c223855b2e26006a0cdc78d2efe1e245c886bf14e65c4c3ce8abb1d5a006c3038e0d0abd034e052803f012a06fc260854d0eea0b045608789226a5dfcb898a6514e61e7400d82f70c0e3ab47bb831522bd029601f8b79012b00fc01e81bf098202942a6819b0da6034c6908775058221bc3ba82c10bce0252069c1db0f7e1e1492186c7161629a46e382f7088e034a0edc78f003e018c3df892b2026581c0ed419b814a00fc0cd8b1d0f7e007c3c286c714c9066e052803f043e1dd4160803f007a088453294ef152e066c02c86eb0145088625686af2f9223cc64c8b0f038a1b8c132421f8eea0b0455689d10129076e3c292430d8e297a062d7630ab502960df803d007e0f340628ac10eea13042a682c11a42076c2f385df016e2adc5e985990f061e943d0879d18520d3c05241db8eea21bc16040c5958a261c062413d96fa08ea062cac1158a1c9425686af18b60144495821f11aa5d9c329865b26c62af201fc775007a1b4c0df84c1007e1e143c687b5079a1534160813d018a2b1411093db08b6076a110c4ad0d5e219444c892b11e645ac9f28217157a194c9b1821e83b71dc436986af03b6194cbc482bf115623cc55e9037113245248f28703135a40c422941db879a12b435781db156e1cb46308051043e30f455e421f8356114cbd782a51539076e39a85ab038f076cbec40c5807a00fc3c687850f6a13042a68775058204f436981bf0d5e071c00f80631256219446a91e527b65f6c9f28217018a116c229865305da113c1c5872d18c230f453094ef2f5e096c5498aa9108e059c2dc85bd0be21a745e441db856a16420e3c03f0f0a1ed43ba82c130c21dd416084c10a9a071c2d585e110dd071e01e803f0f0a1ed4260854d0eea0b0409e86d3037e1abc57a81c710ca23549ed89112fb61bcc22d8b131882114a0e3c181038e00fc3c287b5037e00f43ba82c1098215343c6821f0bfe37646ee81da843f22c457a803d0982153409e81bf0b2a1d743a9890d0c0e3c1c18a8a9b043e2c4c231872f1d7e527c2bb421fad4e497c34e84532c62066c55841db95ea156c2af92590bfe3fd42318b130e66189430386151e160c441a185730ade1c3454d922b0e4207e458541c7807e1e143da81bf007a1dd41608af50982153409e8ddf1bc6071c46586050b2a156c2af92591fee118c2b68b130c4a3c320e3c4ad0da61abc44b886511aa239c26991e50566)) (q (ReplayFast.packedGroup 6 0x35244458d32800f00dc2d091b1116a22e48cf80070fee20648a98129070e0752005c2b5013e35240058da10c1e182c6bd822b042220b441580a301523652051cd7b013e3524115860f0c160844416800b1b4220d445f80a31b5202bc66e92b7104602f46998629048e4d3c3bb934a817b183c304832f03e502be0058da11af6183c305809f1a9208ac1088835117e028c6d4811302b602bc6ca812f09461d5c4d182470c521cdca4140af8c1e182c04f8d49042220b4415800b1b4202a630686091a19028e30586090e8e08e424a8666812f08f415d400b812e3374307860b00160ad41ab8da51af64adc6c880a3085a3b741978d33015208440578d492b7a36a2054c82d0fb61fdc40a93431a3654446d381950bea073a005c09719ba183c30586091b2a02f40548365001635240608211105a1fdc41595f3179a042494d8d98815335ec6ca80a30c1e182c1ab8d91085a02a40af80950c1a182441687db105621645e6844d072a366424787450b0255646d440a38456028a005c0bd0302025c66e860f0c1a182c304836106ca36446a480c1042220b441787f710561fb49a195f3089a346c0058067033e542465c40c1845235842b18dac817b025c15a92b6815f183c30582b51af608e4054c2110147352404fc36f06ee181a04bc097056a35ec0af822b013d025e634815f0c1e182c04b87db0422027e6a483771365025e15a83271af6025442c8391085a0d5c6c8409582aa05246bd82b519f9023e1088d4880ab00bca6b40518e220d0c4db40458096095c022404b96020114166804b0e5a2ba2025cafb16021b4401f8aa505821ab45c9804b08a62c041608afb0da200fc5528045059a00ac0208a5d04b61b0c93f92990e1e496432990312611012e57d8b01007e2a9416086ad141a2ae2022c03f154a01142298a8f06260b0438f80db13222bec356809707f62ae2022c04514ba00fc06d8991151e2a9457d82c100a2012c75c891520fa2ae41fe92d902ce1c545659747007901461608a8f15f60144580404b94825b140154045807e2a9454783130582011405b9059122a41f45038ab8808b01145808afb00f250dc2f6803d227e2b2a022c03f154a0b0457d82c7157100fe01f804b008a2bec52e80db15721f0410d4045808a00fc52e805515f50116022803f14ba2bec025845305e2036c2098ab906122e042008f631a420fdcb5993650ca65a12025c03f14ba2bec02580559602007c55c404b807e036c5c1825707ed00fe18e805516021cf45c48afb01b60154580803f08a6023c2968af90d9e0e0c10582c115725a4c5479367123a237ca5b89df009500fe1608ab915f601545809693151e4d9c48e88d5063a104caf78d210e7a036cad18653007e1f045c494b7165a29b405484012d62474a01fc2c115722bec02a8b012d262a3c9b3891d11aa568c3298413258e23b43748a09007a00fa02acafb01b62ae416086ad0f1e036403187bd151e24ac493965724e2338c46a87cb08a60fe457b9643149e272c3298d4d15f9012e1aa8ae8808b2904b90802a808706ac55f403f89b62b2a01ec03f00b2011401e86d3037e1abc0218b1f16362b0c031892b11aa1bccbed84530ca6196c1834043809601140218055152e036456040558096010c022803d037e0b345788c611c162c3a021c04b007e00f402a8095013e2e8c021409f8b9e17044814095859a012c0df809f1c16025204fc03d0c7a43f457440959256249c46a87cb0be64a4432d8af880ab012c3928045007a06fc3578055012a0f341668e0b03f60c541cb90fd18c22f0458186c303fe411a04ac7250da61abc8208ffd062a247448a85d50c0e237c46a9037072e1cfc62780631579015601e804b0e2e09b40a68a8f007a012c38b826d029a014606c8ab88087012c01f8059008a00f436981bf0d5e130451990411ffa0fe448a85db0baa40dc05b80c100ea5c9c2a687b700863f12025c04500b22c7438b803f007a1b4c0df8ac52b4e29a450a87170da61abcba1891d112e23542678c250de6111c0ba8b0a808b016401f803d095a1b4c0df809500a216542d5804b008a2ba401585d521fa31840b4892b15f227bc22940458b9e170402286fd2381012e3b784ad0da61abc5808a1515ea172413e80a3238218142798b1308b61bfc46586530e66497c473886511aa012a028c09500b200fc01e81bf00a22c0402a85c70b922bd43118bf5062a02ba02aca1516021b4c35780a308b6015457a87350b2202bc36d809f123a31ac3bf409f8e6a1abc46a809f0de502be50a86af153631a44d585610d6a2472051c4ad0da61abc28382231136226432988950f9623cc4de84d3103a1dfc37b8447161609e4a168a6880ab285458084631626015448e881d13562c2c5dd8a9a80ab1ccc36986af11aa1bcc3298d0680a3025401e84ad0da606fc02a85650baa43f4630892b10ca235428385f308b6194c028802b15f205a4399925f08a5014635785d50e5a014487e892b11aa17cc11b84ad0da6219428480eb0a0e1174026889719d6249c3e585c1008a20744de859b1b19015604a803d014625744ad8ae90b9e015481b838081471304051409f8ca6071a04ac095037e00f401f80590982153458f855f0ab6027c0518af324b2318458886250f7a05ba051c735014656142f082410281028e31187350146) (q (ReplayFast.packedGroup 6 0x3d44aea807d1fa500be7cd8155009a3eec003803502be544478f8055039a20548cd808f1cf6223498782af09de3bacaa0802f25362ff48978b27145e3eca047c49b035a535c01794e280ab544478f849b000e06040c294e300aa39ea026c04d2a223c7c0478181030e538c3508fb2811f0134a888f1f010e3af408680352991021ea888f1f02be001cb0b8d55073a06047d98e7b00c20da44d9406181263e6c4c9815516fe032453a84f7057a3da47e280971ea1013600380351f96055c026815b2c2e3554a758181035a3ecc78f81cd1cf6205440c888d2336217415c82bd210e3da47a88fc506ca021c7cd89932baa3f4a026cfcb090e013400380351d7a019cc208f1f1cbe061c03040679d7a019c7e540319f3608c40184067806e3e6c0ab80b91f36055c1158f5106e23ecc4c981d506f227b2018c0671e7d001e15a80310afa3f2c2c28fbb006a001c03cc5ff1f9d001e7cd8ebd1f96121c0ab8565000d01861b08fb28063161c01a8061056a00c2030c0391e7e268c634403581ee03bc0748fc51c4e518473d40319f36056c2be8fcb0b0a3eec243804d02ae159401880350fb247dc030806586ae3eca030c1571f36264c06791551fa6064425382131cf500d60ad811304561a6c7a840319f3615f47e585851f76121c02681570aca06040d78dcd03ce3ecc8fb8f691326021c8aa82391fa5008673d802102aa0e14176858502be544424d8f1f012629d40478fb309de28ac5fe4021886e16147338fcb002a008401d89891f6e075c8fb80788043055407a81e6802b124403293411f89002e73d8e671f36055451480011b62002c055808b14ea3ecc04a8181030a60840e48f1f0232538c7e5809f1ea22e64136827706ea00547dd957d0b0a02040ad81e30042020c28d92b708f654546ed863f0c4e1842010c03112d2080200acb9904f609bc15b8035046a055407a848700c227d491180cd218e166400a97890a0a008204fc00102aa022c53a83711f65025604580ab000208d40aa80f50396032440b8819056e465442e8f51015a09b413b80df2849023e7cd8a2902aa032a044c0f701ea03a47e28f691cf654e428c86c909ae0a3428782c92919019e7cd822b046a08e47a88f6900ce3f4a036c30f053e2fc4389943a80cf56f4449831b02560d42032c487091a3eec21f8fb680530d9c0c440198d82115ca109205095e13ac8ac8103210a129c00c80290cfa16c4b13812d0ab9018602684870275017e412951680bb31a41a185890c4a4362005c089011e002c67e806119ba042c02e8da100be035c401800b19fa018408d8cdc80bb0224032805d13e632e2032c08900ba32e40328d99001633f40308cdd0c1a182c27785171b4e15c42358891101627a202ec60d0c1e002c67e806119ba042c02e804900ce325404587c5100652ac047808880cb019c64a800b19fa018466e810b00ba02240328d950092183c306843f2a4a369c03695410aca025465c808b033a464204ac09f00ca365421f8067192a0224a928da700da55042b28da5001633f407f95f7098202540c08199139a346a04fc06701de325204ac00b19fa025409a8c5680db002c67e806119ba042c02e8089009213bc2898cb901ce022c0ce806c80cf01946ca8a11011101860328d950ab2368402f8089001633f46d28061192a023c2ff80ef01c101860328d951b4a017c044800b19fa137459f80611a35017e2b2805e80c317fcaa680673171017e04480651b2a002c04f8cfc80bb02240328d95001633f401b805f00c2017466e808f0ab236846d285ff0f52159404fc56b0ada369c0a28d98811336946ce8601008901b6307860d24390196306860900ca01b46868da080db02246ce806d011f002c0478cfc80db01b466e800b293e33f2044c0650c1a18247ff406d80ca1834304806d1b52123c226406d80ca1834304844d00da122c2418d9d1b32002c67e8089011f060c0c5818f1a3632e4ae28da68113022465c80ff0a26373a044c163010e3584254800b19fa02241268d871af607746a440898c1e182c0818c950112352415b8a2d041d02263228b490eba36b2032c03b001633f4442887d1066466c032848100da1234245848f090636846ce8da91b32027c6b0808919ba023c07f8103197232540c58b232a920abc15b84ef1a92571c0188b76811320040058cfd0092183c306810b015e1f0c0c0818b0112280c65c408f8c1e182c0b18d87011d027e032848f1b52122c6ce848d1b42221c3ff800b19fa0254043816326aa3372032c87d1002221441488870076002c67e80a3013e039403280a8813f02f466e803b110e5db46d0800b19fa012404a806f013e358411a8229045e35ec6a48d3306ce236204fc00b19fa012404a8887007601bc112976d1b4202f466e8163014621f440088890c1a182c15d8d9d013e32e407e8cd51b3254d42338da709de570c054c0851a35027ebb68da1017a33740b1887b0fc621f4444803b0152366404f8101192a022caa940a98c1a182c05440bd8076221c051887d100202be00594ab19f902a627b84668147002c67e8049012a060c0c5818d1a3632e46c88a791ac203d40378235045235ec1af8d4880cb183c304806501ea03bc6b08c952b1626c413681f11a65027e4438885001633f402480950c16126c66a822500de03e46b08d710486) (ReplayFast.packedGroup 6 0x6201dc2f32e1d00d656a803d162d00b6889802e80430084a77802d006a1074017402d862a53bc3c492430e6e3534958890d1a2a619c8e28203005a20840174035804253bc01a841b005d00d6a7791fd006a012c01083f9248602dc95181c515762b14baa8ac0805f0c24018800080431e1434991fd29de490c01095e7005e00d65698ab315a2295c0768ad6805f00bc5a287850d2e16dc01a85e5007900d63c483e729de2afc58c8aab14c60a9c2f28ae0805f011492194ef00421e1434c86930f120f9c8fe80b7059a00bc12b8e0b254619d42a08eed1fd6406419d91731a760b9a018c453035606cc021402f943a322c16940218e6e4ac40108d5a80571e3c0f7402182c626ca00ac19f2429003e0c18084801b08bc006400b8b5e16c40394009af0a2c72003c2450ec20d1c869400586c626ca001c015001e000c7e58007000a17e47e84005800e000c0058fbb23ee000c7e580051df215b4ae28f1f00123af400280211df1002e003800300123af40028ef9001647dcae28f1f0043060c3f0400b8a42000c7e580051df2002475e810b028e1594a638fb7024a1fec44191f701fe1264ab880470a9d001e00380051df2002409b8ebc800f000c7e580051df2002475e810b028e01242b28bad0ada3eec09287fb000e054ca62804d1f89001e0028ef900123af408594c900063f2c0028ef90ada3eec5d681813042060c0c685211e3e3ecc00392268007002475e80051df2000c0058fd100423f140028ef9031e17ec520400b805e00ac0108fc5000a3be40048ebd0216051c01b800b030260840c695b7244e3ecc0008521024a3eec3fd899d045208d47a8835f1f3500be0028ef9001200bc75e402b805600847e280051df2002475e810b028e03dc01a9821006100d60028ef900123af407b82af0216051c024812500621fec3fb818d109a205c7d981d505a20b6c0008f5104525e6c2a282fe8063049485f9858805f3b5478f402b80123af40028ef9293e00a60e280448043008478f8fcf001201142fa8fd1000a3be40c180b7002a00a47cd8b9b1f6606c473d81971d7900a67e784a50042002402285f51fa2005478f80051df2060c75e810b028e05940838ecf00021d8c7e98029020603fc7138c1b1cf638cc0928ea50fea0bbc8cd8b50805308dc0028ef9030602dc0048ebd0216051c01b8049192601cc7a88245040e3cfc7d981d9036239ec0499503056e1fb4229952b0f8e07d47dd843b14e1008601095c5001f0014c10800b80123af4002949f1df1001e59982db000e0002004c0210062003c01580091f6e15648fb85e1148100260158fc5001e00c401080090016001477c8149009200a47e581630af216a47e78fbb0c02131421e80348057003c2b280210012002c0028ef902920124081802f1f6e00ec014802b1f96058c2bc85a900e63eec11289c30f9213044008b3f0ea100be0078031001600842ac849f1f963f3c2f585ff148100ae24684831f9615e47dd400f801600840078fcb0ab23edc7e7802b0c023f14081802f091e120c7e989c51f7500be0078fcb02c6002c7e7802b0c023f1408184a500e608942ac8fb70076008400480051df2052402487d700de1fb4443802f098255d42248fbb08765492017c00f1f963f3c01586011f8a129401080090016001477c9539167e513473d82731e3d00ae018802a801f00c40108009001616540148fb71f9e08542ff800f148200bc2f78491093e3f12018c00b0042001477c818330421b6478f402f800a3be452087a90bde15b492c8fba801f00a47db800b0062003c0178fd2801f08dc119822d1ed23cfc7a88293001d00be0148fb700623f3c2ff800b000a128c67a9821005500a62ca80210012002c0028ef90292111c24680291ed2040401780551f36058402d824b052a3eec8fb856d087a62e4a158f1f09824cfa02dcfd3046608b479f82d71ea1002607b80e91f8a39ec28b800880ab002c0808239046208ac7e98f3f1ea20a4c0ef82cf113e42b2014c0f5005e08d40148f9a805f002c0108079000a3be40a48049298a206c01d80b5039a3eec0c08b5f304100a611782291e7e3d441a580292455002e7e7802f1f9e008400281630ab23edc02286011f8a129400582133041002e7e786011f8a389c26680051df2002c78f8111011a4cc4511400b894a03bc0028ef90292571473d95790fc6465443d88172aea072c7dd8ea70af2577439982ad26b22fac1ac800a809b05147db40358916112474f882b044a205c452807303a6152408082f9000100be7e585ff0089001600280219fa23f3c2fa8044802b03bc0448e26801303d407780e91ed2389c73d9539291a135c26f82c8800f08a47a84005800a2804a888f1f000e06b405b818700c9001ea888f1f006a39ec0c28093000e3eec0438ebd006e053c086801506c23ecc53a8f69020e3f1424295050fda1fe4093832713b60d947e980091ea100560038fbb2a223c7c73d818502be01847d981af016d001ea888f1f1cf6061475d82b51f3600847b4873702be00141568fc50c023f3a002c2b5009a3eec00380351f3605540178fcb002a015429081ad298e2fcc99796171f6e3f14713806700b6001202ac04d1f7600bc7e580151f36055400380351cce39ec033815b2c2e3554a7581811f663c7c0e68993111a206415782bd10ba)))) (q (q (ReplayFast.packedGroup 6 0x602a042c5cb0b325f8a041c24916b901fe12192fa80df2c140318aba80cf0fcc001404787e2011a011c0230b71014e3729428807f014c19b81b5007e057c9238694807f014c19b81b5196a097c70d95ef007e1ef405b81eb00ce0efc31098530a7606ec3d3405380a657bc65a87bd17560112029c03f00a601bc3b695ef196a1ef2037d3fb054600fca8d877680a700fcaf78cb527f60a8c12384a70cf21ccc3de87692a36181a01fd5ef04be014c01f806f05521aa415181e9196a4fec3dc80010f72000c2188235064e0e9c13680f500fe0c04424880f07c501fe0aa832704be1c441e183f90e4601fc87a8c3713ba278461587190e865f9c2ce8c1880ff2aec49591b9064e2f044eb8c3513aa3284331961480df01fc01f95ef196a4fec70587b90cea3ebc5148c26807f0a8c9fd90c1189600fc0378247269645bc276856080df57bc65a87b90002000c029807f27f60e9c041806f08623eb45c1874105c206f2041c26d27f601fc0298cb52bde1ee415190c1185a00fc3a08c27010d00feaf7825f196a1ee402987110792386ca0f909f010601ec2ab8bab007d014e03f82a327f6021436d90c118d2014a042c07f2bde32d462593fb054609b494190c12e2e19d474187b9010e19bc0428089184d021e00080031f5e38dc764806f010e03c40a893490fd102261ee8040810f000c1968ec880ff097c9fd82a32a360f0c625807f06c6097ca8d83c306be5c5a03fd3fb04be57bc151951b07860f241b08cb506c63b6c625913717061ee405b81eb041a489c13a807f28fa149c16691f8810b0b8c5f1406f800210c47d74067a4e209a41f789d31a7101063db80028067481422b86c1227213ac253938a803b44540174017816e0074022400b801602dc0228017003b071452a400b802e298c00b97c314d253b452c84b32b0a296c87e892b11aa237c43c817914a644fc0d3817302ee2cf4022806b14be059c2e386ab00c25fc4bc4821714ca298432982ed0e66181c188826708a64e9461e81f528620b7c92c84e30015005e037806b10f2059c89f85c70966011400b86b100664fdc00e80030f6e019c0208b09154e094c15580798a4a012a033cb8701e601943118753042901063bb86b10622010458f8ab10e3a12d2020c3110082094c09f83b3016e21b4ac2892f2f8e01d2020c6d10d622abc18a808723b61c74025872b0e5a2474595883f155201d446a817c803b01bc9fb913f0b8e01e400e8b731cb20104292806680f34fdc0358ccd003b2e1c0798777003901ae23886c10f5d019e55683d9163501063928bc32e6d00769fb806f0f6e000c020913f0b8e2e1c079801d00ce2c7c1ef8ac480cf1b6c39187b70006007c8a4892b1576007c3688c5d15810106037913f0b8e012c4cb8e5907c21b445c380f316360074b9b8b0918ba24aa019c01700de019c035984b00de019c1e6804510f244fc2e383f50f6e4f041668e0b006619d4776818103463c64813949f0c0217fc76490191a3a408a019c07500662c7c5858b1d23b648d450d40338d621b44020803280cf2e1c079806723fa181c39b87be80cf2e1c079801d079a011489f806716162c7c8ed891d123623544628079163a286cb368af50bba2b9a03ccb8701e61dda033cb8701e6007489f85c7003e01943918abb003e1b441e6808715850106368837b06da5f1c49488c5010e286c58d403396123ff4583401d80325eaa00bc06f227e2c6400e94ed20c602dc577872d00660f340208aab002e019c582801924ad019e58c85c7010a1b7c36b84530a5a2c3200bd4ed016e418c25986c524fa20dc00b8abf0662114a020cb1910f2059c89f85c724c900ce03793f700661ef40014033962e0f7c55f401d80de2c6489f85c709660ccc57080332b0a02dc00e8b170d76010455580f30c462c547fe83e100cd007605b8b1910f2059c9fb83cd00f22aac00e90552ff501e68fe80f30c461efa019cae100de2c6443c8167227e17c45778b3d02f205dc0b981a3155601e42ad821508a20f3401983b108a6157ca89893e810b2c640438b1680f321e4037913f0be205e45558aef15c22c640b385c700f2012c0428479162d021e35b8b68810b47f418a87bf00fb1d4c303407984a61cb44b8896f10f2059c89f85c7064e60b41ea81590626507c1ff83b3278621ac4348b05237220f442a86b703da412c95f8851066a47a4142848f04720544911406f84ae01bc039972b24ae012c89f85e310f22c140f680790abe212c78382e9165e4944ad8958b30c6082458685ad16de516c72c83f51e7901e6039972b24ae2c14025887902ce048442885ad155501ceb959257008a44fc2f188790036157c2ad923d213e496492890cd185e3bb47a4406f84ae012c022972b227e178c43c816709664f4c10287310c0e019437c8e5900de006c2af909f185e283a037cb05162e2aac35b82530555019e166804a80b7026c1f6405580c643ac903404b808653b471a40438086015454c804b15362a1c54a801f0136294202aca95007a2a24545804b1536011402a805b1522301c5498061152e1ccc032cb8701e6181a030c63d21f259b202dc879243e507c9e14055809601363ba87bd07e202cc001404b952a38d4a1b803d2f862a22023c50d0005010e544803d1529006625983050b62487a00bc4af240a416c14580170dca) (q (ReplayFast.packedGroup 6 0x8cbe18b452efe02243da886f000a01f4690801b15c2012c2e483150ef201d203ec027162901ee39986e72d4e030c783406d80da0044011806f80722afa036c06d29de002a036c01100d30074543405f8ba207f202ec0b70802114a015c40d1589008e8ff90610bca418c02e805f016e2a1c2e3802302ce01b4a778075158a2a7452a802b0e5a1e5c129892720a64bb41da83cd062201a45bc40218f7e0084025406980d20082036c0211a820f9c18b806980fa085202fd4ed00210176a7680110039016e938852b2ca1015e39b82cd11fe24b2029c01d07ce2a1a028c6c707d60fa4025806f154e249c1ff905329e60eb4229824f0e1e1e3c052809b159900b60688776803b006c560801d157e0c9c016803927ee002cbd7805a805b1cdc03894ed008a2afc00e8ac520c62adcbe3892720a60c9c1a98a9d0056015a00ec01d00360c9c56087b51939007600d8ac10e621ed449d801c8037014c03d806d0036274454e401b80a601ec4e8802d071201b403d832700a61c6c3a280451556014403a801b207e166448788d501162a8401e86d30a7a172450f9241153e5c2c5538aa90d8a294c371913505420174a3a947d29a21554034814b09ca0c3416a8629088501767d18fab00be1e94601405180da0c9c0298aab00f60144a1b8aa080a35b1422985ed0e8a13bc028402d80da01ec029802d008a2aac2f380b0805b4b34016405180ba0142036c045010201fc1d38075157e16643948313074e0c9c38d808b156a00e450f806d1576005448488530671022e03d943700a50206029807b00fe17b455f805d286e00e202ec73b27ee3484b4a858f0abe01742ad407f80f6014c03f903f1212414ca79971108a501fe1d3805300e601d203dc05318260c9c3a28c8c80e7178409e40538e8a024405b81c50e8a4a8c029832723fe01cc01c406da7e61d249ea8aba80bf0414036959b1bde43ba029c05300be019e0e28ac480bf2d5c029c011016e174c1938053153a00ac18992d1124e414c02bc023002a5e62029c71b00a60e2418e83550c0e2adc3a08abd034a196c55f4053816e174c392871b00ae1e4c49488c50e9a1664008805280af1b44c29405386aa2ada028c027007a191c55940498da2279c3794037807a00da01cc03d156500de56b8ab3003e295a013c03d15a500561e691351cb1004601480b6801f302c033400d8d5a0aaa003c617167d001600680051fbe10b421790171f4a158c7c24005801a00147608007001e012c78783611b660a44684807f07da3c947458411030a02da003c00d000a3b047c28551183a276c1af9017202a3d4c11b8006801f04c47608093002a02dca558e2f0822200c07783ed232a09b4a5280ad1e4a022c047400d800a3b04193800d1f4a30742168fdf06ae3c3c04992ea801b0c9c0028ec1006e0d1c7a0800d1f0a003c7ef86fb056a3c3a007c36100ae042c787400d868e3d041cc839b1d8200dc193814f085e08bc7ef901706c20d7c7878f53021600340039014801b12a498d87fd024d001600880051f4a405c2168fdf183a10cc486800f0ea61d041b9834d1ea63d0400681e1202900160028fc10692012a002c163085200147ef4011864e0044a0f82b500921a8c0db4011864e10cc60e800fa83e3c940b18c69025e3c3c2ac8027201e003c05d88031c5e16d48ca8a22801b00e42168fdf070a3074219822b02aa014c0068a790ab2004471782fd00a2403a029cfa502aa3c940298391072610b421987471fbe402402f8f0f16a604446388809106620a4319405f86ea2432029c1d910b2216c43188010fb6208c45e800f0422534c3198f0f0c6a18dc32c861b1ff23fb486c85650b02168c8044051b0fa26847f64049816e2d6c1b08b52806f03bc0288550800f194c0a78037000e402424a8048800f194c0a78037000e0126c3e87f72b5e012440f8f0e800f001c7a08653029e014c19380490d463c3c1e3949e80a70764094933d0fea196499d404986ca3d4c80a820b029e014c02484950912123c8048ff91fda160402f405386ba259a028c2fd30ca38ba024c15d06ca3d4c1d2915d06c209147c285511fbe2f3c7a04015a93e06040c586731d15004600a80510022402424684871fda3fe44128606802b056c0b19009091a121c7f68ff9002a1c442c7925900a6436200ac1632012121c7fc848d1fda10fc24080152a3e181a00ac1632012121c7fc8495202a0204240867d0c86181a008c051090215644868fed091e120c80a8ff90c4215fc321847d2b8258bc6a5400d801a09b40dc400d8372544c7d297b31f0a08d460e8155001a0044787888114de067c0c08fdf1d160ae40b8400d853a3d04a8997b31f0a307403d832707ca33bc0c080491e1e29bc00a8fdf001a3a2a024d5131f4a0554bd98f85053a01ec1f28cef03023d0401c8551009221bc2ac890d2c1e3fb404e95db1ff2120c0f3401180220c9c03dd09f00f60272008c29d1e82544c7d297b3183a154408a8149012a00440ec8fdf1ea6012c1a183730c0d0256bd98f8511f600444118fdf102e46bc474409381262d4a02bc24902ca0d7c1b18f5300ae40544b489da80af07641138f0f029200e402b94e11ff2126c6cb8e8b031604cc4048807106620a48a982110cb2534a049cf0f078e062c047ca791d1502360528ae081131b2c02240878b96) (ReplayFast.packedGroup 6 0x6c9398abb008a00a44728abe805307fc00a807700261c0438b829915820f34957401b802a003c229801300ee0064562872d18be249c8298919009624a44628a7d0aca01142e08ab310f241740b38abb10ce2f141e68311042a1ddc705859515822af432b893c801f005400c8ac500ee011401b8abf0036003cbe386ed097218b46fa892715662aec3e5881c8037005455f8019158a01dc0098ab5007243f449387cb2b12012c00590fd1256237c9fc8abd19ce5fc400d4019802a2afc00a8019005a1cc4b358029007100b60328019803202dc00a80770026114c4d4809a80531c54005401bacc62aea00cd43700de005600c808f04ae011400c8089002a003c00d807d00a6017c031892b12522354462802900ea286c02892990ca64f9482e80688053006404482cd0029006600c80370036022ca1b97c30069006e022802900261ab400d802d08a60fec17986d50432071442188f5016e0b0c10b943712aa02fa016c02d00371ab4018801307a60134021845304b600ec01e83ff1466015403185c1124e2b4c3e591db159a1b0c26a92990e1e2b3c32982bf003500f60268ad7007a12e45aa8b0b012a0daa01dc0130086114c02682cd0075010e35683d3126225fc4c180be807700c4389804d002601d4043852501265dc411f40298052071405b80130eee0c54025804d1a525f0c229854b134d00a658a804300260f4c020804f059a01d401480b701260ffc51985cb0075010e12b808e80630164022804300fe004c1e9802d08a600c4184966680b300dc0074043801e00dc007807f00261e7c3d2841d07a6114c01883091ece010c038832a808721b449085f50a3a4bcc531402dae22004200cc0130a4a011a009c04500262ac400c943701a9006606a801315622aac02c97c3153d004e5558019155a004c01e809d153d006600c8a9f0122002a00cc07b010a15042e0845e8027004c55386d100f61ab400c8a9f005a01d42d5873500860a3c329871f012d00b603d85c111ca1c7c03c401380f61c740168aa919f21b943998075002623942e08a9e805b01ec356878f012a195454f800b10f244fc63686c90e26171cb2c898f115614ccb1b802c813b2a8403d878f001601ac0488aa7155a2aac6038aa90e66181c18a804c81231c9404f8aab124e1f2c03d8717304e0f34048809d062a012a04fcaab0b4e5cda04ec07b01221ab4025905d17822a9a04dc2570095025e32f920881230c9c0484085807a021467c839e810b01142e0808480931ab43b787270cb61b3c38d9435306a028433f8049138e070449482290bfa03e41c683290ace3312047c04b0102013c048800280cb0204889403b80ca2c646098aab00be00ec20d8453157e283459e854a8077019458c8c1300be2aac01d804b059a0e7c3968797124e1f2c04785e50666011458c872d00be2afc1e9877d23b61704582806b15a1023e18a8fe90eee0202032cc130bce107ca1b88eb165a583c570807508fe2c3201dc687124e0f5c98a917920a1008656082f308a500160108005000500260298ac507ba012c1e683150106023c1ef8a6919c6097c85c8009081e114a004cb1900122c2c0448b1d158a0abc01d95d121ba0c3422395e1020a1ecc2728ad6802721e463680650c0e002c0d0958f04c2004a04ac6551a2643ec40e40438ed6010c3b2409380a6037458e403380660112048c09100f60f7454e40438736010a002c00504d501060028040808f00140234035800a00d2048c0050a19023e0028c6a811b0014608408b800a4772044c0050f75020600287c080ff00141f9407d800a2c6a03dc005155d01de0028ac280e70014588406d800a2b92034c00515a9017e0028b1680a7001458f4051800a2c22027c00507e1010e3b0855f0eaa029a01bc0050f7900ce0c0805e80470d84b0b92b6804300141fb401d8a5216040f5401b958e00f4570400f800a003a00ac00500960fc4001850d1b162a72002c01b002a011400282e500420114002801b0f1e01b4011973d0bc215347788081007a018c2e78927202e414c3df862300ee2a7c1ff801d00860f3cb9d9228803b178431183190475006e00a806d00e62bba00ac005002a0074019801b157e298c55582a700162b4200dc015003653bc54a401b800a007400a8abf00662aac36e801b0e5a0b64423403386a6006a00ec02315c20056011801500662a84019801d000a008cbd7801f14b100ce01b806d170e011429e801d006e4fdc2598015000a172c396914912562354011803300160144355804f2d92070c554401d803600dc9fb84b3002a001402285cb0e5a452449588d50aca008c00e805300962fa4a778b6d0d62085cbc482f10ca6114c019807b172900de00a80050f1e01b4011803d006e592c54f4015802a008603f8068802b008c01e80050f1e01f401b8045011214f41ff83a70b961cb48a4892720a624ac46a88650da2006ca7780430042005418983ad02ce579434785bd042e5e246de85070d3a194c1ad8ace811301f4040c0050f1e008c0468ac680ff149400d407d803621e40b3852500430014368872d0046010c4238068803700143c7802300fe008400d807c80ff00143c7984a800b0114002807f15ae002c04d8b1880ff0014011803d163100160368023000a01bebe1806e800b0014036802318fd001603689d10bce))) (q (ReplayFast.packedGroup 5 0x1b44356802f000a005cb0c801f079a33cc7fe805700160232003c009000e418c022800300722ad40358abb023a018456040098006001c56292012e5600e2003c3550029000e0408525009e0032000c03b0b5a0004009840f164a0fe4c0c80b70006012c22980450066001c00d87071ace1bbc495884510ca002406380430a7a1a3c342850b058a22ac22d820b0ca659d2004c0e300d9001e0258453006a009cb738038800300042d6800701120b4c022400784be00ec00385ad0112004c20783f9303202dc00185c70096114c02281f70036359c00489290d86231428f8d2b1cce006403b8ac112962af40248a3280372c7456296e700a500266b38929118a002400cc0d9207e01f2004c0771582048c55d40018b5a0224009840f07f214cc25c803b20c2145422990ed009a00041798021158a4f3c55d40078bba417c2d680893032004c05b800304be00640f5804518d20024003801d1755002600985ad0112606405b801903d60d841dc8041000600fc00480310096011419685d31d8d00661dc86730059004e12f9057079a0c741e585ad3032000c009801908a6079416e802280330abc00c92372b6e00eca3e808113e22b1403b8a331581004e2d680030096097c82b83cd303202dc009801b0b8e008c2298a27257a249c3e5803b1d72022a011c04b0cca00ec0118b1d158a014c589985d0e360e2475c8727262d008e011807700fa01cc38d83890049008e36886ad0051006e4cc80b680330abc02e802a802716b404440038006016c044400387ca0c5c001801301062e0c96a801b0089004e001825f07ca42e401f8b8321b60b34a5480b7004607aa001c3e5007616b412f90b907f20c5c6718b39170607ec0018673292e004c010800080070f945c18b39016e00ec2d6825f21720fe418b8ce32ca2000c000802100260264166802302f6047c3a086750079004e00082a90d52114c1798ac513162aea001cb830b8e00ec00185ad05da114c00c80090daa1e6449588d50dea382c7764007af2e001a006c03b002a01dc00a804b001a02dc009804511762b140258013001a02dc4d484532e4a003a006c0150026003c0258077006e5b1422982552fda00ec0b3800c806f004c01b8046809f0d4c040404daba20c249b48759271d010e29e85d10a1100f61708e968077614c6098015157d00c67d680fb032629e473b402d94f200fa014c71f1ffa50343958665161d006e50e82bb05a5003e007807480331ab43558050801f006400a801300ee2b140078453003637c452a401b80320054562801b0b96011200dc00f08a6004c00a807700322b143968c5f124e414c48c804b0f96) (q (ReplayFast.packedGroup 2 0x2dc003800f0006173400280092f8a249c3e58011000226ac939804b1576338c207802e800301140088007001e1704559800b06a60002004c045016e001c00785ad00cd001602280b7000e003c2d68067008a02dc2e68007001e5f1449387cb000a49c40258eb9079a57fa002c045016e17340018007001e) (ReplayFast.packedGroup 1 0x1d8007001e000420880050002001c0078003001210540174009800e003c002825f219e0006000808a800b001c18e800e8003001c022837b008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38370 : (runProg 6 (evenMask 217) (s38370,get4 s38370 0) p38370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h64 h78 h91 h96 h106 h109 h110 h112 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s38370 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,(R (R Z7829 u64 64) u110 110),(R u1 Z4 1)⟩,⟨Z911,(R Z4607 u120 120),Z911,Z911⟩,⟨Z1561,(R (R Z5568 u112 112) u120 120),Z1561,Z1561⟩,⟨(R u16 Z2469 16),(R Z6710 u64 64),(R u16 Z2469 16),(R u16 Z2469 16)⟩⟩,⟨⟨(R u68 Z171 68),Z3635,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1098,(R (R Z4782 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1818,Z5867,Z1818,Z1818⟩,⟨(R u53 Z2721 53),(R Z7008 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3837,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1208,(R (R (R Z4888 u14 14) u78 78) u112 112),Z1208,Z1208⟩,⟨Z1992,Z6198,Z1992,Z1992⟩,⟨(R u57 Z2918 57),Z7266,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z705,(R (R Z4046 u14 14) u78 78),Z705,Z705⟩,⟨(R u91 Z1392 91),Z5186,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2224,Z6502,Z2224,Z2224⟩,⟨Z3183,Z7673,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3488,(R Z7847 u64 64),(R u65 Z25 65)⟩,⟨(R u91 Z961 91),(R Z4680 u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1599,(R (R Z5636 u96 96) u112 112),Z1599,Z1599⟩,⟨Z2584,(R Z6838 u64 64),Z2584,Z2584⟩⟩,⟨⟨(R u65 Z213 65),Z3686,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1122,(R (R Z4815 u14 14) u78 78),Z1122,Z1122⟩,⟨(R u68 Z1859 68),Z6010,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),Z7084,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z440,Z3879,Z440,Z440⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4910,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2021,Z6270,Z2021,Z2021⟩,⟨(R u57 Z2955 57),Z7364,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z743,Z4120,Z743,Z743⟩,⟨Z1435,Z5259,Z1435,Z1435⟩,⟨(R Z2264 u42 42),Z6549,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3245,(R Z7704 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3536,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z4744 u14 14) u78 78) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1692 65),Z5662,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,Z6905,Z2646,Z2646⟩⟩,⟨⟨(R Z279 u78 78),Z3745,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1153,(R (R (R Z4835 u14 14) u78 78) u96 96),Z1153,Z1153⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨(R u117 Z2785 117),Z7160,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z3984 u14 14) u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1319,Z4991,Z1319,Z1319⟩,⟨Z2044,Z6394,Z2044,Z2044⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7554,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z765 16),Z4296,(R u16 Z765 16),(R u16 Z765 16)⟩,⟨Z1487,(R Z5343 u96 96),Z1487,Z1487⟩,⟨Z2362,Z6602,Z2362,Z2362⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7756,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3586,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u117 Z1059 117),(R (R Z4763 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1777,(R Z5813 u120 120),Z1777,Z1777⟩,⟨Z2677,Z6953,Z2677,Z2677⟩⟩,⟨⟨Z332,Z3794,Z332,Z332⟩,⟨Z1176,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1176,Z1176⟩,⟨Z1969,Z6134,Z1969,Z1969⟩,⟨(R u53 Z2822 53),Z7224,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4021 u14 14) u78 78) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1373 91),(R Z5053 u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z6453,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,⟨Z3097,(R Z7642 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z843 65),(R Z4467 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1518,Z5407,Z1518,Z1518⟩,⟨(R u109 Z2440 109),(R Z6658 u110 110),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3373,(R Z7786 u64 64),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3428,Z7834,(R u1 Z11 1)⟩,⟨Z916,(R Z4652 u112 112),Z916,Z916⟩,⟨Z1568,(R (R Z5591 u96 96) u112 112),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6753,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z175,Z3642,Z175,Z175⟩,⟨Z1103,(R (R Z4787 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u4 Z1828 4),Z5962,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),(R Z7023 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z387,Z3859,Z387,Z387⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z4892 u14 14) u78 78),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2001,Z6214,Z2001,Z2001⟩,⟨(R u57 Z2927 57),Z7275,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u16 Z709 16),(R Z4069 u96 96),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1407,Z5199,Z1407,Z1407⟩,⟨Z2235,(R Z6518 u110 110),Z2235,Z2235⟩,⟨(R (R (R Z3207 u110 110) u122 122) u125 125),(R Z7678 u110 110),(R (R (R Z3207 u110 110) u122 122) u125 125),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,(R Z7852 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R Z4716 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u16 Z1609 16),(R Z5640 u96 96),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2602,Z6853,Z2602,Z2602⟩⟩,⟨⟨Z225,Z3692,Z225,Z225⟩,⟨Z1126,(R (R Z4821 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u68 Z1864 68),(R Z6026 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,Z7093,Z2753,Z2753⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3883,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1289,(R Z4924 u96 96),Z1289,Z1289⟩,⟨Z2025,Z6286,Z2025,Z2025⟩,⟨(R u57 Z3002 57),(R Z7396 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z747,Z4167,Z747,Z747⟩,⟨Z1450,(R Z5293 u112 112),Z1450,Z1450⟩,⟨(R u106 Z2270 106),Z6561,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3257,(R Z7722 u64 64),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3546,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4748 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1734 u42 42),(R Z5692 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2660,Z6911,Z2660,Z2660⟩⟩,⟨⟨Z302,Z3759,Z302,Z302⟩,⟨Z1158,(R (R Z4840 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1939,(R Z6086 u110 110),Z1939,Z1939⟩,⟨(R u117 Z2789 117),(R Z7172 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z3996 u14 14) u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1326,Z5006,Z1326,Z1326⟩,⟨Z2056,Z6409,Z2056,Z2056⟩,⟨(R Z3073 u64 64),Z7576,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4424 u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1498 u125 125),(R Z5356 u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2406,Z6622,Z2406,Z2406⟩,⟨Z3323,Z7760,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3593,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),(R (R Z4767 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1789,(R (R Z5843 u112 112) u120 120),Z1789,Z1789⟩,⟨Z2692,Z6973,Z2692,Z2692⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3800,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1180,(R (R (R Z4869 u14 14) u78 78) u112 112),Z1180,Z1180⟩,⟨(R Z1974 u110 110),Z6150,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2846 117),(R Z7237 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4028 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1377 91),Z5070,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2194,Z6466,Z2194,Z2194⟩,⟨(R Z3101 u122 122),(R Z7651 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z864,Z4518,Z864,Z864⟩,⟨Z1535,(R Z5510 u96 96),Z1535,Z1535⟩,⟨Z2444,(R Z6669 u64 64),Z2444,Z2444⟩,⟨Z3382,(R Z7795 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R Z7838 u110 110),(R u1 Z15 1)⟩,⟨(R Z941 u27 27),(R (R Z4659 u112 112) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u91 Z1591 91),(R Z5595 u96 96),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6805 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z182 1),Z3651,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1113,(R (R Z4793 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u4 Z1836 4),Z5982,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2736 53),(R Z7031 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3866,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R (R Z4896 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2008,(R Z6230 u64 64),Z2008,Z2008⟩,⟨(R u121 Z2938 121),(R Z7282 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 Z713 16),Z4080,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R Z1415 u27 27),Z5234,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R Z2239 u105 105),Z6533,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3230,(R (R Z7684 u64 64) u110 110),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3503,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R (R Z4733 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1617,(R Z5646 u96 96),Z1617,Z1617⟩,⟨(R Z2610 u122 122),(R Z6873 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z251,Z3721,Z251,Z251⟩,⟨Z1130,(R (R Z4825 u14 14) u78 78),Z1130,Z1130⟩,⟨(R u117 Z1903 117),Z6046,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2757 53),Z7122,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z493,(R Z3959 u120 120),Z493,Z493⟩,⟨Z1305,Z4938,Z1305,Z1305⟩,⟨Z2029,Z6358,Z2029,Z2029⟩,⟨(R u121 Z3026 121),Z7506,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z751,Z4192,Z751,Z751⟩,⟨Z1471,(R Z5299 u120 120),Z1471,Z1471⟩,⟨(R u106 Z2284 106),(R Z6567 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3261 u125 125),Z7735,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3563,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4752 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z1743 106),Z5699,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2665,Z6920,Z2665,Z2665⟩⟩,⟨⟨Z317,Z3775,Z317,Z317⟩,⟨Z1163,(R (R (R Z4845 u14 14) u78 78) u120 120),Z1163,Z1163⟩,⟨Z1947,Z6102,Z1947,Z1947⟩,⟨(R u53 Z2808 53),Z7181,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4003 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1337 u122 122),Z5026,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2079 u120 120),Z6422,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3078 u64 64),(R Z7596 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u16 (R Z782 u14 14) 16),(R (R Z4455 u96 96) u120 120),(R u16 (R Z782 u14 14) 16),(R u16 (R Z782 u14 14) 16)⟩,⟨Z1502,(R Z5397 u112 112),Z1502,Z1502⟩,⟨Z2410,(R Z6638 u110 110),Z2410,Z2410⟩,⟨Z3341,(R Z7767 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3613,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1082,(R (R Z4772 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1803,Z5854,Z1803,Z1803⟩,⟨Z2706,(R Z6981 u64 64),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z346 4),Z3823,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1186,(R (R Z4873 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1979,(R Z6166 u64 64),Z1979,Z1979⟩,⟨Z2878,Z7246,Z2878,Z2878⟩⟩,⟨⟨Z637,(R (R (R Z4035 u14 14) u78 78) u120 120),Z637,Z637⟩,⟨(R u91 Z1384 91),(R (R Z5120 u96 96) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2207,Z6482,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7657,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z887,Z4536,Z887,Z887⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5520 u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2452 u112 112),Z6678,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3388,(R (R Z7814 u64 64) u110 110),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3471,(R Z7842 u64 64),(R u65 Z20 65)⟩,⟨Z950,(R Z4672 u112 112),Z950,Z950⟩,⟨Z1595,(R Z5624 u96 96),Z1595,Z1595⟩,⟨Z2560,(R Z6828 u64 64),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z206 65),Z3680,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1117,(R (R Z4797 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u68 Z1851 68),Z5994,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),Z7039,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3875,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2013,Z6250,Z2013,Z2013⟩,⟨(R u57 Z2948 57),(R Z7292 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z718,(R Z4108 u120 120),Z718,Z718⟩,⟨(R u91 Z1422 91),(R Z5246 u96 96),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2248,Z6541,Z2248,Z2248⟩,⟨(R Z3235 u64 64),Z7695,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3528,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R (R (R Z4738 u14 14) u78 78) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1628 u64 64),(R Z5652 u96 96),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2634,Z6890,Z2634,Z2634⟩⟩,⟨⟨Z270,Z3729,Z270,Z270⟩,⟨Z1137,(R (R (R (R Z4831 u14 14) u78 78) u96 96) u112 112),Z1137,Z1137⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6061,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2761 53),(R Z7133 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z3980 u14 14) u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1313,Z4967,Z1313,Z1313⟩,⟨Z2035,Z6374,Z2035,Z2035⟩,⟨(R u121 Z3036 121),Z7520,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z755 u80 80),(R Z4239 u120 120),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1476,(R Z5309 u120 120),Z1476,Z1476⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z6582,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7748,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3581,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1043 53),(R (R Z4757 u14 14) u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1761,Z5746,Z1761,Z1761⟩,⟨Z2669,Z6929,Z2669,Z2669⟩⟩,⟨⟨Z327,Z3784,Z327,Z327⟩,⟨Z1169,(R (R Z4850 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1957,Z6122,Z1957,Z1957⟩,⟨(R u53 Z2818 53),Z7204,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4008 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1368 91),Z5042,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2177 106),Z6438,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3087,Z7633,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z814 1),(R Z4460 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1509,(R Z5402 u112 112),Z1509,Z1509⟩,⟨Z2420,Z6653,Z2420,Z2420⟩,⟨Z3355,Z7779,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3619,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1090,(R (R Z4778 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1814,Z5860,Z1814,Z1814⟩,⟨(R Z2715 u120 120),Z6995,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z353 4),Z3829,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1200,(R (R (R Z4884 u14 14) u78 78) u112 112),Z1200,Z1200⟩,⟨Z1985,Z6186,Z1985,Z1985⟩,⟨(R Z2884 u64 64),(R Z7256 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4040 u14 14) u78 78),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u91 Z1388 91),(R (R Z5174 u112 112) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2220,(R Z6491 u64 64),Z2220,Z2220⟩,⟨(R Z3179 u64 64),(R Z7663 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z897,Z4552,Z897,Z897⟩,⟨Z1553,(R Z5535 u112 112),Z1553,Z1553⟩,⟨(R u16 Z2461 16),(R Z6694 u110 110),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3415,Z7820,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,(R Z7831 u64 64),(R u1 Z5 1)⟩,⟨Z913,Z4618,Z913,Z913⟩,⟨Z1562,(R Z5570 u112 112),Z1562,Z1562⟩,⟨(R u16 Z2472 16),Z6725,(R u16 Z2472 16),(R u16 Z2472 16)⟩⟩,⟨⟨(R u68 Z172 68),Z3637,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1100,(R (R Z4783 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u4 Z1822 4),(R Z5869 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2722 53),Z7010,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3839,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1209,(R (R Z4889 u14 14) u78 78),Z1209,Z1209⟩,⟨Z1995,Z6202,Z1995,Z1995⟩,⟨(R u57 Z2920 57),Z7269,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u16 Z706 16),(R (R Z4047 u14 14) u78 78),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u91 Z1393 91),(R Z5189 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2225,Z6506,Z2225,Z2225⟩,⟨Z3199,(R Z7674 u110 110),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3489,(R Z7848 u64 64),(R u65 Z26 65)⟩,⟨Z966,(R Z4695 u120 120),Z966,Z966⟩,⟨(R Z1603 u96 96),(R (R Z5637 u96 96) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2585,Z6842,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z214 65),Z3689,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1123,(R (R Z4817 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u68 Z1860 68),(R Z6014 u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),Z7085,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3880,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1279 121),Z4912,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2022,Z6274,Z2022,Z2022⟩,⟨Z2999,Z7383,Z2999,Z2999⟩⟩,⟨⟨Z744,Z4124,Z744,Z744⟩,⟨Z1436,(R Z5261 u112 112),Z1436,Z1436⟩,⟨(R Z2266 u42 42),Z6550,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3246,Z7718,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3538,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4745 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u65 Z1698 65),(R Z5687 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,Z6906,Z2647,Z2647⟩⟩,⟨⟨(R Z280 u78 78),Z3749,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1154,(R (R (R Z4836 u14 14) u78 78) u96 96),Z1154,Z1154⟩,⟨Z1928,Z6077,Z1928,Z1928⟩,⟨(R u117 Z2786 117),Z7161,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z3986 u14 14) u78 78),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1320,(R Z4995 u112 112),Z1320,Z1320⟩,⟨Z2046,(R Z6398 u64 64),Z2046,Z2046⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7555,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z766 16),(R Z4372 u96 96),(R u16 Z766 16),(R u16 Z766 16)⟩,⟨(R Z1495 u125 125),(R (R Z5345 u96 96) u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2372 u14 14) u45 45),Z6606,(R (R Z2372 u14 14) u45 45),(R (R Z2372 u14 14) u45 45)⟩,⟨Z3317,Z7757,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3587,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1782,(R Z5838 u112 112),Z1782,Z1782⟩,⟨Z2678,Z6957,Z2678,Z2678⟩⟩,⟨⟨Z333,Z3795,Z333,Z333⟩,⟨Z1177,(R (R Z4856 u14 14) u78 78),Z1177,Z1177⟩,⟨(R Z1971 u110 110),Z6138,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2843 117),Z7229,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4023 u14 14) u78 78) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1374 91),Z5055,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z6454,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,⟨Z3098,Z7643,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z845 65),Z4472,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1521 u14 14),(R Z5408 u120 120),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u109 Z2441 109),(R Z6659 u110 110),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3375,(R Z7787 u110 110),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3430,Z7835,(R u1 Z12 1)⟩,⟨Z917,(R Z4655 u112 112),Z917,Z917⟩,⟨Z1569,(R Z5592 u96 96),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6758,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3644,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1104,(R (R Z4788 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u4 Z1831 4),Z5966,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),Z7024,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3860,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z4893 u14 14) u78 78),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2002,(R Z6218 u110 110),Z2002,Z2002⟩,⟨(R u57 Z2928 57),Z7278,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u16 Z710 16),(R Z4072 u96 96),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1409,Z5202,Z1409,Z1409⟩,⟨(R Z2236 u105 105),Z6522,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R (R Z3208 u110 110) u125 125),Z7679,(R (R Z3208 u110 110) u125 125),(R (R Z3208 u110 110) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R Z4718 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1611,(R Z5642 u96 96),Z1611,Z1611⟩,⟨(R Z2607 u122 122),Z6860,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z228,Z3694,Z228,Z228⟩,⟨Z1127,(R (R (R Z4822 u14 14) u78 78) u120 120),Z1127,Z1127⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨(R u53 Z2754 53),Z7108,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u106 Z476 106),Z3884,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1299,Z4925,Z1299,Z1299⟩,⟨Z2026,(R Z6290 u64 64),Z2026,Z2026⟩,⟨(R u57 Z3010 57),(R Z7397 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z748,Z4171,Z748,Z748⟩,⟨Z1461,(R (R Z5294 u112 112) u120 120),Z1461,Z1461⟩,⟨(R u106 Z2271 106),Z6562,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3258 u125 125),Z7724,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3547,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4749 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1735,Z5693,Z1735,Z1735⟩,⟨Z2661,(R Z6913 u110 110),Z2661,Z2661⟩⟩,⟨⟨Z303,Z3761,Z303,Z303⟩,⟨Z1160,(R (R (R Z4842 u14 14) u78 78) u112 112),Z1160,Z1160⟩,⟨Z1941,Z6090,Z1941,Z1941⟩,⟨(R Z2805 u120 120),Z7176,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z3997 u14 14) u78 78) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1328,Z5009,Z1328,Z1328⟩,⟨Z2060,Z6410,Z2060,Z2060⟩,⟨(R Z3074 u64 64),(R Z7577 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u16 (R Z779 u14 14) 16),(R Z4428 u96 96),(R u16 (R Z779 u14 14) 16),(R u16 (R Z779 u14 14) 16)⟩,⟨(R Z1499 u125 125),(R Z5366 u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2407,(R Z6626 u64 64),Z2407,Z2407⟩,⟨Z3331,(R Z7762 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3594,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R (R Z4768 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1791,(R Z5846 u112 112),Z1791,Z1791⟩,⟨Z2694,Z6976,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z340 4),Z3801,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1181,(R (R Z4870 u14 14) u78 78),Z1181,Z1181⟩,⟨(R Z1975 u110 110),(R Z6154 u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2847 117),Z7242,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4031 u14 14) u78 78),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u91 Z1378 91),Z5072,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2196,Z6470,Z2196,Z2196⟩,⟨(R Z3102 u122 122),Z7654,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z879,Z4520,Z879,Z879⟩,⟨Z1544,(R Z5512 u96 96),Z1544,Z1544⟩,⟨Z2445,(R Z6670 u64 64),Z2445,Z2445⟩,⟨Z3384,(R Z7796 u64 64),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R (R Z7839 u64 64) u110 110),(R u1 Z16 1)⟩,⟨(R Z942 u27 27),(R (R Z4660 u112 112) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u91 Z1592 91),(R Z5596 u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6821,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3671,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1114,(R (R Z4794 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u4 Z1837 4),Z5986,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),(R (R Z7033 u64 64) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3868,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R Z4897 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2010,Z6238,Z2010,Z2010⟩,⟨(R u121 Z2943 121),(R (R Z7289 u64 64) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z714 16),Z4088,(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R Z1418 u27 27),(R (R Z5240 u96 96) u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2241 u105 105),Z6534,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R Z3232 u64 64),(R Z7686 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R (R Z4734 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u16 Z1618 16),(R (R Z5649 u96 96) u120 120),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R Z2611 u122 122),(R (R Z6880 u64 64) u110 110),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R Z254 u14 14),Z3725,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1132,(R (R (R Z4826 u14 14) u78 78) u96 96),Z1132,Z1132⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6050,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2758 53),(R Z7124 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z3973 u14 14) u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1309,Z4940,Z1309,Z1309⟩,⟨Z2030,Z6361,Z2030,Z2030⟩,⟨(R u121 Z3027 121),Z7510,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z752 u80 80),(R Z4204 u96 96),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1472,Z5300,Z1472,Z1472⟩,⟨(R Z2293 u112 112),Z6570,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3263 u125 125),(R Z7740 u64 64),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3564,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4754 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z1746 106),(R Z5732 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2666,Z6921,Z2666,Z2666⟩⟩,⟨⟨Z321,Z3776,Z321,Z321⟩,⟨Z1164,(R (R Z4846 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1948,Z6106,Z1948,Z1948⟩,⟨(R u53 Z2809 53),Z7182,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4004 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1338 u122 122),(R Z5036 u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6426,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3084,Z7620,Z3084,Z3084⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4456 u96 96) u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1504,(R Z5398 u112 112),Z1504,Z1504⟩,⟨Z2411,Z6642,Z2411,Z2411⟩,⟨Z3351,(R Z7768 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3614,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1084,(R (R Z4773 u14 14) u78 78),Z1084,Z1084⟩,⟨Z1805,Z5855,Z1805,Z1805⟩,⟨Z2707,Z6986,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z347 4),Z3826,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1191,(R (R Z4874 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1981,Z6170,Z1981,Z1981⟩,⟨(R Z2880 u64 64),(R Z7247 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u109 Z638 109),(R (R (R Z4036 u14 14) u78 78) u120 120),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u91 Z1385 91),(R Z5126 u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2209,Z6486,Z2209,Z2209⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7658,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z888,(R Z4539 u120 120),Z888,Z888⟩,⟨(R (R Z1550 u78 78) u96 96),Z5521,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2455,Z6682,Z2455,Z2455⟩,⟨Z3390,(R Z7817 u64 64),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,(R Z7843 u110 110),(R u65 Z21 65)⟩,⟨(R u91 Z954 91),Z4674,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u91 Z1596 91),(R (R Z5632 u96 96) u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2576,Z6833,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z207 65),Z3682,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1118,(R (R Z4798 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u68 Z1853 68),Z5998,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),Z7042,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3876,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R (R Z4901 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2014,Z6253,Z2014,Z2014⟩,⟨(R u57 Z2950 57),(R Z7342 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z721,Z4112,Z721,Z721⟩,⟨(R u91 Z1424 91),Z5247,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2249,Z6542,Z2249,Z2249⟩,⟨Z3237,(R Z7696 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3530,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4739 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1659,(R Z5656 u112 112),Z1659,Z1659⟩,⟨Z2635,Z6891,Z2635,Z2635⟩⟩,⟨⟨(R Z275 u78 78),Z3730,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1143,(R (R (R Z4832 u14 14) u78 78) u96 96),Z1143,Z1143⟩,⟨(R u117 Z1913 117),Z6062,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2762 53),Z7135,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z3981 u14 14) u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1315,(R Z4975 u120 120),Z1315,Z1315⟩,⟨Z2036,Z6378,Z2036,Z2036⟩,⟨(R u121 Z3037 121),Z7525,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z756 u80 80),(R Z4264 u96 96),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1479,(R Z5327 u96 96),Z1479,Z1479⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6589,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7753 u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3582,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1053 117),(R (R Z4759 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1765,(R Z5749 u120 120),Z1765,Z1765⟩,⟨Z2671,Z6930,Z2671,Z2671⟩⟩,⟨⟨Z328,Z3786,Z328,Z328⟩,⟨Z1172,(R (R (R Z4852 u14 14) u78 78) u112 112),Z1172,Z1172⟩,⟨Z1962,Z6126,Z1962,Z1962⟩,⟨(R u53 Z2819 53),(R Z7211 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4013 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1369 91),Z5044,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),Z6442,(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122)⟩,⟨Z3088,Z7637,Z3088,Z3088⟩⟩,⟨⟨(R u1 Z823 1),(R Z4464 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1511,Z5403,Z1511,Z1511⟩,⟨Z2421,Z6654,Z2421,Z2421⟩,⟨Z3357,Z7782,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3620,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1092,(R (R Z4779 u14 14) u78 78),Z1092,Z1092⟩,⟨Z1815,Z5861,Z1815,Z1815⟩,⟨Z2716,(R Z7000 u64 64),Z2716,Z2716⟩⟩,⟨⟨(R u68 Z361 68),Z3830,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1202,(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),Z1202,Z1202⟩,⟨Z1986,Z6190,Z1986,Z1986⟩,⟨(R Z2885 u64 64),Z7259,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4043 u14 14) u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u91 Z1389 91),(R Z5177 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2221,Z6493,Z2221,Z2221⟩,⟨(R Z3180 u64 64),(R Z7666 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z901,(R Z4594 u112 112),Z901,Z901⟩,⟨Z1555,(R Z5538 u120 120),Z1555,Z1555⟩,⟨(R u16 Z2463 16),(R (R Z6698 u64 64) u110 110),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3417,(R Z7822 u64 64),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3425,(R Z7832 u64 64),(R u1 Z8 1)⟩,⟨Z914,Z4620,Z914,Z914⟩,⟨Z1563,(R Z5571 u112 112),Z1563,Z1563⟩,⟨(R Z2475 u64 64),(R Z6730 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u68 Z173 68),Z3639,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1101,(R (R Z4785 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u4 Z1825 4),Z5954,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),Z7016,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3854,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1211,(R (R (R Z4890 u14 14) u78 78) u120 120),Z1211,Z1211⟩,⟨Z1996,Z6206,Z1996,Z1996⟩,⟨(R u57 Z2922 57),Z7272,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u16 Z707 16),(R (R Z4048 u14 14) u78 78),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1394,Z5196,Z1394,Z1394⟩,⟨Z2233,Z6510,Z2233,Z2233⟩,⟨(R (R (R Z3205 u110 110) u122 122) u125 125),Z7675,(R (R (R Z3205 u110 110) u122 122) u125 125),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3491,(R (R Z7850 u64 64) u110 110),(R u65 Z27 65)⟩,⟨Z970,Z4706,Z970,Z970⟩,⟨Z1607,(R Z5638 u96 96),Z1607,Z1607⟩,⟨Z2598,Z6846,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z218 65),Z3690,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1124,(R (R (R Z4819 u14 14) u78 78) u112 112),Z1124,Z1124⟩,⟨(R u68 Z1862 68),Z6018,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),Z7089,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3881,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1280 121),Z4916,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2023,(R Z6278 u110 110),Z2023,Z2023⟩,⟨(R u57 Z3000 57),Z7385,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z745,(R Z4140 u96 96),Z745,Z745⟩,⟨(R Z1446 u96 96),Z5262,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2267,(R Z6553 u110 110),Z2267,Z2267⟩,⟨Z3247,Z7720,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z88,Z3540,Z88,Z88⟩,⟨(R u68 Z1010 68),(R (R Z4746 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1706 u105 105),(R Z5688 u112 112),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2649,Z6908,Z2649,Z2649⟩⟩,⟨⟨Z281,Z3756,Z281,Z281⟩,⟨Z1155,(R (R (R Z4837 u14 14) u78 78) u96 96),Z1155,Z1155⟩,⟨Z1935,Z6078,Z1935,Z1935⟩,⟨(R u117 Z2787 117),(R Z7162 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z541,(R (R Z3988 u14 14) u78 78),Z541,Z541⟩,⟨Z1322,Z5000,Z1322,Z1322⟩,⟨Z2047,Z6402,Z2047,Z2047⟩,⟨Z3052,(R Z7556 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u16 Z768 16),Z4380,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R Z1496 u125 125),(R Z5351 u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2374 u14 14) u42 42),Z6610,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3319,(R Z7758 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3589,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R (R Z4765 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1787,(R (R Z5839 u112 112) u120 120),Z1787,Z1787⟩,⟨Z2680,Z6965,Z2680,Z2680⟩⟩,⟨⟨Z334,Z3797,Z334,Z334⟩,⟨Z1178,(R (R Z4857 u14 14) u78 78),Z1178,Z1178⟩,⟨(R Z1972 u110 110),Z6142,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2844 117),Z7232,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4024 u14 14) u78 78) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1375 91),(R Z5066 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2189,Z6457,Z2189,Z2189⟩,⟨(R Z3099 u122 122),Z7646,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u65 Z849 65),Z4492,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1531,Z5411,Z1531,Z1531⟩,⟨(R u109 Z2442 109),Z6662,(R u109 Z2442 109),(R u109 Z2442 109)⟩,⟨Z3376,(R Z7790 u64 64),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3441,(R Z7836 u64 64),(R u1 Z13 1)⟩,⟨(R Z938 u27 27),(R Z4656 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1573,(R Z5593 u96 96),Z1573,Z1573⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6761,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3647,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1105,(R (R Z4790 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u4 Z1833 4),Z5974,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),(R Z7026 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3861,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z4894 u14 14) u78 78) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2003,Z6222,Z2003,Z2003⟩,⟨(R u57 Z2929 57),(R Z7279 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u16 Z711 16),Z4076,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1410,(R Z5222 u96 96),Z1410,Z1410⟩,⟨(R Z2237 u105 105),Z6526,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R (R (R Z3209 u110 110) u122 122) u125 125),(R Z7681 u64 64),(R (R (R Z3209 u110 110) u122 122) u125 125),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R Z4719 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u16 Z1612 16),(R (R Z5643 u96 96) u120 120),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R Z2608 u122 122),(R Z6862 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R Z249 u14 14),Z3696,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1128,(R (R Z4823 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u53 Z1874 53),Z6034,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),Z7112,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u106 Z482 106),Z3885,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1300,Z4926,Z1300,Z1300⟩,⟨Z2027,Z6350,Z2027,Z2027⟩,⟨(R u57 Z3011 57),Z7501,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z749,(R Z4175 u120 120),Z749,Z749⟩,⟨Z1469,(R Z5297 u112 112),Z1469,Z1469⟩,⟨(R u106 Z2272 106),(R Z6565 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3259 u125 125),(R Z7731 u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3548,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4750 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1736 u42 42),Z5695,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2662,Z6914,Z2662,Z2662⟩⟩,⟨⟨Z304,Z3762,Z304,Z304⟩,⟨Z1161,(R (R Z4843 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1942,Z6094,Z1942,Z1942⟩,⟨Z2806,Z7177,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z3999 u14 14) u78 78) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1331,(R Z5022 u112 112),Z1331,Z1331⟩,⟨(R (R Z2077 u112 112) u120 120),Z6414,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R Z3075 u64 64),Z7586,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R Z4448 u96 96),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨Z1500,Z5368,Z1500,Z1500⟩,⟨Z2408,Z6630,Z2408,Z2408⟩,⟨Z3337,(R Z7763 u110 110),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3596,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1076,(R (R Z4770 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1799,(R (R Z5849 u112 112) u120 120),Z1799,Z1799⟩,⟨Z2696,Z6979,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z341 4),Z3803,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1182,(R (R Z4871 u14 14) u78 78),Z1182,Z1182⟩,⟨(R Z1976 u110 110),Z6158,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2848 117),(R Z7244 u110 110),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u45 45),(R (R Z4032 u14 14) u78 78),(R (R Z622 u14 14) u45 45),(R (R Z622 u14 14) u45 45)⟩,⟨(R u91 Z1379 91),(R Z5102 u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2198,Z6474,Z2198,Z2198⟩,⟨(R Z3104 u122 122),Z7655,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z882,(R Z4526 u112 112),Z882,Z882⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5514 u96 96) u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2446,(R Z6671 u64 64),Z2446,Z2446⟩,⟨Z3385,Z7805,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3469,Z7840,(R u1 Z17 1)⟩,⟨(R Z943 u27 27),(R Z4670 u112 112),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1593,(R (R Z5601 u96 96) u112 112),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6823,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z192 1),Z3672,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1115,(R (R (R Z4795 u14 14) u78 78) u120 120),Z1115,Z1115⟩,⟨(R u4 Z1838 4),Z5989,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),(R Z7035 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3873,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z4898 u14 14) u78 78) u120 120),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2011,Z6242,Z2011,Z2011⟩,⟨(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),Z7290,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u16 Z715 16),(R Z4094 u112 112),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R Z1419 u27 27),(R Z5241 u96 96),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2242,Z6537,Z2242,Z2242⟩,⟨(R Z3233 u64 64),(R Z7687 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3506,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4735 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u16 Z1620 16),(R Z5650 u96 96),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2613,(R Z6882 u64 64),Z2613,Z2613⟩⟩,⟨⟨Z257,Z3726,Z257,Z257⟩,⟨Z1134,(R (R (R Z4827 u14 14) u78 78) u96 96),Z1134,Z1134⟩,⟨(R u117 Z1907 117),Z6054,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z7126,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z515,(R (R Z3975 u14 14) u78 78),Z515,Z515⟩,⟨Z1310,Z4946,Z1310,Z1310⟩,⟨Z2032,Z6362,Z2032,Z2032⟩,⟨(R u121 Z3028 121),(R Z7511 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z753 u80 80),Z4212,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1473,(R Z5303 u120 120),Z1473,Z1473⟩,⟨(R u109 Z2336 109),Z6577,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3291,Z7746,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3566,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z4755 u14 14) u78 78) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z1749 106),(R Z5737 u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2667,Z6923,Z2667,Z2667⟩⟩,⟨⟨Z322,Z3778,Z322,Z322⟩,⟨Z1165,(R (R Z4847 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1951,Z6114,Z1951,Z1951⟩,⟨(R u53 Z2810 53),Z7185,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4005 u14 14) u78 78),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R Z1339 u122 122),(R (R Z5038 u112 112) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6430,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3085,(R Z7622 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u16 (R Z784 u14 14) 16),(R Z4457 u96 96),(R u16 (R Z784 u14 14) 16),(R u16 (R Z784 u14 14) 16)⟩,⟨Z1505,(R (R Z5399 u112 112) u120 120),Z1505,Z1505⟩,⟨Z2418,Z6646,Z2418,Z2418⟩,⟨Z3352,Z7777,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3615,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1087,(R (R Z4775 u14 14) u78 78),Z1087,Z1087⟩,⟨Z1808,Z5856,Z1808,Z1808⟩,⟨(R Z2713 u120 120),Z6990,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3827,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1192,(R (R Z4875 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1982,Z6178,Z1982,Z1982⟩,⟨(R Z2881 u64 64),Z7251,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z639,(R (R Z4037 u14 14) u78 78),Z639,Z639⟩,⟨(R u91 Z1386 91),(R Z5131 u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2212,(R Z6489 u64 64),Z2212,Z2212⟩,⟨Z3158,(R Z7659 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z890,Z4548,Z890,Z890⟩,⟨(R Z1551 u78 78),(R Z5525 u112 112),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u16 Z2458 16),(R Z6686 u64 64),(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3412,Z7818,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3473,(R Z7844 u110 110),(R u65 Z23 65)⟩,⟨Z956,Z4676,Z956,Z956⟩,⟨(R u91 Z1597 91),(R (R Z5633 u96 96) u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2581,(R Z6835 u110 110),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z208 65),Z3683,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1119,(R (R (R Z4813 u14 14) u78 78) u96 96),Z1119,Z1119⟩,⟨(R u68 Z1854 68),Z6002,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z7043,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3877,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4902 u14 14) u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2016,Z6262,Z2016,Z2016⟩,⟨(R u57 Z2951 57),(R Z7352 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z723,Z4116,Z723,Z723⟩,⟨(R u91 Z1429 91),(R Z5251 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2250,Z6545,Z2250,Z2250⟩,⟨Z3243,Z7699,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3531,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4740 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u1 Z1663 1),Z5657,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z6901,Z2639,Z2639⟩⟩,⟨⟨(R Z276 u78 78),Z3732,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1146,(R (R (R Z4833 u14 14) u78 78) u96 96),Z1146,Z1146⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6066,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2763 53),(R Z7136 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z3982 u14 14) u78 78),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1316,(R Z4982 u96 96),Z1316,Z1316⟩,⟨Z2038,Z6382,Z2038,Z2038⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7529,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z757,Z4268,Z757,Z757⟩,⟨Z1481,Z5334,Z1481,Z1481⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z6594,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7754,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3583,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z4761 u14 14) u78 78) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1770,Z5804,Z1770,Z1770⟩,⟨Z2672,(R Z6931 u64 64),Z2672,Z2672⟩⟩,⟨⟨Z329,Z3787,Z329,Z329⟩,⟨Z1174,(R (R Z4853 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1963,Z6129,Z1963,Z1963⟩,⟨(R u53 Z2820 53),Z7212,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4015 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1370 91),Z5048,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),(R Z6446 u64 64),(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,⟨Z3095,Z7638,Z3095,Z3095⟩⟩,⟨⟨(R u1 Z825 1),(R Z4465 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1513,(R Z5404 u120 120),Z1513,Z1513⟩,⟨(R u109 Z2438 109),Z6655,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3359,(R Z7783 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3632,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1093,(R (R (R Z4780 u14 14) u78 78) u120 120),Z1093,Z1093⟩,⟨Z1816,(R Z5864 u120 120),Z1816,Z1816⟩,⟨(R Z2717 u120 120),Z7003,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u68 Z366 68),Z3831,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1203,(R (R (R Z4886 u14 14) u78 78) u112 112),Z1203,Z1203⟩,⟨Z1988,Z6193,Z1988,Z1988⟩,⟨(R u57 Z2914 57),Z7262,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4044 u14 14) u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u91 Z1390 91),Z5182,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2222,Z6494,Z2222,Z2222⟩,⟨(R Z3181 u64 64),Z7667,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z903,(R Z4596 u112 112),Z903,Z903⟩,⟨Z1556,(R Z5566 u112 112),Z1556,Z1556⟩,⟨Z2465,Z6702,Z2465,Z2465⟩,⟨Z3418,Z7824,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3427,(R Z7833 u110 110),(R u1 Z9 1)⟩,⟨Z915,(R Z4651 u112 112),Z915,Z915⟩,⟨Z1567,(R Z5583 u120 120),Z1567,Z1567⟩,⟨Z2507,Z6750,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z174 68),Z3641,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1102,(R (R (R Z4786 u14 14) u78 78) u96 96),Z1102,Z1102⟩,⟨(R u4 Z1827 4),Z5958,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),(R Z7021 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z384 u80 80),Z3858,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R Z1229 u96 96),(R (R Z4891 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1998,Z6210,Z1998,Z1998⟩,⟨(R u57 Z2926 57),(R Z7274 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u16 Z708 16),Z4060,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1405,Z5197,Z1405,Z1405⟩,⟨Z2234,Z6514,Z2234,Z2234⟩,⟨(R (R Z3206 u122 122) u125 125),(R Z7677 u64 64),(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3493,(R (R Z7851 u64 64) u110 110),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),Z4708,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1608,(R (R Z5639 u96 96) u120 120),Z1608,Z1608⟩,⟨Z2599,(R Z6847 u64 64),Z2599,Z2599⟩⟩,⟨⟨(R u65 Z219 65),Z3691,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1125,(R (R Z4820 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u68 Z1863 68),Z6022,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7091 u110 110),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R Z464 u42 42),Z3882,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1288,Z4920,Z1288,Z1288⟩,⟨Z2024,Z6282,Z2024,Z2024⟩,⟨(R u57 Z3001 57),(R Z7387 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z746,Z4143,Z746,Z746⟩,⟨Z1447,Z5267,Z1447,Z1447⟩,⟨(R Z2268 u42 42),Z6557,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3256,Z7721,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3545,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z4747 u14 14) u78 78) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1712,(R (R Z5689 u112 112) u120 120),Z1712,Z1712⟩,⟨Z2658,Z6910,Z2658,Z2658⟩⟩,⟨⟨Z301,Z3758,Z301,Z301⟩,⟨Z1157,(R (R Z4838 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1937,Z6082,Z1937,Z1937⟩,⟨(R u117 Z2788 117),(R Z7171 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z3994 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1325,(R Z5005 u112 112),Z1325,Z1325⟩,⟨Z2052,Z6406,Z2052,Z2052⟩,⟨Z3072,Z7567,Z3072,Z3072⟩⟩,⟨⟨(R u16 Z777 16),(R Z4407 u120 120),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R Z1497 u125 125),Z5352,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2401,(R Z6614 u110 110),Z2401,Z2401⟩,⟨Z3321,(R Z7759 u110 110),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3591,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R (R Z4766 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1788,(R Z5842 u112 112),Z1788,Z1788⟩,⟨Z2690,(R Z6970 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u4 Z335 4),Z3799,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1179,(R (R Z4858 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1973,Z6146,Z1973,Z1973⟩,⟨(R u117 Z2845 117),Z7235,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z599,(R (R Z4027 u14 14) u78 78),Z599,Z599⟩,⟨(R u91 Z1376 91),Z5067,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2191,Z6462,Z2191,Z2191⟩,⟨(R Z3100 u122 122),Z7649,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z859,(R Z4499 u120 120),Z859,Z859⟩,⟨Z1533,Z5416,Z1533,Z1533⟩,⟨(R u109 Z2443 109),Z6666,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3380,(R (R Z7793 u64 64) u110 110),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3443,(R Z7837 u110 110),(R u1 Z14 1)⟩,⟨Z940,(R (R Z4658 u112 112) u120 120),Z940,Z940⟩,⟨(R u91 Z1590 91),(R (R Z5594 u96 96) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6804,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z181 1),Z3649,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1110,(R (R (R Z4792 u14 14) u78 78) u112 112),Z1110,Z1110⟩,⟨(R u4 Z1834 4),Z5978,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),Z7028,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3862,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4895 u14 14) u78 78),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2007,Z6226,Z2007,Z2007⟩,⟨(R u121 Z2936 121),Z7280,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 Z712 16),Z4078,(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1412,(R Z5228 u112 112),Z1412,Z1412⟩,⟨(R Z2238 u105 105),(R Z6530 u64 64),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3211,(R Z7682 u110 110),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z4720 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u16 Z1614 16),(R Z5644 u96 96),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2609,Z6871,Z2609,Z2609⟩⟩,⟨⟨(R Z250 u14 14),Z3719,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1129,(R (R Z4824 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u117 Z1900 117),Z6038,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2756 53),(R Z7117 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3886,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1302,Z4928,Z1302,Z1302⟩,⟨Z2028,Z6354,Z2028,Z2028⟩,⟨(R u57 Z3013 57),Z7502,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z750,Z4187,Z750,Z750⟩,⟨Z1470,Z5298,Z1470,Z1470⟩,⟨(R u106 Z2282 106),(R Z6566 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3260 u125 125),(R Z7732 u64 64),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3550,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R Z4751 u14 14) u78 78),Z1023,Z1023⟩,⟨(R Z1738 u42 42),Z5696,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2663,(R Z6916 u64 64),Z2663,Z2663⟩⟩,⟨⟨Z310,Z3763,Z310,Z310⟩,⟨Z1162,(R (R Z4844 u14 14) u78 78),Z1162,Z1162⟩,⟨Z1945,(R Z6098 u64 64),Z1945,Z1945⟩,⟨(R u53 Z2807 53),Z7179,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R (R Z4000 u14 14) u78 78) u96 96),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R Z1336 u122 122),Z5023,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2078 u112 112),Z6418,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R Z3077 u64 64),(R Z7587 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u16 (R Z781 u14 14) 16),(R Z4452 u96 96),(R u16 (R Z781 u14 14) 16),(R u16 (R Z781 u14 14) 16)⟩,⟨Z1501,Z5372,Z1501,Z1501⟩,⟨Z2409,Z6634,Z2409,Z2409⟩,⟨Z3339,(R (R Z7765 u64 64) u110 110),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3599,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1079,(R (R (R Z4771 u14 14) u78 78) u96 96),Z1079,Z1079⟩,⟨Z1802,(R Z5852 u112 112),Z1802,Z1802⟩,⟨Z2701,Z6980,Z2701,Z2701⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3806,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1184,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1184,Z1184⟩,⟨Z1977,Z6162,Z1977,Z1977⟩,⟨(R Z2857 u120 120),Z7245,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R (R Z4033 u14 14) u78 78) u120 120),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R u91 Z1381 91),(R Z5118 u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2204,(R Z6478 u110 110),Z2204,Z2204⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7656 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z885,(R Z4528 u112 112),Z885,Z885⟩,⟨(R Z1548 u96 96),(R Z5515 u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2447,(R Z6674 u110 110),Z2447,Z2447⟩,⟨Z3386,(R Z7807 u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3470,(R Z7841 u64 64),(R u1 Z18 1)⟩,⟨(R u91 Z948 91),(R Z4671 u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1594,(R Z5607 u96 96),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6825 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3675,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1116,(R (R Z4796 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u68 Z1848 68),Z5990,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),(R Z7036 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3874,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z4899 u14 14) u78 78) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2012,Z6246,Z2012,Z2012⟩,⟨(R u57 Z2947 57),(R Z7291 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z716,Z4104,Z716,Z716⟩,⟨Z1420,(R (R Z5243 u96 96) u120 120),Z1420,Z1420⟩,⟨Z2247,Z6538,Z2247,Z2247⟩,⟨(R Z3234 u64 64),Z7691,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3527,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4737 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u16 Z1623 16),(R Z5651 u96 96),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2623,(R Z6883 u64 64),Z2623,Z2623⟩⟩,⟨⟨Z264,Z3727,Z264,Z264⟩,⟨Z1135,(R (R (R Z4829 u14 14) u78 78) u96 96),Z1135,Z1135⟩,⟨(R u117 Z1909 117),Z6058,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2760 53),Z7131,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z3976 u14 14) u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1311,(R Z4966 u96 96),Z1311,Z1311⟩,⟨Z2033,Z6370,Z2033,Z2033⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7516,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z754 u80 80),Z4236,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1474,Z5304,Z1474,Z1474⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z6578,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7747 u64 64),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3568,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1041 53),(R (R Z4756 u14 14) u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u106 Z1755 106),Z5740,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2668,Z6925,Z2668,Z2668⟩⟩,⟨⟨Z323,Z3780,Z323,Z323⟩,⟨Z1167,(R (R Z4848 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1954,Z6118,Z1954,Z1954⟩,⟨(R u53 Z2817 53),(R Z7187 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4007 u14 14) u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R Z1340 u122 122),(R Z5041 u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6434 u110 110),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3086,(R Z7631 u64 64),Z3086,Z3086⟩⟩,⟨⟨Z811,(R Z4459 u96 96),Z811,Z811⟩,⟨Z1507,(R Z5401 u112 112),Z1507,Z1507⟩,⟨Z2419,(R Z6650 u64 64),Z2419,Z2419⟩,⟨Z3353,(R Z7778 u110 110),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3617,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1088,(R (R (R Z4777 u14 14) u78 78) u112 112),Z1088,Z1088⟩,⟨Z1813,(R Z5858 u120 120),Z1813,Z1813⟩,⟨(R Z2714 u120 120),(R Z6991 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3828,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1197,(R (R (R Z4883 u14 14) u78 78) u112 112),Z1197,Z1197⟩,⟨Z1984,Z6182,Z1984,Z1984⟩,⟨(R Z2883 u64 64),Z7254,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u109 Z640 109),(R (R Z4039 u14 14) u78 78),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u91 Z1387 91),Z5147,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2214,(R Z6490 u64 64),Z2214,Z2214⟩,⟨Z3177,Z7661,Z3177,Z3177⟩⟩,⟨⟨Z895,Z4550,Z895,Z895⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5528 u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2459,(R Z6690 u110 110),Z2459,Z2459⟩,⟨Z3413,(R Z7819 u110 110),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3475,(R (R Z7845 u64 64) u110 110),(R u65 Z24 65)⟩,⟨(R u91 Z958 91),(R Z4679 u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u91 Z1598 91),(R (R Z5635 u96 96) u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2582,Z6837,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z212 65),Z3684,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1121,(R (R Z4814 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u68 Z1857 68),Z6006,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),Z7050,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z436 u105 105),Z3878,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4903 u14 14) u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2018,Z6266,Z2018,Z2018⟩,⟨(R u57 Z2953 57),(R Z7361 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z742,Z4118,Z742,Z742⟩,⟨(R u91 Z1430 91),Z5252,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2259,Z6546,Z2259,Z2259⟩,⟨Z3244,Z7700,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3534,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4742 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u65 Z1689 65),Z5660,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,Z6903,Z2645,Z2645⟩⟩,⟨⟨Z277,Z3743,Z277,Z277⟩,⟨Z1151,(R (R (R (R Z4834 u14 14) u78 78) u96 96) u120 120),Z1151,Z1151⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6070,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2784 117),Z7152,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z532,(R (R Z3983 u14 14) u78 78),Z532,Z532⟩,⟨Z1317,(R Z4990 u96 96),Z1317,Z1317⟩,⟨Z2042,(R Z6386 u110 110),Z2042,Z2042⟩,⟨(R u121 Z3039 121),(R Z7530 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u16 Z764 16),Z4272,(R u16 Z764 16),(R u16 Z764 16)⟩,⟨Z1485,(R Z5341 u96 96),Z1485,Z1485⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z6598 u64 64),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7755 u110 110),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3585,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1058 117),(R (R Z4762 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1773,Z5808,Z1773,Z1773⟩,⟨Z2674,Z6948,Z2674,Z2674⟩⟩,⟨⟨Z330,Z3789,Z330,Z330⟩,⟨Z1175,(R (R Z4854 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1966,Z6130,Z1966,Z1966⟩,⟨(R u53 Z2821 53),Z7213,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4016 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1372 91),Z5050,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),Z6450,(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122)⟩,⟨Z3096,Z7641,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z840 65),(R Z4466 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1515,Z5406,Z1515,Z1515⟩,⟨(R u109 Z2439 109),(R Z6657 u110 110),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3372,Z7784,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3633,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1097,(R (R Z4781 u14 14) u78 78),Z1097,Z1097⟩,⟨Z1817,Z5866,Z1817,Z1817⟩,⟨(R Z2718 u120 120),(R Z7005 u110 110),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u68 Z367 68),Z3833,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1207,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1207,Z1207⟩,⟨Z1990,Z6194,Z1990,Z1990⟩,⟨(R u57 Z2916 57),(R Z7264 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4045 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u91 Z1391 91),Z5185,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2223,Z6498,Z2223,Z2223⟩,⟨(R Z3182 u64 64),(R Z7672 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z908,(R Z4606 u120 120),Z908,Z908⟩,⟨Z1557,(R Z5567 u112 112),Z1557,Z1557⟩,⟨(R u16 Z2467 16),(R Z6706 u64 64),(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3420,(R Z7827 u110 110),Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38370 ok38370)
