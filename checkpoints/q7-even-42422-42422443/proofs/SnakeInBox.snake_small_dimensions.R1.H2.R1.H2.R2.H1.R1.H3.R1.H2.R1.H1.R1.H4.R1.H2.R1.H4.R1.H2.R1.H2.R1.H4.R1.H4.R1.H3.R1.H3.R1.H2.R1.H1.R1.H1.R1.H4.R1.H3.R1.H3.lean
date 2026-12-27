import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s30514 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522861) (lf 90117) (lf 90117)) (node (lf 8486322021408760414342) (lf 9298194935630231552044) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15302435010) (lf 1022407285433204758) (lf 15302435010) (lf 15302435010)) (node (lf 15638257893) (lf 1153040264614051902) (lf 15638257893) (lf 15638257893))) (node (node (lf 11610988683) (lf 3490145) (lf 11610988683) (lf 11610988683)) (node (lf 8707655931444491223180) (lf 8265123229802647207990) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465358) (lf 1022431475763118118) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114718439)) (node (node (lf 2214797335) (lf 11678048302) (lf 2214797335) (lf 2214797335)) (node (lf 12550824083) (lf 138553095848026) (lf 12550824083) (lf 12550824083)) (node (lf 103971162662587912732344344) (lf 140752723771472) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 16443547829)) (node (node (lf 12819030159) (lf 126452897726548) (lf 12819030159) (lf 12819030159)) (node (lf 32439015923739) (lf 1135033558256894036) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287299617) (lf 1153018271965249562) (lf 53332287299617) (lf 53332287299617)) (lf 9445881521099733975230))) (node (node (node (lf 1597587) (lf 3277113) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 8043699246124900122670) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575395639430) (lf 140754333909014) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958125) (lf 1153043564893814872) (lf 1958125) (lf 1958125))) (node (node (lf 1140973581) (lf 3391851) (lf 1140973581) (lf 1140973581)) (node (lf 97318524477583) (lf 138550948364346) (lf 97318524477583) (lf 97318524477583)) (node (lf 123159329734800) (lf 1130525564072607792) (lf 123159329734800) (lf 123159329734800)) (lf 141303419314385)) (node (node (lf 1269787) (lf 1135007170716205110) (lf 1269787) (lf 1269787)) (node (lf 12685058213) (lf 139654889193596) (lf 12685058213) (lf 12685058213)) (node (lf 1126021967331803290) (lf 6493974566855176880140) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 16577781943)) (node (node (lf 1297089471455625232) (lf 1135030260460388448) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685107381) (lf 9298194960918998990938) (lf 12685107381) (lf 12685107381)) (node (lf 9445746397715736690848) (lf 1153035864554209312) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3514795))) (node (node (node (lf 204817) (lf 3342661) (lf 204817) (lf 204817)) (node (lf 11611234467) (lf 123157382692916) (lf 11611234467) (lf 11611234467)) (node (lf 6107521035) (lf 1022421579755667488) (lf 6107521035) (lf 6107521035)) (lf 7584194661)) (node (node (lf 14026940557) (lf 3252619) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 126457528238156) (lf 1450033) (lf 1450033)) (node (lf 5973385285) (lf 1022424880169648188) (lf 5973385285) (lf 5973385285)) (lf 974931)) (node (node (lf 12550627475) (lf 15033171975) (lf 12550627475) (lf 12550627475)) (node (lf 105015642742935) (lf 9371927886321861476428) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 1153011674090078222) (lf 69825498701915) (lf 69825498701915)) (lf 1153056760913395896)) (node (node (lf 55528894341157) (lf 100067101294636) (lf 55528894341157) (lf 55528894341157)) (node (lf 1432213954964701230) (lf 1022418279878557708) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 107598382910851810972958756) (lf 1153024869840420902) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3244303))) (node (node (node (lf 9597722763) (lf 3408215) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 12214452278) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 1022425978070679588) (lf 114912724082829) (lf 114912724082829)) (lf 16980484301)) (node (node (lf 1482899) (lf 3539327) (lf 1482899) (lf 1482899)) (node (lf 1080961229026328744) (lf 15301640276) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 135804250415303) (lf 1022435875822960708) (lf 135804250415303) (lf 135804250415303)) (lf 2056371)) (node (node (lf 10805797015) (lf 963882479503720524) (lf 10805797015) (lf 10805797015)) (node (lf 1405154423310975000) (lf 1080987063388209230) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 17114603743) (lf 8560289127390813863950) (lf 17114603743) (lf 17114603743)) (lf 141304224653501)) (node (node (lf 1368103) (lf 8855355984270085161004) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 1130494775464869902) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 1153035865627951152) (lf 135805189808295) (lf 135805189808295)) (lf 3244321)))) (node (node (node (node (lf 286731) (lf 3211569) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 100067235512366) (lf 2751782949) (lf 2751782949)) (node (lf 47834058006599) (lf 1130500273559961622) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257833) (lf 8560226106682844512324) (lf 15638257833) (lf 15638257833))) (node (node (lf 112711552868493) (lf 3424613) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 8486529194683838267446) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 140752723427366) (lf 62127843434573) (lf 62127843434573)) (lf 62129454063665)) (node (node (lf 5972959257) (lf 1035923580867362862) (lf 5972959257) (lf 5972959257)) (node (lf 93091568025198314593337380) (lf 131956428636256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384921) (lf 1044959922616074328) (lf 14564384921) (lf 14564384921)) (lf 8523800631)) (node (node (lf 855771900466610318) (lf 1026938371845161046) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 94905178124557991190806554) (lf 9371927891819419615318) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025179297) (lf 7969930273233320935450) (lf 123710025179297) (lf 123710025179297)) (lf 17249067249))) (node (node (node (lf 303109) (lf 3440955) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 8043744282121173909550) (lf 15637749925) (lf 15637749925)) (node (lf 7047028807) (lf 1022413882771505178) (lf 7047028807) (lf 7047028807)) (lf 1941675)) (node (node (lf 2214731789) (lf 3285391) (lf 2214731789) (lf 2214731789)) (node (lf 131403519221903) (lf 1135009369000935482) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 140749300523056) (lf 1728595) (lf 1728595)) (lf 9445818464107210014928)) (node (node (lf 1270064574753816586) (lf 1135009369739460666) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 34638441930791) (lf 963882476215369804) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510305357) (lf 7231916387398939181068) (lf 6510305357) (lf 6510305357)) (lf 16577798361)) (node (node (lf 15100813465) (lf 1135039055815114757) (lf 15100813465) (lf 15100813465)) (node (lf 16980091067) (lf 9298194964217533874272) (lf 16980091067) (lf 16980091067)) (node (lf 843875) (lf 8560081973902582349860) (lf 843875) (lf 843875)) (lf 3227913))) (node (node (node (lf 79791760605869320014184452) (lf 3260743) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 138550545711156) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 1022435873407041568) (lf 14698504387) (lf 14698504387)) (lf 8389501029)) (node (node (lf 7674638256168252850316) (lf 3375485) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11215841098488869093392) (lf 688206) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775720983) (lf 1022439173821022268) (lf 52232775720983) (lf 52232775720983)) (lf 111830139851395718072385586)) (node (node (lf 14698373275) (lf 15435874309) (lf 14698373275) (lf 14698373275)) (node (lf 9076653869361651925158) (lf 9298239989218691383372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909938767) (lf 7674638246268285353998) (lf 52232909938767) (lf 52232909938767)) (lf 2056315)) (node (node (lf 99517145063587) (lf 11543363628) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325103) (lf 1022425976460066828) (lf 12819325103) (lf 12819325103)) (node (lf 134705543946405) (lf 1153043561538371622) (lf 134705543946405) (lf 134705543946405)) (lf 3162391))) (node (node (node (lf 10403045515) (lf 3211609) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 123157516910646) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 1044959919126413348) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523751535)) (node (node (lf 10256632912558071889926) (lf 126452897726469) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1466419) (lf 17046683732) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 140754334285892) (lf 118211661586583) (lf 118211661586583)) (lf 9224480056518695862450)) (node (node (lf 10805764239) (lf 1135019265344110668) (lf 10805764239) (lf 10805764239)) (node (lf 12416639145) (lf 1144040757645852750) (lf 12416639145) (lf 12416639145)) (node (lf 17114587351) (lf 7969714098252183502870) (lf 17114587351) (lf 17114587351)) (lf 1153060609606910140)) (node (node (lf 88858040197222780681601030) (lf 1135001672419491884) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161600707) (lf 1022424877082640398) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 1153049059767681072) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178789)))) (node (node (node (node (lf 1138823) (lf 3326257) (lf 1138823) (lf 1138823)) (node (lf 3288670245) (lf 11677630510) (lf 3288670245) (lf 3288670245)) (node (lf 98531217785703672605851654) (lf 1022425977131155478) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461608) (lf 1153035867104346182) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9961448974183116652550) (lf 3359079) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34637770711055) (lf 12482887738) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553310987325458780586000) (lf 1022421580829409328) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 13577312605488242360368)) (node (node (lf 12416393367) (lf 12080701492) (lf 12416393367) (lf 12416393367)) (node (lf 12416622771) (lf 131956697071716) (lf 12416622771) (lf 12416622771)) (node (lf 6376087579) (lf 140752723886174) (lf 6376087579) (lf 6376087579)) (lf 2089207)) (node (node (lf 999903581619536014) (lf 1008926172358901850) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 9224227824150619963546) (lf 9298194958719975735382) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345441489) (lf 7969786161343779700768) (lf 141302345441489) (lf 141302345441489)) (lf 17249050849))) (node (node (node (lf 188423) (lf 3309887) (lf 188423) (lf 188423)) (node (lf 8560118009301034123428) (lf 100067638165556) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973352521) (lf 1022431474957811738) (lf 5973352521) (lf 5973352521)) (lf 1958059)) (node (node (lf 5436088337) (lf 3457393) (lf 5436088337) (lf 5436088337)) (node (lf 131403384938639) (lf 9298185936127558189114) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107586627) (lf 1022424879901212728) (lf 6107586627) (lf 6107586627)) (lf 9445818464106941382832)) (node (node (lf 1269899) (lf 1105998) (lf 1269899) (lf 1269899)) (node (lf 34638307581975) (lf 1080976068271833164) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389353549) (lf 1153029266142167052) (lf 8389353549) (lf 8389353549)) (lf 16443580633)) (node (node (lf 87650737709102135901454371) (lf 783720898799976492) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1135011022429913260) (lf 124805710831654) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892579) (lf 1153024869706203172) (lf 1892579) (lf 1892579)) (lf 3178765))) (node (node (node (lf 1253521) (lf 3440975) (lf 1253521) (lf 1253521)) (node (lf 6862972516324592599178) (lf 8265123228703135580212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5167996997) (lf 140754333990944) (lf 5167996997) (lf 5167996997)) (lf 7315497005)) (node (node (lf 1237139) (lf 3473789) (lf 1237139) (lf 1237139)) (node (lf 97318524526761) (lf 15301640270) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511432038939215151174) (lf 140754334220348) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2007251)) (node (node (lf 1269901) (lf 16912449541) (lf 1269901) (lf 1269901)) (node (lf 9076653868811560468630) (lf 981902372551442510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913153249393756520526) (lf 1153024868229808142) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 1007675)) (node (node (lf 125905692598437) (lf 123156845821996) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551833775) (lf 1044959917515800588) (lf 140200551833775) (lf 140200551833775)) (node (lf 9003074083391570215076) (lf 1153025970023153712) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293463))) (node (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 139650191573046) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027648652) (lf 1022418281623388198) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 7449927759)) (node (node (lf 10256777044238822162438) (lf 918828887084204037) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12282405043) (lf 126458199326806) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571270) (lf 1044959921408114758) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7852564565)) (node (node (lf 14966595727) (lf 123154362794062) (lf 14966595727) (lf 14966595727)) (node (lf 833265998702641304) (lf 1008926169741606996) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510338129) (lf 7969822184643240591382) (lf 6510338129) (lf 6510338129)) (lf 14093884496544902529086)) (node (node (lf 100617059377319) (lf 8265105209906579554348) (lf 100617059377319) (lf 100617059377319)) (node (lf 55531042054213) (lf 1022435872199081998) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498697) (lf 1153030368875036732) (lf 57731273498697) (lf 57731273498697)) (lf 3162407)))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1204363) (lf 1204363)) (node (lf 7046832169) (lf 125356003328046) (lf 7046832169) (lf 7046832169)) (node (lf 117661100425350) (lf 1022439171270885398) (lf 117661100425350) (lf 117661100425350)) (node (lf 909355) (lf 8191327260602071187536) (lf 909355) (lf 909355))) (node (node (lf 11745239183) (lf 3211625) (lf 11745239183) (lf 11745239183)) (node (lf 97318524510375) (lf 123157785346106) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085556881) (lf 936845486160740400) (lf 123709085556881) (lf 123709085556881)) (lf 132507191877809)) (node (node (lf 1777817) (lf 963870384875814966) (lf 1777817) (lf 1777817)) (node (lf 103916265447589) (lf 138553901154406) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825607806998102042) (lf 5903597691702104670220) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17114783975)) (node (node (lf 1297089471455625232) (lf 1135026961925505114) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 33539064504365) (lf 8486511200076538052698) (lf 33539064504365) (lf 33539064504365)) (node (lf 1153045214564909264) (lf 7674692299359418548256) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3195139))) (node (node (node (lf 1237127) (lf 3195205) (lf 1237127) (lf 1237127)) (node (lf 3959808043) (lf 12080234548) (lf 3959808043) (lf 3959808043)) (node (lf 5302231115) (lf 1022413883174158368) (lf 5302231115) (lf 5302231115)) (lf 2056363)) (node (node (lf 11879456911) (lf 3391859) (lf 11879456911) (lf 11879456911)) (node (lf 8781442908838841073806) (lf 117661435084876) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 1130525564609478712) (lf 14430134419) (lf 14430134419)) (lf 958547)) (node (node (lf 14698111123) (lf 14362402902) (lf 14698111123) (lf 14698111123)) (node (lf 105015777091751) (lf 8412697194487219961932) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389304397) (lf 1153006176531857422) (lf 8389304397) (lf 8389304397)) (lf 17248755897)) (node (node (lf 12013854883) (lf 9297942734051098345516) (lf 12013854883) (lf 12013854883)) (node (lf 69823216705583) (lf 1022405085738827788) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 8560081975002093977638) (lf 57731139018789) (lf 57731139018789)) (lf 3293453))) (node (node (node (lf 1138699) (lf 3244369) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 9371981916323250487348) (lf 26941055082509) (lf 26941055082509)) (node (lf 7315529805) (lf 1022420480512458788) (lf 7315529805) (lf 7315529805)) (lf 16175177901)) (node (node (lf 10403111059) (lf 3408255) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849681) (lf 17046683726) (lf 132503030849681) (lf 132503030849681)) (node (lf 119311441748119) (lf 140752723623998) (lf 119311441748119) (lf 119311441748119)) (lf 2023635)) (node (node (lf 1548449) (lf 17046683655) (lf 1548449) (lf 1548449)) (node (lf 11511025036863824265240) (lf 1008926169741606990) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140202833862875) (lf 8191291195521168441358) (lf 140202833862875) (lf 140202833862875)) (lf 2056379)) (node (node (lf 1026915284316102818) (lf 138550008840236) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1597507) (lf 1130485979371716622) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 8191246178216592326704) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244315))) (node (node (node (lf 9887797121270128132100) (lf 3244383) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103915460010125) (lf 9298077847537477845046) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784527) (lf 1130507971215212582) (lf 52232238784527) (lf 52232238784527)) (lf 7449731119)) (node (node (lf 118209782145171) (lf 1080958476085460997) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550856883) (lf 123159932829786) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061472918) (lf 999913473130086480) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2007269)) (node (node (lf 14966546583) (lf 139647037456462) (lf 14966546583) (lf 14966546583)) (node (lf 33539064487963) (lf 1144034160575987796) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332689952801) (lf 1153030366324899862) (lf 53332689952801) (lf 53332689952801)) (lf 141304358887615)) (node (node (lf 127005875298467) (lf 8486511174787770613804) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926681115941660810297348) (lf 140752723230734) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282128667113555558440) (lf 1153043563014766652) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309863))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 155653) (lf 155653)) (node (lf 8486322024707362447494) (lf 9372080991117006307372) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 125358017388738) (lf 1022408384944848918) (lf 125358017388738) (lf 125358017388738)) (node (lf 128108608659625) (lf 1153049060707205182) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13758472331) (lf 3514795) (lf 13758472331) (lf 13758472331)) (node (lf 8707709976289488486540) (lf 9298140897932261146678) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 1022435873809694758) (lf 1712209) (lf 1712209)) (lf 16040911023)) (node (node (lf 3825410071) (lf 95666571952174) (lf 3825410071) (lf 3825410071)) (node (lf 1482805) (lf 139652607492186) (lf 1482805) (lf 1482805)) (node (lf 12691792317210438467608) (lf 140751448006736) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2023543)) (node (node (lf 14966513807) (lf 131950455947348) (lf 14966513807) (lf 14966513807)) (node (lf 94905178124558541550665770) (lf 8265123247394833252438) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12986944728738332016672) (lf 1153024869035114522) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 9408965512754617893054))) (node (node (node (lf 1597603) (lf 3309881) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 9298077843139431333934) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 1022405086678351898) (lf 4899528773) (lf 4899528773)) (node (lf 1941731) (lf 1153049062854688862) (lf 1941731) (lf 1941731))) (node (node (lf 2214731791) (lf 3441003) (lf 2214731791) (lf 2214731791)) (node (lf 131403519221927) (lf 139650460008506) (lf 131403519221927) (lf 131403519221927)) (node (lf 131955422757008) (lf 1044959919931719728) (lf 131955422757008) (lf 131955422757008)) (lf 141303419314353)) (node (node (lf 50031738707987) (lf 1144014369970962486) (lf 50031738707987) (lf 50031738707987)) (node (lf 16443154597) (lf 981896874993238092) (lf 16443154597) (lf 16443154597)) (node (lf 1126020317460381850) (lf 7231844329804901122060) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 16577650871)) (node (node (lf 1319065) (lf 1035953267681312868) (lf 1319065) (lf 1319065)) (node (lf 139100906021045) (lf 9371981937213971415130) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214162190496) (lf 1153040262600785952) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3383707))) (node (node (node (lf 335889) (lf 3162439) (lf 335889) (lf 335889)) (node (lf 12550774955) (lf 125356405981236) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 1022424878290599968) (lf 13758980291) (lf 13758980291)) (lf 8389533805)) (node (node (lf 11879587985) (lf 3449251) (lf 11879587985) (lf 11879587985)) (node (lf 62125695688749) (lf 131955086458956) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308436063486623812) (lf 1130512370738184252) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 974899)) (node (node (lf 14698111123) (lf 15033491552) (lf 14698111123) (lf 14698111123)) (node (lf 135802505322647) (lf 8412724216084984234060) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690001999) (lf 8191102044336818536462) (lf 53332690001999) (lf 53332690001999)) (lf 1108019664322756792)) (node (node (lf 88253503491431971867082756) (lf 102266124582956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911309487) (lf 1022420478901846028) (lf 105015911309487) (lf 105015911309487)) (node (lf 107598678076771388835266596) (lf 1153030367398641702) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260687))) (node (node (node (lf 10403029131) (lf 3424599) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 12214501430) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 1022431475628900388) (lf 114912724033677) (lf 114912724033677)) (lf 16980484269)) (node (node (lf 1482905) (lf 98965106622469) (lf 1482905) (lf 1482905)) (node (lf 1080961229026328720) (lf 15435874388) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441649815) (lf 1022439174357893188) (lf 119311441649815) (lf 119311441649815)) (lf 1859795)) (node (node (lf 10805797007) (lf 981896878013235276) (lf 10805797007) (lf 10805797007)) (node (lf 101717107974313) (lf 1135030259721961550) (lf 101717107974313) (lf 101717107974313)) (node (lf 140202699612375) (lf 1153043559927758862) (lf 140202699612375) (lf 140202699612375)) (lf 1153060609606975724)) (node (node (lf 30239724216359) (lf 9298077842039919706156) (lf 30239724216359) (lf 30239724216359)) (node (lf 13624713411) (lf 1022413881966198798) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394310) (lf 8191327243009885143088) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277089)))) (node (node (node (node (lf 548875) (lf 3244337) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 102266258800686) (lf 3288670247) (lf 3288670247)) (node (lf 56630687899719) (lf 1022418280549646358) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175145189) (lf 1153035866970128452) (lf 16175145189) (lf 16175145189))) (node (node (lf 13758734477) (lf 3457381) (lf 13758734477) (lf 13758734477)) (node (lf 34637904994343) (lf 9298194941127789690934) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192783) (lf 140754334040102) (lf 62128917192783) (lf 62128917192783)) (lf 13577312605488510992464)) (node (node (lf 5973155865) (lf 1135002772669693998) (lf 5973155865) (lf 5973155865)) (node (lf 11363716799950966136882) (lf 138553498501216) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101272217) (lf 140752723837016) (lf 15101272217) (lf 15101272217)) (lf 7986798679)) (node (node (lf 999887088542466190) (lf 1080981567373705302) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 103916399583387) (lf 9298167937122211463254) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345490641) (lf 8191291202118238208026) (lf 141302345490641) (lf 141302345490641)) (lf 17249067233))) (node (node (node (lf 565253) (lf 3473723) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 8265123225404600696878) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 1022420479841370138) (lf 5436416069) (lf 5436416069)) (lf 1958115)) (node (node (lf 3288473613) (lf 3375473) (lf 3288473613) (lf 3288473613)) (node (lf 96218744414351) (lf 8043744288718243676218) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 140754334122032) (lf 5839167571) (lf 5839167571)) (lf 9445818464107210014896)) (node (node (lf 1270064576834265106) (lf 13690830853) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 34638441930775) (lf 981896874993287244) (lf 34638441930775) (lf 34638441930775)) (node (lf 8389402715) (lf 7674638245168773726220) (lf 8389402715) (lf 8389402715)) (lf 16577667257)) (node (node (lf 15100813457) (lf 1135039056553410672) (lf 15100813457) (lf 15100813457)) (node (lf 12685058221) (lf 9372081019704308629600) (lf 12685058221) (lf 12685058221)) (node (lf 811075) (lf 1153018272636338212) (lf 811075) (lf 811075)) (lf 3260681))) (node (node (node (lf 1187975) (lf 3293511) (lf 1187975) (lf 1187975)) (node (lf 11745452171) (lf 139650057355316) (lf 11745452171) (lf 11745452171)) (node (lf 14698504331) (lf 1022439171941974048) (lf 14698504331) (lf 14698504331)) (lf 7315693645)) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126824) (lf 14362001486) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 48934106488855) (lf 1044959920737026108) (lf 48934106488855) (lf 48934106488855)) (lf 2023669)) (node (node (lf 1319067) (lf 15436144742) (lf 1319067) (lf 1319067)) (node (lf 9076653869361651925142) (lf 9372081008709192351820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451415) (lf 8191147080333092323342) (lf 69825364451415) (lf 69825364451415)) (lf 1024123)) (node (node (lf 99517413499043) (lf 11543412780) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551866543) (lf 1022431474018287628) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229124) (lf 8560118009296671146032) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211543))) (node (node (node (lf 11476787339) (lf 3227993) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 125356540198966) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 140752723410980) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584211023)) (node (node (lf 10256777027746147745798) (lf 11543085061) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3691421747) (lf 119861129461846) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 1022431477910601798) (lf 122609976533143) (lf 122609976533143)) (lf 8389566565)) (node (node (lf 12819112087) (lf 9060384846) (lf 12819112087) (lf 12819112087)) (node (lf 12416639129) (lf 1144052852273938510) (lf 12416639129) (lf 12416639129)) (node (lf 1144037465621479638) (lf 6789194535126662774806) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 1139548161054703804)) (node (node (lf 88859811084653856798556166) (lf 981879282807242796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8338874188302428700867) (lf 1022425976594284558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 1153024871048380472) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 117659421818926) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 1130512368188047382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 8191327255104513048646) (lf 909421) (lf 909421))) (node (node (lf 9961593089371192508422) (lf 3408231) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 91277957943850287122169894) (lf 12482936890) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553901350691461298454544) (lf 1022424879364341808) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 13577312604388730732592)) (node (node (lf 14563877015) (lf 1144013269854748677) (lf 14563877015) (lf 14563877015)) (node (lf 103915996995749) (lf 138553766936676) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107586587) (lf 140754334498910) (lf 6107586587) (lf 6107586587)) (lf 2023655)) (node (node (lf 999903581216882830) (lf 1026940570868416602) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 9224218816401005428890) (lf 9371981935014948159574) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709622460577) (lf 8191147090228696973344) (lf 123709622460577) (lf 123709622460577)) (lf 17248952545))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 102266661453876) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 140754333941786) (lf 7047094345) (lf 7047094345)) (lf 1859787)) (node (node (lf 5436219409) (lf 3482023) (lf 5436219409) (lf 5436219409)) (node (lf 131404458745999) (lf 9372080998813587701818) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107586579) (lf 1022425979412856888) (lf 6107586579) (lf 6107586579)) (lf 9445818463007429755056)) (node (node (lf 1532059) (lf 688133) (lf 1532059) (lf 1532059)) (node (lf 93696104730989123407855654) (lf 1135019264605585484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510256205) (lf 1153035863212032012) (lf 6510256205) (lf 6510256205)) (lf 16443449529)) (node (node (lf 11208532131) (lf 7895990184446622285868) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 1022395190134030348) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 1153030367264423972) (lf 1859779) (lf 1859779)) (lf 3195149))) (node (node (node (lf 1384593) (lf 3457359) (lf 1384593) (lf 1384593)) (node (lf 1417261) (lf 8486529193584326639668) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1022408385884373028) (lf 42336231399437) (lf 42336231399437)) (lf 16175177957)) (node (node (lf 1269907) (lf 3539325) (lf 1269907) (lf 1269907)) (node (lf 97318524526737) (lf 15435874382) (lf 97318524526737) (lf 97318524526737)) (node (lf 103367511432038939215151126) (lf 1022424880303865918) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007219)) (node (node (lf 1548443) (lf 16912449543) (lf 1548443) (lf 1548443)) (node (lf 1515577) (lf 1026938369496236110) (lf 1515577) (lf 1515577)) (node (lf 12913288357932669026382) (lf 1153025967741452302) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 2072827)) (node (node (lf 125906229469349) (lf 125355869110316) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325175) (lf 140752723214348) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 7674728336952530599984) (lf 1892455) (lf 1892455)) (lf 3326231))) (node (node (node (lf 9887652990688889487364) (lf 3391835) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915728511117) (lf 8043699250522946633782) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523139599) (lf 1022420480646676518) (lf 44535523139599) (lf 44535523139599)) (lf 7449927727)) (node (node (lf 12282175639) (lf 963864884028997637) (lf 12282175639) (lf 12282175639)) (node (lf 12550840499) (lf 131955757547606) (lf 12550840499) (lf 12550840499)) (node (lf 8191327264458147414166) (lf 140752723689542) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7852564533)) (node (node (lf 14966841505) (lf 125353386082382) (lf 14966841505) (lf 14966841505)) (node (lf 1531963) (lf 1026940568519524436) (lf 1531963) (lf 1531963)) (node (lf 6510338081) (lf 8560117995003019984918) (lf 6510338081) (lf 6510338081)) (lf 14093884496544902398014)) (node (node (lf 127005338443943) (lf 9298122878036193493036) (lf 127005338443943) (lf 127005338443943)) (node (lf 55531042086981) (lf 1022439170734014478) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498665) (lf 7969930291925018607676) (lf 57731273498665) (lf 57731273498665)) (lf 3211559)))) (node (node (node (node (lf 1335435) (lf 3473719) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 131953073193006) (lf 7046897705) (lf 7046897705)) (node (lf 126457193447558) (lf 1130525562327777302) (lf 126457193447558) (lf 126457193447558)) (node (lf 811051) (lf 1153040265822011472) (lf 811051) (lf 811051))) (node (node (lf 11745222795) (lf 3309929) (lf 11745222795) (lf 11745222795)) (node (lf 105015240155307) (lf 125356808634426) (lf 105015240155307) (lf 105015240155307)) (node (lf 132505178579089) (lf 1022431476434206768) (lf 132505178579089) (lf 132505178579089)) (lf 132507057856721)) (node (node (lf 12416458905) (lf 981884783385329718) (lf 12416458905) (lf 12416458905)) (node (lf 12685090997) (lf 139653412798566) (lf 12685090997) (lf 12685090997)) (node (lf 122610245066907) (lf 6493893502061884063756) (lf 122610245066907) (lf 122610245066907)) (lf 17114783959)) (node (node (lf 158336117121048) (lf 1026943869403299936) (lf 158336117121048) (lf 158336117121048)) (node (lf 68723570860085) (lf 9298167939321234718810) (lf 68723570860085) (lf 68723570860085)) (node (lf 1013431976446263456) (lf 7969840204539308245024) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3260675))) (node (node (node (lf 1368199) (lf 3227973) (lf 1368199) (lf 1368199)) (node (lf 3959775267) (lf 12080283700) (lf 3959775267) (lf 3959775267)) (node (lf 6107537483) (lf 1022418281220735008) (lf 6107537483) (lf 6107537483)) (lf 1663147)) (node (node (lf 14026940559) (lf 3424627) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959783715651726) (lf 119860458373196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569923) (lf 1044959920468590648) (lf 14698569923) (lf 14698569923)) (lf 958515)) (node (node (lf 12550627467) (lf 14630469637) (lf 12550627467) (lf 12550627467)) (node (lf 105015777091735) (lf 8486484170782192386124) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 6493974567954688507918) (lf 1826911) (lf 1826911)) (lf 15638143161)) (node (node (lf 8338730055520019054755) (lf 98967589650476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216672815) (lf 1022407284762116108) (lf 69823216672815) (lf 69823216672815)) (node (lf 64328745918533) (lf 1153018272770555942) (lf 64328745918533) (lf 64328745918533)) (lf 3326221))) (node (node (node (lf 1006739467) (lf 3260753) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350157) (lf 102266795671606) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436448781) (lf 1130506871569350692) (lf 5436448781) (lf 5436448781)) (lf 16980484325)) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833321) (lf 14362001492) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881991) (lf 140754334236734) (lf 122610110881991) (lf 122610110881991)) (lf 2023603)) (node (node (lf 12684894349) (lf 17046757502) (lf 12684894349) (lf 12684894349)) (node (lf 1405154423445291048) (lf 1035947767908483150) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15101321435) (lf 1153035863346249742) (lf 15101321435) (lf 15101321435)) (lf 2072701)) (node (node (lf 1026919682362613922) (lf 139649520484396) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 4765294659) (lf 1022405085873045518) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 1153030368069730352) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277083))) (node (node (node (lf 9887797121270329483268) (lf 3277151) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 130303739076749) (lf 1035927976699134006) (lf 130303739076749) (lf 130303739076749)) (node (lf 43435743043599) (lf 1022424878693253158) (lf 43435743043599) (lf 43435743043599)) (lf 16175194343)) (node (node (lf 14429905047) (lf 1144008871808172037) (lf 14429905047) (lf 14429905047)) (node (lf 12282388643) (lf 125358956118106) (lf 12282388643) (lf 12282388643)) (node (lf 9076798001593970114710) (lf 1022439175163199568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007221)) (node (node (lf 12819062927) (lf 117656804573268) (lf 12819062927) (lf 12819062927)) (node (lf 33539064422427) (lf 1026943867054456916) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510288977) (lf 8191291199919214952470) (lf 6510288977) (lf 6510288977)) (lf 141304358756543)) (node (node (lf 127005875364007) (lf 8855446056262632734764) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840311491) (lf 140754333843470) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282160193960348811304) (lf 1153049060572987452) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375405))))) (node (node (node (node (node (lf 548871) (lf 3457327) (lf 548871) (lf 548871)) (node (lf 8486322024707295297670) (lf 98967723868206) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15302492357) (lf 1130494776001740822) (lf 15302492357) (lf 15302492357)) (node (lf 16175145191) (lf 7674737355146901635140) (lf 16175145191) (lf 16175145191))) (node (node (lf 11611021453) (lf 3375461) (lf 11611021453) (lf 11611021453)) (node (lf 8707709974640019669132) (lf 9298167919530025418806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523156041) (lf 1130525563401519142) (lf 44535523156041) (lf 44535523156041)) (lf 17114718383)) (node (node (lf 5972893719) (lf 963865986829303854) (lf 5972893719) (lf 5972893719)) (node (lf 33538930286629) (lf 125359358771296) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691792317210304249880) (lf 140754334384208) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 8523800679)) (node (node (lf 14966841495) (lf 138547525812308) (lf 14966841495) (lf 14966841495)) (node (lf 94905178124558541550665754) (lf 8412697199984778100822) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025179345) (lf 7674701303260138422298) (lf 123710025179345) (lf 123710025179345)) (lf 17249067261))) (node (node (node (lf 873787397950750854) (lf 3359035) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 11879653541) (lf 1035923578652573742) (lf 11879653541) (lf 11879653541)) (node (lf 5436416071) (lf 1022407285701640218) (lf 5436416071) (lf 5436416071)) (lf 2056429)) (node (node (lf 3288473615) (lf 3457387) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155279) (lf 9298077849736501100602) (lf 105015240155279) (lf 105015240155279)) (node (lf 131956429430928) (lf 140749300326448) (lf 131956429430928) (lf 131956429430928)) (lf 132506789224625)) (node (node (lf 50031738707979) (lf 12482723845) (lf 50031738707979) (lf 50031738707979)) (node (lf 9002857885867424759972) (lf 1026932871938031692) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956382669815962) (lf 7674566187574735667212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249001689)) (node (node (lf 1319057) (lf 1135033558995271782) (lf 1319057) (lf 1319057)) (node (lf 12685107373) (lf 9372081016405773746266) (lf 12685107373) (lf 12685107373)) (node (lf 1859683) (lf 1153043561135718432) (lf 1859683) (lf 1859683)) (lf 3178761))) (node (node (node (lf 598033) (lf 3211591) (lf 598033) (lf 598033)) (node (lf 11611234443) (lf 126455917625396) (lf 11611234443) (lf 11611234443)) (node (lf 14698520779) (lf 1022425977802244128) (lf 14698520779) (lf 14698520779)) (lf 7584194637)) (node (node (lf 14027071633) (lf 3187075) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672361) (lf 138552156323916) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 1022431477239513148) (lf 1761367) (lf 1761367)) (lf 811059)) (node (node (lf 12550627467) (lf 15301640197) (lf 12550627467) (lf 12550627467)) (node (lf 135801968320663) (lf 9371954907919625748556) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701911) (lf 1153012773601722382) (lf 69825498701911) (lf 69825498701911)) (lf 1153056760108089528)) (node (node (lf 88255274378863047984037892) (lf 837764094328520748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325111) (lf 1022421578413490188) (lf 12819325111) (lf 12819325111)) (node (lf 134705812644005) (lf 8191291208715307974694) (lf 134705812644005) (lf 134705812644005)) (lf 3293455))) (node (node (node (lf 11476770955) (lf 3473751) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 117659958689846) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 1022435873675477028) (lf 130306155323533) (lf 130306155323533)) (lf 15906480301)) (node (node (lf 12080840850) (lf 100064618266629) (lf 12080840850) (lf 12080840850)) (node (lf 1080961229026295952) (lf 16107044948) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804250415255) (lf 1044959921273897028) (lf 135804250415255) (lf 135804250415255)) (lf 1859763)) (node (node (lf 12819112091) (lf 1008918475777507404) (lf 12819112091) (lf 12819112091)) (node (lf 101717107974297) (lf 1144037459110920270) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967070935) (lf 1153049057485979662) (lf 14967070935) (lf 14967070935)) (lf 9445872513900345131196)) (node (node (lf 30239724199971) (lf 1008900880974069804) (lf 30239724199971) (lf 30239724199971)) (node (lf 14161584323) (lf 1022418280012775438) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394278) (lf 1153040263674527792) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326241)))) (node (node (node (node (lf 286739) (lf 3260721) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 112161863598126) (lf 3825541159) (lf 3825541159)) (node (lf 56630687948871) (lf 1022420479572934678) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241449) (lf 8191291226307494019142) (lf 15638241449) (lf 15638241449))) (node (node (lf 918828891648401546) (lf 3506533) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941189316623) (lf 9372080996614564446262) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412305) (lf 1022418282294476848) (lf 53331750412305) (lf 53331750412305)) (lf 13577312605488510992432)) (node (node (lf 1253527) (lf 1144009971924451374) (lf 1253527) (lf 1253527)) (node (lf 11363716799950764785700) (lf 139653010145376) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 123159866687640) (lf 140754334449752) (lf 123159866687640) (lf 123159866687640)) (lf 7986798647)) (node (node (lf 999903581619568790) (lf 1135024762902249558) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 9224227824150620029098) (lf 9371954913417183887446) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025113761) (lf 1153035864151556122) (lf 123710025113761) (lf 123710025113761)) (lf 141304358904033))) (node (node (node (lf 1105927) (lf 3522875) (lf 1105927) (lf 1105927)) (node (lf 15637815465) (lf 9298140893534214635566) (lf 15637815465) (lf 15637815465)) (node (lf 5973286981) (lf 1022424877887946778) (lf 5973286981) (lf 5973286981)) (lf 2056431)) (node (node (lf 5435957261) (lf 3408241) (lf 5435957261) (lf 5435957261)) (node (lf 105015105904783) (lf 8265123232001670463546) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107603027) (lf 1022420481854636088) (lf 6107603027) (lf 6107603027)) (lf 8892402629997261095088)) (node (node (lf 1270064576834265098) (lf 13691314252) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 31339772698647) (lf 1008918473160163404) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107603021) (lf 1153018271025725452) (lf 6107603021) (lf 6107603021)) (lf 17248985305)) (node (node (lf 15100813465) (lf 1144052852877934716) (lf 15100813465) (lf 15100813465)) (node (lf 16980091061) (lf 9298194966416557129828) (lf 16980091061) (lf 16980091061)) (node (lf 811043) (lf 8560118002699601379364) (lf 811043) (lf 811043)) (lf 3293449))) (node (node (node (lf 1253511) (lf 3342663) (lf 1253511) (lf 1253511)) (node (lf 12550758563) (lf 918833285667848244) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 1044959918857977888) (lf 1679437) (lf 1679437)) (lf 7315693613)) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795094032) (lf 14630469710) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232641470535) (lf 1130531062436134972) (lf 52232641470535) (lf 52232641470535)) (lf 2056437)) (node (node (lf 10805797005) (lf 16107044869) (lf 10805797005) (lf 10805797005)) (node (lf 9076626847213796245654) (lf 138546787287118) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451407) (lf 1153018271159943182) (lf 69825364451407) (lf 69825364451407)) (lf 1040507)) (node (node (lf 125906229436579) (lf 117659287601196) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325179) (lf 1022435872064864268) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229092) (lf 1153022671488221232) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227927))) (node (node (node (lf 13624270987) (lf 3277145) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511141) (lf 131953610063926) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062963875027697804) (lf 140754334023716) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 7584210991)) (node (node (lf 84023517546404981246148614) (lf 11543085063) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959857203) (lf 123159664394326) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068439) (lf 1022435875957178438) (lf 135804653068439) (lf 135804653068439)) (lf 8389566549)) (node (node (lf 14966595735) (lf 117656804573262) (lf 14966595735) (lf 14966595735)) (node (lf 12416622761) (lf 981902372551442516) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 1153018271696814102) (lf 1843297) (lf 1843297)) (lf 2089087)) (node (node (lf 88859811120682653817520134) (lf 1008900880974118956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 1130512367651176462) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1153025970828460092) (lf 1908841) (lf 1908841)) (lf 3227941)))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 1335431) (lf 1335431)) (node (lf 7046766629) (lf 119858445107246) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821735768226848774) (lf 1022431474689376278) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892971) (lf 8560289158177139441734) (lf 892971) (lf 892971))) (node (node (lf 9961593105863934074886) (lf 3424615) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 91277957943850287122169870) (lf 117660227125306) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901350691461164236816) (lf 1022425978875985968) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 132507192074449)) (node (node (lf 1319065) (lf 12214919222) (lf 1319065) (lf 1319065)) (node (lf 12685058227) (lf 139653278580836) (lf 12685058227) (lf 12685058227)) (node (lf 6107521051) (lf 140753059471464) (lf 6107521051) (lf 6107521051)) (lf 2023639)) (node (node (lf 1318945) (lf 1035947770123173978) (lf 1318945) (lf 1318945)) (node (lf 9224227823600260169882) (lf 9372081014206750490710) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345441441) (lf 1153018272367902752) (lf 141302345441441) (lf 141302345441441)) (lf 1157564759124345056))) (node (node (node (lf 581639) (lf 3547567) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 837768492375031860) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 1022407286104293408) (lf 7047159881) (lf 7047159881)) (lf 1859755)) (node (node (lf 9731956877) (lf 3539313) (lf 9731956877) (lf 9731956877)) (node (lf 7010555477762724118670) (lf 13690847308) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698602707) (lf 1130512370469748792) (lf 14698602707) (lf 14698602707)) (lf 974965)) (node (node (lf 1794203) (lf 1106004) (lf 1794203) (lf 1794203)) (node (lf 93696104730988573316399126) (lf 8486466156383682871372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389402709) (lf 8191029986742780477454) (lf 8389402709) (lf 8389402709)) (lf 17248887001)) (node (node (lf 11476967587) (lf 8486285994806401679404) (lf 11476967587) (lf 11476967587)) (node (lf 34638576148527) (lf 1022399588180606988) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859747) (lf 1153035864822644772) (lf 1859747) (lf 1859747)) (lf 3244301))) (node (node (node (lf 1384601) (lf 3178833) (lf 1384601) (lf 1384601)) (node (lf 33538393350187) (lf 8855464075059188760628) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436448837) (lf 1022413883442593828) (lf 5436448837) (lf 5436448837)) (lf 16980517101)) (node (node (lf 1466515) (lf 3359103) (lf 1466515) (lf 1466515)) (node (lf 132503030849709) (lf 16107044942) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038389123694614) (lf 1022431477373730878) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2056439)) (node (node (lf 12684845197) (lf 16912539772) (lf 12684845197) (lf 12684845197)) (node (lf 31339772813353) (lf 1135024762163740750) (lf 31339772813353) (lf 31339772813353)) (node (lf 12913288357932668993614) (lf 1153029266276384782) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 2089211)) (node (node (lf 125906229502117) (lf 126455380754476) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 140754333827084) (lf 17114325167) (lf 17114325167)) (node (lf 57731273252903) (lf 1153029268558086192) (lf 57731273252903) (lf 57731273252903)) (lf 3162395))) (node (node (node (lf 9887797105876965343236) (lf 3473755) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304812916909) (lf 8412634131997808754742) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232238784583) (lf 1130506871703568422) (lf 52232238784583) (lf 52232238784583)) (lf 8523735119)) (node (node (lf 14429659287) (lf 981879282806915077) (lf 14429659287) (lf 14429659287)) (node (lf 12148170915) (lf 138552827412566) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571222) (lf 140754334302278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7852433461)) (node (node (lf 10403111055) (lf 126452897726542) (lf 10403111055) (lf 10403111055)) (node (lf 34638710399019) (lf 1035947767908483156) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332690018385) (lf 1153024868766679062) (lf 53332690018385) (lf 53332690018385)) (lf 14093884496544365527102)) (node (node (lf 100617059360931) (lf 8265123224305089069100) (lf 100617059360931) (lf 100617059360931)) (node (lf 97926090784102505085681668) (lf 1130525561790906382) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454227497) (lf 1153035866433257532) (lf 62129454227497) (lf 62129454227497)) (lf 3227943)))) (node (node (node (node (lf 1597579) (lf 3178809) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 138550143057966) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575395639430) (lf 1044959918186889238) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 614443) (lf 8560289163674697580624) (lf 614443) (lf 614443))) (node (node (lf 783705509597364358) (lf 3342697) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524510351) (lf 126456320278586) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353681) (lf 1022435874480783408) (lf 132506252353681) (lf 132506252353681)) (lf 141303419347153)) (node (node (lf 14563942553) (lf 1008906381149601846) (lf 14563942553) (lf 14563942553)) (node (lf 12416622757) (lf 138554572243056) (lf 12416622757) (lf 12416622757)) (node (lf 1126021967331868874) (lf 7674485122781442850828) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 17114783927)) (node (node (lf 158336117121040) (lf 1035951068658057312) (lf 158336117121040) (lf 158336117121040)) (node (lf 68723570860077) (lf 9371954915616207143002) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564909216) (lf 1153024869437767712) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3293443))) (node (node (node (lf 1630343) (lf 3260741) (lf 1630343) (lf 1630343)) (node (lf 3959775243) (lf 117659824472116) (lf 3959775243) (lf 3959775243)) (node (lf 6107553867) (lf 1022420480244023328) (lf 6107553867) (lf 6107553867)) (lf 9224444023323630321834)) (node (node (lf 10805715085) (lf 3473779) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715618958) (lf 123158993305676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 140754334187576) (lf 14698569875) (lf 14698569875)) (lf 1007735)) (node (node (lf 14698111115) (lf 14630838362) (lf 14698111115) (lf 14698111115)) (node (lf 101717107859607) (lf 8855419052257054507084) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034775) (lf 7674566188674247294990) (lf 53332690034775) (lf 53332690034775)) (lf 1153056760913527000)) (node (node (lf 1351717) (lf 810742496564248620) (lf 1351717) (lf 1351717)) (node (lf 1432179320012849198) (lf 1022408384273760268) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 107598678076773038304280644) (lf 8560118003799113007142) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162383))) (node (node (node (lf 1812045835) (lf 3342673) (lf 1812045835) (lf 1812045835)) (node (lf 33538124849165) (lf 7896044233139708969014) (lf 33538124849165) (lf 33538124849165)) (node (lf 5167947789) (lf 1022421580024102948) (lf 5167947789) (lf 5167947789)) (lf 15906676941)) (node (node (lf 14161207443) (lf 3473791) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 14630469716) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653084887) (lf 1022425980218163268) (lf 135804653084887) (lf 135804653084887)) (lf 2056419)) (node (node (lf 1548429) (lf 112159246368844) (lf 1548429) (lf 1548429)) (node (lf 11511025036863824265240) (lf 1135026961187029070) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140202833862871) (lf 8191327224318187470862) (lf 140202833862871) (lf 140202833862871)) (lf 14020088513050675347516)) (node (node (lf 1026919682631049378) (lf 918828887218683948) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5570601027) (lf 1022407284896333838) (lf 5570601027) (lf 5570601027)) (node (lf 131407277777063) (lf 7969930285327948841008) (lf 131407277777063) (lf 131407277777063)) (lf 3178785))) (node (node (node (lf 9731940491) (lf 3318163) (lf 9731940491) (lf 9731940491)) (node (lf 6936768500368374268044) (lf 8265105215404137693238) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232104501263) (lf 1022425978204897318) (lf 52232104501263) (lf 52232104501263)) (lf 17114734831)) (node (node (lf 7896026202252887867526) (lf 810743599498428462) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388627) (lf 126458467762266) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 1044959922079203408) (lf 1777753) (lf 1777753)) (lf 16980549861)) (node (node (lf 14966546575) (lf 119855827861588) (lf 14966546575) (lf 14966546575)) (node (lf 34638576115739) (lf 1035951066443415636) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510288929) (lf 1153035863883120662) (lf 6510288929) (lf 6510288929)) (lf 9445881521099734106334)) (node (node (lf 6715398561535624495238) (lf 9298167914032467279916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13691822274) (lf 1022401787874983958) (lf 13691822274) (lf 13691822274)) (node (lf 13282160193960214593576) (lf 1153030369009254462) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3440941))))) (node (node (node (node (node (lf 155659) (lf 3178801) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 8855247898978539700270) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1022413882503069718) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 8560181070686570725444) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13758505101) (lf 3391845) (lf 13758505101) (lf 13758505101)) (node (lf 8707709976289488437388) (lf 9371954895824997842998) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412365) (lf 1044959919260631078) (lf 53331750412365) (lf 53331750412365)) (lf 1974385)) (node (node (lf 3825475609) (lf 1008901983103090734) (lf 3825475609) (lf 3825475609)) (node (lf 11363464596172608782372) (lf 126458870415456) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 15101272279) (lf 1022439175700070488) (lf 15101272279) (lf 15101272279)) (lf 8523800663)) (node (node (lf 14966841487) (lf 981902375571374166) (lf 14966841487) (lf 14966841487)) (node (lf 94905178115550791936065562) (lf 9298140915524447191126) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 141302345490649) (lf 8560145018799807512602) (lf 141302345490649) (lf 141302345490649)) (lf 141304359002337))) (node (node (node (lf 106501) (lf 3391803) (lf 106501) (lf 106501)) (node (lf 12416524453) (lf 1144009971320078382) (lf 12416524453) (lf 12416524453)) (node (lf 5973286983) (lf 1022408385213284378) (lf 5973286983) (lf 5973286983)) (lf 1941707)) (node (node (lf 5435957263) (lf 3539307) (lf 5435957263) (lf 5435957263)) (node (lf 131404458762415) (lf 1026922976333430842) (lf 131404458762415) (lf 131404458762415)) (node (lf 1080987069898653840) (lf 140752723509296) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 141303419117745)) (node (node (lf 1270046982567772170) (lf 12483354682) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1499191) (lf 1135019264605536332) (lf 1499191) (lf 1499191)) (node (lf 6510305365) (lf 1153011673955860492) (lf 6510305365) (lf 6510305365)) (lf 17249001657)) (node (node (lf 1843361) (lf 1144040758250029158) (lf 1843361) (lf 1843361)) (node (lf 139100906021037) (lf 8486529217773582450784) (lf 139100906021037) (lf 139100906021037)) (node (lf 827491) (lf 6789194542823244169252) (lf 827491) (lf 827491)) (lf 3211529))) (node (node (node (lf 598041) (lf 3227975) (lf 598041) (lf 598041)) (node (lf 11745452195) (lf 131953475846196) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 1022431475360464928) (lf 13758980235) (lf 13758980235)) (lf 7584194605)) (node (node (lf 14027202705) (lf 3219847) (lf 14027202705) (lf 14027202705)) (node (lf 62125695672337) (lf 139651667968076) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775721031) (lf 1022435875286089788) (lf 52232775721031) (lf 52232775721031)) (lf 679987)) (node (node (lf 14698111115) (lf 15301927012) (lf 14698111115) (lf 14698111115)) (node (lf 7010591510958326464662) (lf 9298194953222417596492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701903) (lf 7305703364793423233038) (lf 69825498701903) (lf 69825498701903)) (lf 1153055660596461752)) (node (node (lf 88255274414891845003001860) (lf 112161729380396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866551) (lf 1022424876948422668) (lf 140200551866551) (lf 140200551866551)) (node (lf 128108474179749) (lf 1153035864956862502) (lf 128108474179749) (lf 128108474179749)) (lf 3326223))) (node (node (node (lf 13624254603) (lf 3178841) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292645) (lf 119858981978166) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697860) (lf 1022439172210409508) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7584211047)) (node (node (lf 1237015) (lf 1105925) (lf 1237015) (lf 1237015)) (node (lf 1080961228892078224) (lf 16912449620) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609976631447) (lf 140752723673156) (lf 122609976631447) (lf 122609976631447)) (lf 1728691)) (node (node (lf 14966595739) (lf 1035940073541779532) (lf 14966595739) (lf 14966595739)) (node (lf 12416639157) (lf 1035953265466703950) (lf 12416639157) (lf 12416639157)) (node (lf 17114587355) (lf 6789122477532624715798) (lf 17114587355) (lf 17114587355)) (lf 1153060609606975676)) (node (node (lf 56628540203047) (lf 1080958476085739564) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729795) (lf 1022420479036063758) (lf 13624729795) (lf 13624729795)) (node (lf 8781695141208057757862) (lf 1153043562209460272) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 11677581358) (lf 7046766631) (lf 7046766631)) (node (lf 98530627489893313900199942) (lf 1022424877619511318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145129) (lf 8560226107782356140102) (lf 16175145129) (lf 16175145129))) (node (node (lf 1171471) (lf 3539301) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 112162668904506) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192781) (lf 1022420481317765168) (lf 62128917192781) (lf 62128917192781)) (lf 13577312605488510795824)) (node (node (lf 10805780631) (lf 12080021509) (lf 10805780631) (lf 10805780631)) (node (lf 11363716799950966136868) (lf 126459138850916) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1794139) (lf 1044959923018727518) (lf 1794139) (lf 1794139)) (lf 7986667575)) (node (node (lf 999903581619568782) (lf 1144031962157006934) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 9224227824150620029082) (lf 8486529212276024311894) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490593) (lf 7674638256163890004000) (lf 141302345490593) (lf 141302345490593)) (lf 17249050865))) (node (node (node (lf 122887) (lf 3162431) (lf 122887) (lf 122887)) (node (lf 15637881001) (lf 9298167915131978907694) (lf 15637881001) (lf 15637881001)) (node (lf 7047028805) (lf 1022425977399590938) (lf 7047028805) (lf 7047028805)) (lf 1958091)) (node (node (lf 3288604689) (lf 3441009) (lf 3288604689) (lf 3288604689)) (node (lf 105015105872015) (lf 9298140900131284402234) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107619411) (lf 1022421581366280248) (lf 6107619411) (lf 6107619411)) (lf 9445818464107209818288)) (node (node (lf 1269907) (lf 638981) (lf 1269907) (lf 1269907)) (node (lf 30239992635415) (lf 1026932871938080844) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389353557) (lf 1153024868095590412) (lf 8389353557) (lf 8389353557)) (lf 17248985273)) (node (node (lf 2617548835) (lf 95669054717996) (lf 2617548835) (lf 2617548835)) (node (lf 16980091053) (lf 9372081023002843512934) (lf 16980091053) (lf 16980091053)) (node (lf 1876195) (lf 7969840206738331500580) (lf 1876195) (lf 1876195)) (lf 3326217))) (node (node (node (lf 1384583) (lf 3490125) (lf 1384583) (lf 1384583)) (node (lf 12550758539) (lf 8043699249423435006004) (lf 12550758539) (lf 12550758539)) (node (lf 5436448843) (lf 140752723378208) (lf 5436448843) (lf 5436448843)) (lf 8389500973)) (node (node (lf 5570256915) (lf 3441021) (lf 5570256915) (lf 5570256915)) (node (lf 11216124826914660876304) (lf 15033172046) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232641372183) (lf 140752723607612) (lf 52232641372183) (lf 52232641372183)) (lf 2007267)) (node (node (lf 12684894363) (lf 16107233392) (lf 12684894363) (lf 12684894363)) (node (lf 9076653869361651826838) (lf 139646433132622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364418639) (lf 1153022669206519822) (lf 69825364418639) (lf 69825364418639)) (lf 1007707)) (node (node (lf 99517413531813) (lf 119858310889516) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 1022439170599796748) (lf 12819292335) (lf 12819292335)) (node (lf 9003056068993060733092) (lf 1153024870511509552) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277079))) (node (node (node (lf 7453250302387237781643) (lf 3342681) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 138550679928886) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 1022413883576811558) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8523735143)) (node (node (lf 10256777044238889312262) (lf 11543830572) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3959873587) (lf 125358687682646) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 1022439174492110918) (lf 135804116066455) (lf 135804116066455)) (lf 8389566517)) (node (node (lf 12819112079) (lf 119855827861582) (lf 12819112079) (lf 12819112079)) (node (lf 12416622745) (lf 1144031961552699476) (lf 12416622745) (lf 12416622745)) (node (lf 6510338137) (lf 7674674279463350894614) (lf 6510338137) (lf 6510338137)) (lf 14093884496544902529118)) (node (node (lf 88859811120685952419553286) (lf 1135001672419541036) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 55530505183301) (lf 1022431474152505358) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 1153029269363392572) (lf 62129454243941) (lf 62129454243941)) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3473717) (lf 1597575) (lf 1597575)) (node (lf 3825606697) (lf 123156980039726) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 1022435872735952918) (lf 127008023044291) (lf 127008023044291)) (node (lf 909411) (lf 1153043563685855302) (lf 909411) (lf 909411))) (node (node (lf 9961593105863866925062) (lf 3457383) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 91277957943849737030778894) (lf 119859250413626) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132506252353741) (lf 1130512369932877872) (lf 132506252353741) (lf 132506252353741)) (lf 141303419363537)) (node (node (lf 1515673) (lf 100064618463286) (lf 1515673) (lf 1515673)) (node (lf 12148170917) (lf 131956831289446) (lf 12148170917) (lf 12148170917)) (node (lf 52232909905995) (lf 140754334580840) (lf 52232909905995) (lf 52232909905995)) (lf 2023607)) (node (node (lf 158331889188880) (lf 1080983766396960858) (lf 158331889188880) (lf 158331889188880)) (node (lf 1548349) (lf 8412724223781565628506) (lf 1548349) (lf 1548349)) (node (lf 141302345375905) (lf 7969822190140798730272) (lf 141302345375905) (lf 141302345375905)) (lf 3162371))) (node (node (node (lf 1171591) (lf 3178821) (lf 1171591) (lf 1171591)) (node (lf 3959791659) (lf 112162266251316) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 1022408385615937568) (lf 1663051) (lf 1663051)) (lf 2056395)) (node (node (lf 10805715087) (lf 3359091) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715651750) (lf 13690896460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 1022431476971077688) (lf 14430134467) (lf 14430134467)) (lf 958563)) (node (node (lf 12550627475) (lf 14362001413) (lf 12550627475) (lf 12550627475)) (node (lf 101717107957927) (lf 8265123241897275113548) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402701) (lf 1153003977508569102) (lf 8389402701) (lf 8389402701)) (lf 17248886969)) (node (node (lf 11476983971) (lf 8855220876281263800364) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705591) (lf 1022401787203895308) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 6789194543922755797030) (lf 1876069) (lf 1876069)) (lf 3260685))) (node (node (node (lf 92369178460294) (lf 3211601) (lf 92369178460294) (lf 92369178460294)) (node (lf 33538393350181) (lf 9371972909123995729972) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 1022418281489170468) (lf 44535388872717) (lf 44535388872717)) (lf 16175177933)) (node (node (lf 1728659) (lf 3383707) (lf 1728659) (lf 1728659)) (node (lf 132503030849705) (lf 16912449614) (lf 132503030849705) (lf 132503030849705)) (node (lf 122610110882003) (lf 140750239850558) (lf 122610110882003) (lf 122610110882003)) (lf 2023651)) (node (node (lf 1319053) (lf 17046683653) (lf 1319053) (lf 1319053)) (node (lf 31339772813337) (lf 1144031961552699470) (lf 31339772813337) (lf 31339772813337)) (node (lf 123710025195735) (lf 1153030365788028942) (lf 123710025195735) (lf 123710025195735)) (lf 2056411)) (node (node (lf 810742502202319010) (lf 131952938975276) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1144019321196298414) (lf 1022399588314824718) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 108203214782563847118798918) (lf 7674737344151785357360) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195163))) (node (node (node (lf 81000834017446539126980612) (lf 3162463) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 8486421108292781178934) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523106831) (lf 1022421580158320678) (lf 44535523106831) (lf 44535523106831)) (lf 8523735087)) (node (node (lf 12282159251) (lf 1026915279751708677) (lf 12282159251) (lf 12282159251)) (node (lf 12148170899) (lf 139652339056726) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 1022435876628267088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2072821)) (node (node (lf 12819062935) (lf 138547525812302) (lf 12819062935) (lf 12819062935)) (node (lf 34638710399003) (lf 1135026961187029076) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690018337) (lf 8191246163922941165590) (lf 53332690018337) (lf 53332690018337)) (lf 115457101795695841518534718)) (node (node (lf 127005338427555) (lf 9298140892434703007788) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926681079912863791333380) (lf 1044959917650018318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807456308923179341512744) (lf 1153040264479834172) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260711)))) (node (node (node (node (lf 1335443) (lf 3227961) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 139649654702126) (lf 11879653543) (lf 11879653543)) (node (lf 126458200121478) (lf 140752723296278) (lf 126458200121478) (lf 126458200121478)) (node (lf 109412288176133264657432618) (lf 1153043564356943952) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1187857) (lf 3359083) (lf 1187857) (lf 1187857)) (node (lf 105015240155303) (lf 131953878499386) (lf 105015240155303) (lf 105015240155303)) (node (lf 131956429430988) (lf 1022439173015715888) (lf 131956429430988) (lf 131956429430988)) (lf 132507057660081)) (node (node (lf 14564139161) (lf 1035927978913873974) (lf 14564139161) (lf 14564139161)) (node (lf 16443187381) (lf 139654083887216) (lf 16443187381) (lf 16443187381)) (node (lf 1126021967331868826) (lf 1152999579327774732) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 16577781975)) (node (node (lf 1297089471455625232) (lf 1080987064931844192) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570810925) (lf 8486529214475047567450) (lf 68723570810925) (lf 68723570810925)) (node (lf 1153045214564843680) (lf 7674728328156437577760) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3416479))) (node (node (node (lf 139271) (lf 3293509) (lf 139271) (lf 139271)) (node (lf 11745468587) (lf 119858847760436) (lf 11745468587) (lf 11745468587)) (node (lf 6107521091) (lf 855771896774901792) (lf 6107521091) (lf 6107521091)) (lf 1941613)) (node (node (lf 11879456909) (lf 3539315) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959233624260750) (lf 125358016593996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973385299) (lf 1022421581634715708) (lf 5973385299) (lf 5973385299)) (lf 974947)) (node (node (lf 14698373275) (lf 15033171973) (lf 14698373275) (lf 14698373275)) (node (lf 100617327796375) (lf 9298140910026889052236) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034767) (lf 1153009475066789902) (lf 53332690034767) (lf 53332690034767)) (lf 1153056760913526968)) (node (node (lf 55528894275619) (lf 8855247897879028072492) (lf 55528894275619) (lf 55528894275619)) (node (lf 1432213954964701238) (lf 1022413881831981068) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 107598678076773038304280612) (lf 1153022670817132582) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211535))) (node (node (node (lf 1812062219) (lf 3490133) (lf 1812062219) (lf 1812062219)) (node (lf 59927477723173) (lf 112162400469046) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827885064449117683724) (lf 1022424878559035428) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 15906676909)) (node (node (lf 1253523) (lf 3506559) (lf 1253523) (lf 1253523)) (node (lf 797232803100295312) (lf 15033172052) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110881943) (lf 1022431477776384068) (lf 122610110881943) (lf 122610110881943)) (lf 2056403)) (node (node (lf 103364831690892) (lf 112159246417996) (lf 103364831690892) (lf 103364831690892)) (node (lf 1405154423445192728) (lf 1144034160575987790) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15101321431) (lf 1153040261392826382) (lf 15101321431) (lf 15101321431)) (lf 141304224719037)) (node (node (lf 1026919682631073957) (lf 8265060173910305767468) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5570650179) (lf 1022408384407977998) (lf 5570650179) (lf 5570650179)) (node (lf 128108608413863) (lf 8191291214212866113584) (lf 128108608413863) (lf 128108608413863)) (lf 3211553))) (node (node (node (lf 95117487743115) (lf 3440993) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486564) (lf 8486466144289054965814) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929465414) (lf 1130512369261789222) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16175194287)) (node (node (lf 1253401) (lf 819750798753185838) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 131956025983066) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348821) (lf 140751447810128) (lf 53332287348821) (lf 53332287348821)) (lf 16980549813)) (node (node (lf 14966841499) (lf 123154362794068) (lf 14966841499) (lf 14966841499)) (node (lf 34638576050203) (lf 1135030259721961556) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510223393) (lf 7010555466210603302938) (lf 6510223393) (lf 6510223393)) (lf 9445881521099734106302)) (node (node (lf 8486285992611741450374) (lf 8855464070661142249516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125358017388738) (lf 1022405086409916438) (lf 125358017388738) (lf 125358017388738)) (node (lf 132506789404901) (lf 1153035866567475262) (lf 132506789404901) (lf 132506789404901)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p30514 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x182c35586a90e7e173411580c700ae39dc01e85e512aa249c4a58a43073a0e6c47781d51221290e6668c750baa330a042c62d14860214115860f0d5502163f585fd01092cbe062805694871fac2fe86d50d9a1cfc307808599a202143ac8a9a810b2c4c31c839d128e274c02b82dd010a0a0a3f5c5fd0daa1d64366899319a21fac08c87408fd7182c589860b0fd5264e36a86cd0e7a047c39f47eb94860e6c54d45fd8daa1b342fe874113261fac08e8c508fd7264c36686d50bfa1cfc3078f23162631443f5862d0d5e341406180571cda00dc67a8bfb08ee25ca4c9c6cd0daa17f439f86050c1e1d047918b130eae18b45a989930d5e341459785071e7d2cbe59780571cda268c4c48cf5081a25ca597c0bf17aa34143ab863708da116c59c852f165d264e30787eb8eae2dcc3ab852f0a6a1fac4c94b539e7a1b3436a85fd0e7e18143a08f23009a142c284811316a630825b9cf330a562dca5a9c7570eaa15ac20f8d1319ea2d4c2678b849e7f15fc5cb852f16f53cf6791875516293cee2b58d129327264c02b4b538a9615345a94f3783ce1d543ac83d71e6d3ce673487a69e6f080c63c47eb8eae126c24e8b430a622e5a2fec5fd0e763c8c58987eb1e6e05646284f378c5a1abc68687571e6e15f42978539172e125c59c4f378c5a1abc68687570afa3cca79ac49b00ad3cce5b98b7b0a62125c59747eb82ba3c8c2fe86a51a0a18dc5ea846d0fd53cc616e80568fd7116c55f45fd8daa18b436686870d561aa439e822b018e047c68b8f3104a609cc1368bd518da009c10a8f330bfa226446387eb038a06bc73b8c8a9e6710a47368cf49e631d6418d83b09e5f18e43168e7700ae3cb601b82be8fdb23043f64f238dba18b43ac86cd0c163c8c35585cd04da0ec2795c0bb00ad3ca646e8f0b1dfd3c9e08f80569e4b15345aa4f238dba1b5437d860b0e7e0c642e64f21896a0fa420c4f1f9e02148c31e84bd0976091478ec24100493c6e0998e37874a38da78cc30105fe110a1e5c7550d0a0f2a78bc7550e321a043bf4f158ea20edc3b948639186218a789c6690a961c1c76b4f11823e08ac787c0c700ad3c3641a882c9e1722cc44b4e9d826a063246ac751076e3a723b8c8d5104a1b0e3a687710d860e0a784ce5911913c1e34682c1056d3c162068cf29d4b16a47524f038e0a19bc3b74f018c661b8c2914eff881a175a77ec7591c5a0e4c71782ff06023b3a77dc7dd0fab23143ea4ef98fc61eae3d580489c5b1d6431d824d049e38b277bc7e1103f230440f482390fa208a77ac0f300ad3bce32b86a89de319a43b74eef914a187a776c67d0ef93b363ac86e705fe0c04766852491971d64465851e9dd71d6409f85210a3e18ec465c6e707291e7e3cf88ca9dd312243474eaf85f23aba3d1c7a311921d72773c13305c53b8e3328ee29dcb090c1d28ee381160a0a438c8d710e11dd63a68774910319d43ba47738e121dca3d0c7a111013a460248e9106c13b8633487090edd3a863ac82f91d41134e27f84d285c71d6417c83c5071d0b86171805305c13b7e3ac81491d8513e639180fb06a113ce27c86d909e53b763a687050cde1dc22edc5a90bb50f2e1e5877e87a30f443bf4edb844608742e64ed98b6216d40ff4ed79c6a1dba44fc7a3113e187a76ac55f0b413b4e30f88c911ae227a75cc7591d713b4646688729d9f112c766c4490049110e223844300493b2e3b78e559caa21ca764c5ef0bb13b1e75588da9d8b16cc2da80249d8712d42b285249d831c1c2a7876e9d7f19843b44ebd919623344564ebb9c6222aa75cc3a90ed53ade3348eb58e9a1dc2759c5af0dfa196c2e64e998eb23a62758c5af0cbe39e2757c72301f60d2a756ce9711a93aae46188949d5308e41494ea7846a0b0c14948a19142187a752c40d0bb53a8e44b88b310c93a861e2838c9d3f022c1424e9d85de0e0a74dc4ab09a11dbe3a6876e9d3304cc1ca4e9791ae2322402c8b310093a5606880e49d270d7c0248e9190421eae45487aa8bbb0f8420d42a38076177415181fe9d1f08740d981da9d1b231c3ef412d896a147a095c12d000e04aa745c0a9032d3a2606b80d50dd13a1e179838c9d0b0bc41a54e298e4238a2741c6db0dce13c2740c11700ad39be2ef8e6e9cff06cc0ec43e7807a0f9a73ec21f043a09fa1f3c3e7083139ee0db82509cf31d64121863c9cdf00ec7374e778076088402b4e75842e0d62739c23f0cca39c6222863c9cdf0804011841c9cdb00f402b4e6b84e60b9a734c8c70fd5399e01d80569ccb08747324a4386de182c5214e65807606cc1004e63853e398601d821f0405210e46288429cbf069c2b0859c9cbb22ec46188289cb701442864147895613fc26841438286051c0124e5991ae209272bc74d05de1c241c48e3d0ee139563cf88d89ca703ec0c94e2b9c56149271cc5a70de6193471c4e5181f613d2727c18d054a062a726c5af0b95392e3e688c10f81392639186e89c8f1d5c22285229c8b1d4c33084450ed61b442914e4387f60092720c1cf00ad38fe377864f073e1d7271ec8d9104f23344134e3b85da0e0a71cc1c10b8538de12183909c6b187c46c88a1919a2282719c3e10df21002718c8d711a938be29186e7072538b62918e2b897612f40124e298b621a0c0fd85ea9c4f150c21c840d08fd3896028805505cd) (ReplayFast.packedGroup 6 0x2fea48dc6df007200f436a84f712da34342658cf4923300e461046e1807600e43ab87550dc21b543668741069a2464610891b065a32f248dc03b1915246627e89231236247c48b866f0a9a24a42838919095e103466149298a562472481c0850b42145c494890296cb2d944e1839b13752d961ce839f1465240e36a86cd12061d04352860f16ca3a025b9c19916e32e543e64b659a1a32ac36f86d50c7218b401c8037007600f46108bfb19160ae467a84f716bf0a3426589049253021428b85a112060304062849d093624a25a9c53116892cfe2168504925316dc6868c5112522f5259bcb850f4d2cb63f081a09253101467484c108ba15f459649038d4a181430785b70eae1a1c39d89030096027c06080c5093a02ec24d8929080a2cfc6898ce918a22f5422e857316a62cda59fcb3f09b633d259fc035197a32ac6748c5117aa2fec10b802b0846041c02d8b3f1d260a2414683270406322a5a8c52b16a524a63ab875512512cfe1668091101e21f43e249038e761a9430786390c5a2cfc28585850a0e24847368039006e00ec15c8b5f16a2302460d8bd918260a3423e890296a300dc5a88bed16ca2fd25a8cb5f00721b54370803b069a18b431c803705722dc45b28cb916a232825b2c4cf16c92dc601c86d50dc200ec1a6862d0c7200dc15c8c9716a232d25b2c7570eaa25b44c7854d130d2d7e01d803700722f846028c7f190a133c23e896c96b314c4295896496af2dc429c8b3696a714c42978b2c967f2cfc31680370c7200ec15c80390daa1b841a68cbd195630845fd8c8b16a30cb414688fe967f1d5c3aa80570a1224a62b58d130eaa24a4452c8a50a7a14fc2a08b56914b22945b28549171924a63ab875512522e745ac854f170524a63ab875512522ce65c4854316bd24a62a2854716a122962a58aec905b2be43a4c52f15bd168628b86050c1e17b404287570eaa1d2437086d50c7218b436685a10d5e22943a08929105a248459c8b3f00ae142479d4b3f89361d5c7994b398daa1b343a0892116e61d543ac8b5300ae02ec59f8b3907ad2d4e2848baa967314ec37086df0daa2d4c07d84fb069a2ce420d4b3f8a761b54366874112422dcc36f86390c5a0ae41e7820100462d4c20d850909f6015c0bb849b0eae30cc2888b9b167e14cc5bb4bab823a2eaa62dc81f10152eae5d5857318a12eae3ab875517562e6c2a58b8a8f673a343d949218a16242e24e8056905b169c01c8037007626644d689a505720d34416866f0e0a242c49089a103ce150462d85d896e71b54366874119b624a63aa86e10daa1d641d98929199a015c089834b16e533361d986390c5a3cba452c62d0b421abc28b860f0c7222941d98929199a0dac02b8f2f81760aec3aa875915423a8e59083b9143933363aa875916e7225c590492987661d5437086d50eb200e401d89ad12520d441db8920951b1c143868a8c9033230c40c48a58a2e1cec2d0860f1e6e333407f811b02220dac79788a516e6336c689817f1d453cde31685a10d5e1d5c24e849b1e672c04585852915893cbe36f86d50a7613d45a94f298de63c9646188bb91761b22751c28919b60abc7518c509e4723044354ea3995634345fd8c33015e00bc02f857d0332024468bc7dd18f323143de4c75833221ac5cac8c10fc12dce36f86d50c7218b415c82b7030e13d46898b538eae1d545b98ba516d615245ca48a58eaa1d6463c45a18a2e18142f680850daa1b3435288a50e8231d45a9811b02220dac2d04c7987ae336a2d0c759112e168458c489795420edc53745a18b4e1d2436f86d5112e168457a48978e0a19bc27b889709e9316e7638776912f14ec20387771d8e175a2d0c7050cde16843bb88dd1166225c77f8ad68b4314ec2a2854f0b422d8a5a9c60f0c0a1b54366874118ea17b42d387570e921b7c5a982d91e5e015c73683b30072269427b866f0e0a2dcc63c898c96a7183c30286d50d9a1d0463a875918b60d9c550895516a62c6453783b91e6d316e62d8ccd92aa015a62dc5b70eb20b740ef8aa10eb20ec44ec8a490732070462d4cc38e16134475185d6914b229463ac75516412ce601181fe914b145c39d86a50c0a183c2f680850b6e169c3ab86370d0e2ce42b6850b0a0e2dcc57a8c750e0e1d243ac803b12522694452866f18f31ddc794897698eb015c04f80bf017211b42028d0517aa2fec674802708b6016c215849500ea215e42b8b85918e1eca5b9cb730a963c925b9cb870a9e2d7259cc75716e62e6c4cc8b3896e72c2c2fe8b3896a7015c16c8a1c9673145c352860f148634142bf8c50948704744c9c0c300ad229637086d507660edc1a48a6e8bfb149c4c24517810a1b7436a862d0d9a1aac354873f132608ac063851700ae39dc01e85e50bfa2692416c49712d21fae29689848a2f1bac32480c70d9a1b5439f89930b4e145a2fecd171916175467a45178c5a1b7436a8e770bca08ac02b803d0eae1d543a4875912b6249c49e894b0cde1c142fe82d51e5e23bc1d98237073a290c1d88367122a0bbc28b88d48bfb1d544ad87050cde1d5c49e8759124e1d2448083b9047217f41b3891107360bb41c18517905620a441688b3118620d445288bb11c2187c36485170eed17f63aa895b0eb2249c48083b907ae24540f38c78810b1b7436a862d0eb21b342fe87eb010a)) (q (ReplayFast.packedGroup 6 0x23162d78ca0918716a466148c18eae38aa45fc70b1dfd22f63ac8e2e916f0edc72b48b38ce2389a458c72317150f463aa83d08fcb1d643f248a98ea22e5228bc5a90a2d229e01d8b76914719b475348918cca3a7a3b9c74d0ee5221e05f8e6a8b7b169c2de45d78b52175a0e2c0290389071e01481c6838700a40e143f780560fda1fac02b07e90fe601583f880ef009c03b4079804e01e2039c02700e501d6013807480f7009c03d40ed806203b2075c03101d503c601880f081df00c407740e9806203a2048c02f0121024e0178092812f00bc04b4095805e02520f5c03303d507b601981ec83d300cc0f441ef806607ba208c0350821104e01a8412881f00d42074415806a10522ecc5a90bb1220e46688868f5f235c3d7485b91ae2242007c8a9001d20f6454883c8fef22a43fb47b791521eda406c8a910191f0e45487c2909322a442d48479152212241dc8c110751fd646087f48f9b23043e648359182211a0d8c8350361200641a880090bf220c42f484f9106213a44ec8b31ddd222645988b0902b230c40a484191862222419c8331081226e419889c90df20cc437485d90662172426c833109921f643e889a906321f4418480f90fa203a3fcc87d0ff11fbe43e87ee8f33231c3cc4839918e20e23ebc8c70fad1e5e462879690ef231443b482f918a20ba3f8c8c50fe11b2645f86c88fcf22f436447af916e1b2230fc8a70c3d1eb6451861e83631f9c0d840498f5e01223d3c7ad00911e963d380488f371e94024400f8f36003a3cec79d001d1e663cc800e9d93199c2d48ec890e7236446688730a3122063a6888087071d441c143898ea20e221c2c75107090e1e3a883868eef1d343bb45198e9e14622dfc5a70b7d17062d385c08b87169c2e14bab8eaa2eaa370c7550dc11b7e2d886de9dcb199477240858ea60212790c03d1e4138de3ac8e369e371d6478d4eed8eaa3bb2151c21f05453b6e2d78eda8bbb00f42ee4ebf8ea63afa760c6751d813b0e3ab8ec2825b1d5c0964e878eb23a1a73fc21d1cfd39be1118e6e83fb00ec0fe41ff807607fa100c03b0401081601d8204884300f4210441b807a106a20cc03d0831107e01e841e8f031d543c0477f8eaa1dfa3bec7550ef91e0e3aa8782840700ec10145218eae148228fc7570a3d0e563ac83948a4b1d5c292451d8eae1472291c7570a451d9e3a98766837716d40dd43eb8b660faa04ec037013917ae2d885ea81fb00e407e45cd8b5e17322e7c5af0b9d17a62d885e88bcf16c42f345e58b6217922f1c5b10bc50e363ac838c871f1d641c743918eb20e421c9c759072538fe3a58e3e8ba316bc2e8476b8ea61daa3b4c7530ed11d963a987648ec71d4c3b145cb8ca6172a780c7571e013b6601d8ed89a4f096c12b8d268f2f1e5c007406d80da18f274bcb1d143a0b0c4ec441d883a16cc1f486e89d1b18d4127824d0dd212e625b84b9004939766ce8df50b0237da71dc6350c6601bc7624d0d869206141a64cf5847e02ec06082b91cca0a02674c6cf0dae1cf266dc03700760ae263fc6f90b5e173439f822718fd333632681c104c132e617c83c509f11d1e3a38cb5807a13ca650c5b50c6a076c1404c6d8b4e16a45d64b918e0a1c1c5c84b8b8abe39425b1c36b18d92d565b185470a8a2d525b1cb630a9e2e2a3a3c71509e613d41f4841a8e8b1d143658746992f246c2d14c85822604443a04c7f8e7a1cfc08f837098db0da402b4c339632103457a4c1b8e2e183c1b4873e9827013c00a81da981300e401d8350980b1c5c1b580f306951e8e3a587a297eb38c44424bed8b5219cc38681e70bb11dc63a5877097c3169c44288130b7e0c242f683530e7d2f6637586490ebb1d2c3ae4b8d8b622e325d5c7110dc10f2e38883ca9737205c3ffc8b30ffd2e5611c8e3a971b181438986de9713181459bc67b0d551dc63ae8e970ee1214e4598852904b152c3b747a38f46209248fc75104720ed41c1488b911622cc40b47fd84c2222446187fc9207201441548bb918612a445d48959cba1b22435c1c118b121661048c868fcb0a7415283948f53012459b807a8dc319f43bf46df8cf617922e5c5af0b951b5644a88c310a1172e37c860b0b9518b6459888a8b4332ac636825917a9145e33785d68a0b23043d48048892721740cc88330fc9021636f86cd0daa145c307862d12061abc04285a10dc22464302868718a2124c39d850510ab046402b47bd80923ce40e14505997a041c68280b1017e02e45ea8bfb00b600bc04987bd118a1f7474544939a0a1b3436a891918a202c43a08d0d086204242c0849310b2215446088c510d61ef42828503098a247c20e83e1098233a248fccf5006a132c610811100ae02fc05c8bd517f6016c04946df8d9a1b5428b860f0c5a240c35780850b421b8448c86050d0e341462880b117121d0468681090b021b7c20f891f01723a0236fcd051a1a10c436f86d5098a140c43588c110b212545c6891f09ee02e40888056971b177422a8ce8971334145c4850900ae02e45fd891f08f2136c6894b899a0a1d5c3aa841f123e33d405c847500ae344c285856a96ef0a7c0ff499389b6138c0c84919948624643a0492990ce1f2646287c89237142c02b49198236264a370c6050bda169c01b803d0dc21cec48c891f123522e646688b90d91247e6828cf508ee) (ReplayFast.packedGroup 6 0x41fe16e86aea0fb16bc2d98400918b014c06080c7118941de83b8c36a0f721f43d350798b6216cc26d8420a0ef17546225075970a01ca839cd0b1a0216046275071865a2ffa837c57b188d41b636b86e50b6216d41a5834d079e07fa835c5af0b62013c308506982d20d2a4cfcc570b7232c24cec5af0b6226744cd85ef133d419e06084a09a0f089c0ed4cef8de616e41844c1999de341c2658c18a0cb060c15f506385aa1aaa830c0d300c63b1282fc5af0b620154308505d8d4a3f8282dc3af20b31bf43b540db8062036c69b50578f4e208c73a50559d1e413432f8e4c907b044c27180fc81b7036c2f0c6fb1d2917261f08400867f20f443641b98b92100206dc0331a8a00d46ab8bfb17f206e408984e3067e03f401080db0bc2108219fc039068a0cfc19e873f0bbe1072829c2230e89413e1f48418837300cc6a280351aae2fec5fc905309d213bc374833f0372413c10082230e79413e01a8d570066413c6a250538066351401a8d57209e00cc6a280351aae4154737905302221d1282ac345067a1d02829c0fd1cde007c3a2905184420802827c5df0bc21cf274ac10d1d2941360d981d6a0970bfc126838ca09317441148e4ca08f19741fd85d0a08b199414250438d3e1a6431e4ecd807200dc0c948c19d9a2302820c4450a4123060a488c107293b363738ecc918318ec126824f118140fe3848eb4a07b05fc1c9503b8cf6181435450398f861f6a7c3c3a31f0d1ace7a8876e8d631acc31086b0917f16a445f451b8dce146c71683949d9b14942258ecc904b1c1c4124b2d8a0a2cb281bc43908fd3b7e76f81490c760e5281ace311e0540ce78688e11d69202605582c900e62e1440450319d6a18641c1502f85f20e323f3c89d0fcd40b62028dd4a05715643be50298452077a813c40d1d82153c46e885308fd409617886e8a04719a4322848f0d15408611b8382a03f17b4160868ca03b06cc0fe501b87da11ba80cc6db0649405e44188ac916b200445a5015850e0a0c0e582450049404e36c8742a0231c5c1b38e84a01f1bbc1cd875ca01b3aec3b7500b82321432804c13f1efb12d472349f78eb23df24f6cebb0d1527ae4f689f713d614ac4f749f78a4e14d44fb49fd8c1e015a4f6c9ed13ea14bc4fe50078e621ca43745005852207a2801c0a3032d400607e80db81ba036c37447c7909a1f1a238c6210c5e11aa234c4710c4e11a2249c0b1092612427ffc2f505f60dc27fec2ff049a0e4a7fdc5d503d53fe623184a09fef1f24074469b8c5218ec23646958d361a5431e4ff5863a03927f9c7010ba13fc642687d29fdf031c2534fed818212927c9c0551f253fae074800d03d13fa609a851e9fcf1884317846c9fcb014c2524fe3885214127f0c0c709493f7e1788faa9fbb1c8434181fb0bc93f6e37f876a869f1184232863c868f0d3c36d83469fb3208c1ae4fd79e161f9a5bec0b516f917162e38400864708a400f8e89064617140ed4fd5903e0d827e9c5d3083d3f4637c85cc8f731fbc3dc4fcf8f8621ea7e6c4eb08313f2e28887d89f93001c03a4fc78fe21fa27e2c32d035e07b27e1c3e117c218042004fbb80b63eea7e0cb850f7d3efe5868ac70a6e2c827dec3e107f93eee0498fbb0f7d1f66066812901d61f343ec4fbb970a01d27dcc1290faa1ec27dbc6e50dae0d32361c7511f6a227441588dd0d853ed635f86c51f673ad47d8ce3d07053ebe11281da9f5b089c0ec4fab8e2e0d227d4c5c708092e665b28a4913b20e645504b7d80c202325bacb1917322df42958b74973314d42978b989f4f12d427a4fa5819a03a27d1c05f01253e866768c830baa34227cfc64f0dda1d720e1c1af03853e7613781d89f371d6417986fb072618d43744f998da60e4a7c8c2f91f213e5e33b87769eef0bac7bb4f95842a1eaa7bfc64b1efd3e4e02882e49f230f0c12483949f1f3a341c64f858e2e3e127c6c1fb06a13e2e38e83c70efd3e1637d8f849f13070437985be9f0f1bfc3b243d18e3a1a141e84f8586ce1d027c1c2f106ce0c927c0c0a900f527fe324864f13fd3dfe1f985c29eeb0e847ba4f7d85e63a347434f4d8df23d327bdc7110f013de603080249eef16a43868f249eeb0bcc1c74ca18cf232827b9c24f07213dc62f685e49edf1ebc4644ef99df2065a269c4ab09a53db62f685cc859f316c1674f3f874a3cfa7b5c65f0ba13da632e84009ecf0e8c3b54efd827e3bf27b2c4451ead3d8e09f8e469ec3198c7afc3af0ed53d76045846e9e9b1c4c7a64f5b87ca0ff27acc7190d021df27abc665011611b27aac6f51e493d4e2f684070bc53d363008edb8bc617a431086831db63d340fe4f519d5a1d727a7c0bb05753d360d985cc9e970f8420c43858eba3c241c24f49822e0dc2419c3f5106601227a3c65b0dfa1d8a7a2c8b911b13d0e37b8e9e9e8308bc3084f3f84860e4a79ec3a107253cee11583709e7309241c64f3783822dda797c7a7101e0b3267ac64b19e93c7e0768f138f921e6a77fc6270ec53bbe3428ea78e221df2459c48711653a7e33087629cd71bdc39f4e57845a1842717c7a7101e0b3a715c5571c4f12d428e4cf587e616f21c4c239071121464288cc390c61342650c23511392f861f08420972b041c7494b8b8f2e1e6a5bbc6f317c11ea601387a891af1d5c78f48cd8e9a3c4a463c2d319e9))) (q (q (ReplayFast.packedGroup 6 0x112428e519d888a022c332846ea337072c0dd51998266465e1798f3e8933126402b4f8b846a33321e3cf8b0c620f1a783c6831fba07ec2f68f06a32b10647144faf8cca41147d7828291a720044694f519ea23ad28c9c2ed073240827c7c7591f1d38d63a68e34827b190c09e433f885a0cfa876c42321d92076081881c80f3082403c50dd841e437218fc117063d431e02790c69d1b1d64746441d807a1072817c709205d07561d581d4a323042c1af5179886a45e25b9c0cd16e5154e02f8552a1fb02a487e518b82020662813c10720053ed633a90268c2f185c7da4edd85de3b7281fc669207d461e0899186a30304148c051678072459a83fc0a720fd439e05390e6a1bf041486f4077814e01da849c1012125433e05c90ce9f7702847dd4ffb841e3fea0d8c5ad0361416e32e905aa31302fc8c5516b822646227edc3ad1fb5440e05a9102a2cb161487550f18b2643c20e1c2090385231631188c4a1a3196c82d4ff5822e3fd27efc3671fbd22fe33888be9f3b08947ce49ff8c8627fa28bc7050a2d229e10f88a6910f08ac4435095814a0b3484a8806a1471e447a1501d843a4072823c0b921a1036e01780daa06702d485140858c4a0212817c3b72066235276ec237076e0e0a71ac5a91c6a3b721e3c3c7205d3c7617b916a9e33110c78c8137072504f67a8903e8273022c2d7844511ae11bc31e8139027a0fec78e4769875e1da2122c71122c9068e0d281a300ad075638081d51122411c1228241231f03840124fb38c2618547d9518d8e4217aa793c22b1e4d462e112826f05cd462627280fca30f0cf426c80fca28b0ff48a28400a30b19843b55183907222628c0c4cb019a03b28bfc20f0b7206bc0e2406d81720274868806ca2fb1c4c2f1517b8a0e13ca8bcc21b0216141241dc6590d590016015883b0a0a00141fa40018002000c09447b38f663a2a8bbcb85229145d61468892a2e71134250480d901a1f8a597c11d165d45c638a84faa2df02ec04e516d845a3c3a8b5c2f5004945a605d84a0a2cf043c597433f867e0fd28b2c7891dd939e679f8e7922c704ec8b0c1371d89457e36886d90e8144862d985b10dc61b5c20d84f0857b3e8c0669120856b0af431882b4a2bb19b414a46bd8d7e1af430f515b878a3dd28acc6011fb9416632d9058a2af18a43b5515591c21dd27b4cf6908d93ce617c8f389c3312d42b1851c9c27190c8074d5d9aba386423b8e12a2a710342f788c2a2a3148c0b3851c9c4f1594713514f970a44628a6c6530b9920761ae8ff71039452e22d914980b645227e5c05d1f9545260508074a28f144409451458cba1732135c26b0c79450e1ed9116a28311d488b513f8ae214442a8513d835e07a289dc02b08561eaa89cc7cb170a14a403a5137a11e01d242ac01310a941fe02f907ea26b009c05890f3820243ca899c72b0e663a22898c44d223144be3f18198a25b10bc77c512b8d0e127a893c021224d44a62bf8198850f11341fe427d84fa18a4143512789c6106288fc11d223d44960768ff10825448e2c0819e81bf037c02b51219c9603a205ec11d01790cfe19f8500a11b42340cb511f80262cba88ec57d03413f3e08e85890a19154e05384790ae214440498fcf0aa5446e3ea8128a233017403a5117884a103a5b9c10116e603aa88ac22f00ad444e081821b01d244461af910f90461f42886c22106e1442e02d91098142024a883c1971def3bdc1af51058fbe065a5d5c7891755440e1e490a2a20308a473650fd970a20e487e50ff8e3a1e0287ec45d07ea002c03a4fe3806a3f8a87dc01300ad43e60088056a1ef109423a8490a1eb117403a50f380623be2878c0c5094143be1f183fea1db00d41ed8832863f0394188831f0dd1019e01a802b08462cb2032c06500ce18f2875c11309be1432874c5c707fd439e23c8092a1cb0a44048504d843a4132871c7e1032d41fe23b809280ef016c22b80769e67196483f40bd817a015a5abc7d902522d4602087db0f6e01d2595cb511e662d5c29a853716552d465a88f32a1c30a74154863ca1bf132c07547b981821184033808c80f301e43dc81c2a15f08348574fd99fb21e9a86ec033085217543d390db8ff207b286cc029020a00c421a8f94a1af04040668b7301d1071e10481af038d435625284a121a7195c23750d180d60a7404e50cf854207fc00d809c9127017c04848839106224a5bdc5b916f539f673e88a706960802866c0691d89432e1b38d06a19300e401d8fb6a18f00dc02582bf05c9431654c90c3876e29a2860c03901b242fe0988ec4a17b028c5f750bb8d12311a85cce7d04013d7e33186cf1ebd42be1948358a15742ac672842b19f92166857885918d142de05490b580ba01ca859c5af0b6a3eba858c171057d42be10a820f18a542b6015802918bd42ae219842f19bd1ef60d787bca15302a40588bcaa14f0c7468350a5806600bc5ef50a380c20272850d0a11946082c64350a18432083c637509f8d4a3d0284ecc8719460a345fb509b820a132484cc0eb1252140284bc0a10f55425663c8090a12702a402e909180e6423e3d98198a11b3fdc3ee4d078b5e16d4683508b8b72310a844c10101d5421e01a8031182138be0578e2ea10b1b5c37190838b6216cc20d84f6a0df420c8378c48a10715fc2be8cf6a10316bc2da822903b5) (ReplayFast.packedGroup 6 0x1f62964ca0d0586271a523ca47140a0b0c4dd491f85de247a963c13503154b1611c83829dd31914774524b826a492a961c2d505714b0609a8522a57f0f841ff525d834e4972858c1732161418e32c867f20c54af6245868ea577123c322868ea57319a434549e393c614cc4f752b78c8a278a81bc487206d20364068196a133041484c47ef80521fbc0e34335806600c419a52b58c5e11ba37fc6ff0ecd4ace3a882370c8e2272592c48b091e2c92958c12103154abe3e880eaa55b10d42824b4d89122d32955c6750cd22b52954cacf0a822b32953cf470ec6195458852a58a9e2baa951c23725454a3633a854d0eed3bfe28f85210da23bfa945c6750a9e1dda7d9c2ef076e3ecc3ae928b25194a8e334902ea543189c31786aa84e31c7c34185e484cf099c138863ca53f034c8e24fd7892e1ac25f6c5a91fae2fb294ec4970b3d4a6e74a818a86670d4c1995299880e11fa94bc1310136063a94ac0830262057a949c083088e11b2947c65d08864a3c0125291821a03f292ec1350ab64972947c3fb08cd4a367d98f50a517232430c8e5911a949e693c8762a4ff004c93f52898fba066a943c6590d55499693a88dca4b719ec932433383c20cca09cd25b027104f6334813ca50b0bbc7845283a38617aa940c4a51fcd49fe02680e4a4fb08ac7404b618cd219d45b0527b807200dc0c452798da2147293bc237205d3d4e21c868b1ea611fa0cec00f0fc6066e0cd8041033946de8db8864a03f091c80f5267822203f2932c65324cd12fe46d84bf1e493e1e11c92649e1308dc1ce8f9f1e120e0a743c3a31d0e18a47c351bd84920ea48de52758ea208dc8ec4e27888a389a8ecc43923b149ce2b28af89cab395441249f78dfe0e8c4fb52718cd22092937ce7f0699222e0e08f8911160c32722c1351c8949b63a685a90cde1f9a935ce59110949a637f83ad0ec9499e2ff86aaa4cb19e421c889ea48719fc3ab86572485482e21e920aa4c72dc40774cc39986236a930c6310505497e2418480a4bb057c819818ea4b718c47714f399e72412c0ff4f9f873a3e7a7b7c2ed1ede403a8f6c6411139433e10f90cea2eb02948ba42fb85f647b292cc13524a9495e38d86e8a4ab159409646c5904e1b144505253896a158c29252518cde38d2729c3cf1ca5186e3a6861aa49f0ea477351fb9e0247ec2915031827e4102742c6690c863d42739c3cf1d091b263ab867f1ce5186e30b86c91e4a3c3446d90308c2f186c30b515b8266456a926d0330315492e045815ea493087c16f52478ad21e0238ec13f1c591b8638e83d30dc147562b383cd02924752922c56723c9490e2228e471e0247ee25d84bd23f618f2920c2d5047e3b8a91fc3ab05e6090c73c889103963c6291ec1890ef6062a91cc0712035472e38d86850ad248e27f9d1cb1fe548ee342923987aa1e0a8fcc04b00493b362ad851f0db21b9c1e78ecd23f20d2291bc11701c948d62d48671087a22728b0c6d705f20f148da814518124582919c7231d1948c60998f74a45f14e42978b40a45b1004237522b85ee48a631986e891830f1446052278e2a1bec1798e8d1e7948961e78f0685ef0bd417b5223875646aa910cf1d0dd1487e376874b23c312ac8f046c58c361b141c14fa78a0e1c547d3521d81ce07841a8501f83ee407a90dc7170df60d9c3a1487d90fa17e290cc5b907ed485e2198b2ca42b142c28380fca0271b448094f3d85e63cf2909c4330a0948460a491b4a41f09241c8c3c90721483617991b2a41719e444e5209807600f42f552078c760a02902c1e90fee1f3a8cbc13f232d228e0f388a290af215c2485203874a3bf2900c3a11df947fe68b8198a26f01740549136a3fb19ac34651e18b5247823cec7f90f39469e17d91a6a3f7092c1238024a02f1bc4322901719e93e0e37d8f82a3f307d48d151f7879e3e3277ac18f031a026477a51f5826a156c28f51f38b5219c444e51f1896a1ba28f7c02307f6075a8f6c2fd004947ae39085e8a3d319847ed51e78ab6479609a9040a3c73a540c651e18e163c928efc82b1ee3201444482930d1a07847b850458116038c82247ef8fde1e728cdc2f52335477606980e4a08b18c47f39045039e12628cdc24123353fce1fe8ff29ce3195c73851db817e02328ecc6511139475e0e582849dd319ac774470184920e422e8c7010ba147561ca86310c761e0c36c8524a02f405c34651d38f5e22128e8c6210c5e119a8abd1570725473e30091cd8e2617922e8c65d1c9a17442e651cb839a009279cc3c31e7147261f183fc8093012442e8490a38f1be43008f4d0b9a173c1f0865d07f9471608c80e4a38700f420b8024a38318bc29251bf9cfe0adc15f8225209140a611682e69f1b1c847c64ba38d0607dc0dd90290bc92e4e06382e69197232c31d852096d32e8c5c9854916d146f60998390a377110c236504981720b9a721c133236923060a4855b118117460e68e4283af174482481d6a37304cc7c851b79e16176a8dac2f9078a0e528d9c24907920e528d8c89f115546be32c86ae90370ccc1498805103540663659018a03f1a0c15b901f0bc946b61248e86a357022c0d3815ea35306f476751a7848e07d40dd51a59c523c841f385229d9f192437585be85ef1b9c17b8ecf0a49468e2ad91a1a33e050c28f8521097a112c012519f8976)) (q (ReplayFast.packedGroup 6 0x2c6a834c3ed0b7a18444208229119e4c8413f50578b6216cc20d50178b6216bc72b8403963e2d3c2014e9382863c025a7c5af0b62405c58a4403969e2c7c7498bf70806313482b8ca320d24d6e50f82c313b541a63158635079e0aea82bc6d70dca0b8406182e7079e07c41a44403805e32ec2018c69042600a419380a3020e0fc62d783f116293a4e65d840318d2084c0148b4f064e16bc82b8ca320d2313408380af162a25641f8cae91d260fc483e8ce4a0d31b5c372816f20d114f657b8b0d0a7a2c0a919c5af1629415e82b82e0a02f17bc58d4d0f8d12329a633c6d70c66188c367873f0e861e542c8907d16f3119c5b7cb21158e14e45744b4f88062c7c36b86330dc616bc31186cf1ebe1cfc3a192330f2a16442c3851d20fa119c9ad82c1169e343c6338ce316d316e458a4b4f8b5e16c45b48667169e2c5456385ef202d2d3e5b78b4f0a922de29adc623080618d49acc27f1cfb057414044038dae1b942d784031d1e0d3407b85b50b5e100c0ee90c91d8a020486485af08061b5c3728e8f069a0d2473e9355830238ea919c6d70d9e48a639f87430a0e1e5273ec6e50dae48a2201d0c90b5e16d49198403044a3e740ec8e7d01a23b149aa81311c754d5e36b86e50b6216d40ff9228a6ab02e482b82e49cfb1b5c31a86e50c4616c42da8e7ca0af1b5c37282a505420d22201d23306062c7c19386350b5e188c2da85b301c24d540ec82831dc6055c0408403004a415c01d90a0a6ab1b941818b1f064e1b5c103821d20fa0d241a6816b20af16bc2d88b15163625644ab8ae90bde32ec6518c4d19ca041c05783f120ad48ce36b86cf24661cfa9a9c5af0b6a09b49a8c22503b148ce1d69232a177313485d8c38a4671b5c36787430c661b8c3ca85870a3a4b6457450cd8c5618cc37286231cf139f673e8fb69f1f0bb43798237038233345cd83089e7317c47494edf81b24332757c5af0b62088c3084ea18c5218c43554cb9887610f455a42f9a49e0be21c5ca150586273a17cc38b078a3abc07d82f90e46302476f8133072a18a431d92330da21ccc27b88b11c6605742378b2a87171c8c17c83c518123abc07d82e31d423e3c1c586d10e6613da1c5c141028a32e41e28eaf04420e2c12691c31e714d3e2bf857d1c354d3618d83709c930bec724534b91661b5445f53499ab611f470851d59c3e385c23b8d629f6b1c6c25a91d48e3310e47da46818d021c6490453478c0a45f292fc08f24bd449e893883ca3ab00e401e84fa8f0705248ea86db0dce1e0a9a2c45b08f23eea9a1c1050fb14d06331876aa67f236c40a82ed07321bcc99ec1c106190a4e3398292a6771afc44e5253873a08dc1dc91bd8cee1dc27ccc3c923790e9e33183a704863e643b55229869205dc1a64ea58e163a92910c6fb0eae18cc22592208a4b1d5c9148524a4571bec3ab84b50ac61c6c9159252a6732374760461b89561c1c30d53378e0a1dda0fcc1f923193bb625d84bd0c4e3bb299ad1931c7a491a7aac4ad1ea947b62d391eca667020c2374ed38b4e19247698bd89f631af494647718ee24ccc35d8fb0a6673ad435a8770a6630edc81f532f875a0c92481c6430eb90a4e1da891f03ce240c14951f18df640740fe822106493db611481d89de70bfc12683949d4b19c475247618ec23db434647a38e0a1aca363c75723e1186636386b90c32184c3d18382967304cc79e48a5914a2ce2776c44b088a3fca3c6c78d1dd91ef601987bc8cfb19f4779532d8cae119a8e0c43d15911e0e8e08782a6574b3c564532984b20b2298ec5a726393e1e3a88f8684a306d412853278d521aac06384a0a64b37542dc8daaa49302e4150924894ef14e453b532387720eec52d5321872e2f6298fc54d15912d3613280ab04c12cce5a68b32a63b19346504ead9d5a1dd290ec3b90ee9135690e84d4a637159c91d53198472482a985c78d26154c5e24b85a2a62b1e342b08eeca627153444051b781ce07848db84d4912b1d34177889511a94c463348774a2bb0b0c8ae530f8bde22fa966c5ef25993ece3848fb2a61b19fc738523f8cca411491f530b8cfa40aa984c6750a9a1dba983c3cd0ac21e02513c66b0cda289a83dd07b0bf54c1638a874293db19a44f68ef0a60711dc6be53018caa1e3c97a52ff9cb6128297ec54525f71c1c77852f9826a391a87fc3d321fd0a6610f81b7053207f23dec2090f793fae3e687f51fd54bde02d8090a5eb1bdc3b152f3806e02e479352f1874a0e42977c0bf05cd4bb609991b2a5d7079c58d471d8e3a22f2974c00f0fb6049a1c8c24902660e42973c1331e7d4b9621d889c8bcb3acc82685e4a5c7276c969c1c114954a2e1d69058a4f30e6c5255219885e48628f7c65d23dd39c63ab8e70a323086c8c852478e0e4a2a7bfc6f11efd461e38d92469f4f155c7d351618c6a458267ac6f119e93e263268f8881bb03748c347878f0e49e245ec3a9027e0e4c36992d311794b8632b86aaa4f31564970876324f21b2c317902aa5c31564310862720561b6428e4eff8ac23bba59ec52f0a722cf23b4c1350ab63bfa138c6630ed107ce0f98270a5bf200c14b52dd8c4e04d429052dba3ce2b1a96ccb030a5e14b459091e9158d4b5e1d686fea5ab14d456241398eae04e2969c6270ed54b4602884a2a59f19ac245868aa59b199c34552cb80be) (ReplayFast.packedGroup 6 0x321612e89da98b7256c31a86e50b6a16cc830839315460e744ed80e1010200925a9cbb91872096461a46a38b6a16cc8fc407fa19201fc5748e9325b117ce11181fe81ef18d43118e7c80ff2c8403f80f7219218d431185f30502022c5638e930a622c0a2f9ca4b164216bc58a81f113b63e2442088cf1c7d03de03f90c90c6a1b942d786230d9e4ccc07b8325162a2c8452580d11d8a0d2462c81c113b60fc604082848693292c31586330dca188c93c839f154639e44ed40f788060d2403f80f686934ccc86486d70dca0fc41d8815301c2057471d924903020d2229ec21f1db10fc631a91b52192458a1adc39507610b2e109821718a901fe36b86cf05961d0c84080e308061b5c36782cb0e821d0c35185af0b6a3db484090c90756038403f42cb85964324201862b0c460d6c3569333022641ea1add0c90dae18ac2d786230b6a1b3c3078f6d0e6a3ccc35780570617321499942cb88060b3c2f982ca859f1b5c36787430d421d02165c40303e20b2c86483270dae1b3c1678cbb0e7e041c3538ca312b2255c10b80af07e10b3e0de85af0b6a42043528f6d162a2c847678841119e4c8408c82308597432434383270b5e16d46268c3b21021a943078f6d060630e4129821705960b3c1448ed91f6d07c620186d70d9e17b4590830b0e861cfc9198e410d4e07c429e835a8be7432436b86e5018a047402b821d16a60d221adc4030d0e1b5c37285af0b622c6c2f9835b1cfe38ba1add0c9064e094c79c8303039e0b3c83642cb987630e41ad8c5b05950b3e089916700ae30ec61c809f059e0d6a79cc6d70dca16bc7478e2f86920d347c7816b20ed14f636b85ed0d9e1d0c201873f0d4e1a1c37285af0b6216d429e81db03ba3a3c1038253069a3e3c58d895912ae17c479c81071c5e3e6a29ec6d70bda1b3c3a184030e7e1a9c3c9853c9f3732542ea8c6e9e7331c42ea8cb28a7b432436b86330dca16bc2da8119064241f411881d91cfe276c0298349069a435436b86e30dca1b3c8308f9b1546061407d839d0a4a14f466442318c6a188c14181cf0182015a0f8c6d70bda0c2c36787431c82100c39f86a72466432419385b11f7e3e0c08c815903e208c402b820720fa42b44cf8f39211508c686486d70dca014c06080bb1db20d3406893571c7507c608c90c903e2015c79580c101c2054c71d41f183e208c27dfc6d70bda0c2c3678e4108061cfc35392330f262c8431a862326b21bac3249161072e2f64468862d13b6057496986330c46170c80d8fbea2c3292c86ec30f13b53ce608390cd015e2c6c4ac8f38a19b31542dc8c929c8348cc20186d70d9e17b41858743219218ac31186ad2666044c7c7907b20fa390283dc5af0b6a089479881d89c8318ac31185ed08061ab486486870b6216d4720821f03fe405616c80569c83267c2f690ab26660c9c36b86e5069205ac7204f8f8b6216cc27184209c83086c856908b020e23140198e4118c6318405885d520f539062dc81af19be337405890dc918b314c2dc8c7a90d7458c1ca40f7a1921b5c37282d505b609cc76c80f7069101fe76286230b66405403f8e40861f0e7c435430ba46617b431184030c560c2c3568b210c6a432c1b38a4b061e2f6471f839704fe276a187c95b06ce292c1a9830f13b623145b1430f919e2054375839f03820c3a5a0ce9316810c2e4ad85af162a2c841b38f8f0c920d9c1a98a4b219a2a8c93c900f119e205437582ed06153e3e16083532466292c4ed839f1f1e45845515363a2c60e4a9aac62b0c461aa40638b62a6671b5c37285b10b6a0d2c4538fb6a117422c61a506982ae052c71d4b5382d60d3207bc6d70c6a1b94311828116a60b5416d834d26ae03dc9aa4b538c6a188c14082d505b63b6252cc5af0b6229622ecc70b0bb12d065a0852b16a52d065ce85371681405e319862326653a4e2da85b31d25296652b85ef14b13abe31186cf0ec5100e2018367163e405c20186e326c63d7c5908eaf0e6e1ce44588b4f0b624d946788be120d14d9657b85b11636103456c53639496341c5a785af162a276c0e08c690e6e31aa80bc403163e16bc75787951ebe0d9c8658737162a2d3c4ed901714954d8631186cf02b61daa80bc1c118d13abe2018b1f169e1aec68a4b798382276a35dc5af0b623d02201c6d70dca100c35d8eaf06920d345bc816b202e2c329afcc6b194e09645e950178c461b3c3b18b21189e15cc2958d11160605e47804b798c464bd42d985af0802405c319862316f1405e36b86cf0e8218cc37185850a3a2c8480b8ae8a043088c76c49ff8b5e16c402986108d77100c2d789ff0b621e442f68b1f0c66188c58a8b1b161a190433386bb20422104457868b0906123c2338ac6a0433d7c4ed85af162a188c367876b1f123d761d68a4a8d772c7c2d78b150c8216c420189ff0f222c347af89db0c461b3c3b583970bda1b5c37283ed0c22088c1a483b31eba22bc4568841104e3e242de8a4b0d760e8c8108aa29ebb16bc58a8641259e2b624ffc5af080617b437285b50d9e1e547ae8f6d164227fc58a89db0dd641a41f685bd1082233c71f8bd914960e5c19250698c661b8c3118ae90a722b1c233858b0a3a405e2978b029ebb2c8458f8403202e16bc31986230c862c548348ae90a723d7456350698dd617b431a85af0c4616c4834535d8b62)))) (q (q (q (ReplayFast.packedGroup 6 0x1b942d785b10b6a1b3c018832d020631cc1008205055e398c732820704462f9c6478325199602944898a5714b217c4797480980fa32b4339807f0b6216d41aa89a718e6080410282af1cc639941118be7191e31646658b69185641845e1825900b620225b4c05f169e42524d3c07d195a0d5c1968c0d02ee05ac0c08c2b187a2f9c0518893131f31e4491c7dd032d19ce01c803b12450d2e1a5927f06960d247af8a4b13b60e641658aa286930d2459045db8cce1a321a5c6cf0c4641f43b58ae90c66188c590853918b611bc563430b980630742ea8c10852f41c461b414580fe16c42da8289040a05141eb830b18ed051603f82890c6a1b9414b814507264d4c2d885b5040a16bc58a834b18a60e8479f92e2852f256c8b14145851201fc2d8830b12b616c42da807f051208146378145072e01f436b862b0b5e188c2d986cf0bb600944c789db121a0a5c35586af0e823db43078c5304b22ef4060811921f1176e0a283970dca269c97382978b622c6c386867300fe16bc58a82890b6a08146378bb113b6243411a878f16422f6476988d1100a3c2c14b85db08f62b624d3c07f0b6216bc2da8289040a31bc03e86d70c56188c367873f0e82263c4ed890d1eda1abc3078c5304b22ef40608854931f1b9497341458c6a1b942da85b3072605140a0895b0049248e606832d18e524369ad8b1e86330c6467548c58516311218cccfd0baa3202145cc370baa313203ed07d00f908c61188d1480fb0a2c03e83191a0d01f62d7807d1629100e217843519c101f603e807f114a23142d890570806175458d48a58b6216d482846a388363372201ccdd0b723182145c28b0dae1b3c452873d214e2ba420188a500fa16bc58a85b909823192201c4030f1e243431a862318be330435186a712460a146428bc6924718cc311815108ce24667808b2a8d47330462f86350c4609fc3518c92921b100c3c988a5051633a2452c11f00fa100c145807f0c56188c2d885b50b661ce435486ab0456031c10090fb21f2009473689a7046332242ea8cf280fb0a2c68a8739046201f241dd16323651ea680b8b2a84630a2c31a8623044e08ac6348ca30462332c13f86a384ae276a118c28b19ca34241108c87006608ac651822718d2081c216831b1d2a05640ae8c1d189a2f4408280af04b211743d4407d880601fc03e823105bb045c9a642318b6201fc2da82010516321c16e811704620dc216ec07f0c5618d42d8803725862432118c6230c6a18ac02b82dd107608c413f407d851601fc08b934d06e216d42d781d900fa256c02b407d999631a407086a300fa2292486c923134e079c4864403a14e100a452cc8517a1100e2018b1f05161ce45a78ce51a12130457447fd84562e4a3a3cd1519ce16e463546bba1163132201c28b0b5e34546738b6918d50c2e1a58a1e851716bc2d8828b1e810b2e31a86e526c50a2e39b873b05161b5c37185b1007200f44d384f712f23c144c7428b86161cdc11786d70d9e2464185873705960a2c39d85a286974bac538430b85161cdc39d85b100fe16d411782010c56188c357849d20ae0c2c740807f0b6200e449189a7121a42140f3898f1906300c2658c7c86171cdc145862b045e188c357849d0c6a336c740428b85162c32165c5af0b62427a145c28b0e6e1cec2d8807f0b6a08bc100830b0c5618d415f82b70dae1b8c37286cf20ae417483990b102c6149427882ca86170a2c39b873b0b6201fc2da822f04021b5c31586e30c6a1b9436786bb06161a9415c8187030205ec3a3834a86171cdc39d86d70dc61b94367907302e60594185834b8a4a0b2e4528d1085172c3439b873b0b6201fc2da822f040216bc08b83710696287c165907319120a2c7a086a5194d0f0e55183b514e10d2e39b8cd900fe08bc31a83d7022e2ce41b8430b8dae1b8c0b9816b09e90b2e1b787370c5616bc31185b11e820c2c35780c505950c2e2d785b11e820dbc06182cb92b627f20f8c80104c901fe03f84030dae18ac311878f12b607c435593551cd507c603f8f5f13b6256c2d785b508061b3c3c78c1b03b218ac31181f10d5e0b2c5b180c126bd0b2e3158623080601fc3c781f10d5e41f47af89db12ae25644ad85af162a16d43678c1b03b20c9c36b874106161ff40899167149627f40e0809f0936317c62b8c35158e0fbc1658b948617100c311807f0d9e1e3c36b85ed1ebe276c2d78b150eca1b941a58fb7076640841e18aa31eba0b667c4926b232507c620185ed0b5e2c5403f8f5f13b619344ad86cf0f1e188c3b283970dae07c452582d913fa2d8c1854e418b5e16d49a84e2f978e116c66f4b419872095c61e47fd80fe07c6311926880ff39041cb8b210b5e2c54324895b1c5e01fc0f884030c56188c1b3836b13fa1cdc5258b4105b30b0416e82d913b6287c0e08f89046a1ff2720cb2112b616bc58a8e2f00fe100c865836706d627f45258e4105ba4372720c07f1c5e1cdc4ad840306d627f4590862b0c462d06357849d09362d02717c07f03e216bc717831b1a0e31a458a8a4b0382276c590807f1c5e0c6c68384030c6a188c4ad815d1d260a0458193550a561e4c5864e2f83e218d43728ccb1c8238bc0a88393164249e45514e2f83e201fc6838c69199618d43118e2e9c8307c4665807f0c6a188c18e8b2118d2316c717cbd1050a) (ReplayFast.packedGroup 6 0x27d66718a59185a144431986e30a3a16bc31185b50d9e29447af8fdb0ed607740ac8c5f188615cc4fa4a518c66188c5a7846f0dc6147459549f5972e29440e089f4969f338c52c8c2d0a2218cc371851d02ae310c2b98af894b329640a88bc694b3267c5f48ce30296310c2b9841d18f24a2252bc5732315267e01b80f692b3131426388c799ba222e2d885b30841096e129825d04b6317c7208c9290d7087c1508ed8907716bc2d882070436085c6728c930d4a1842406c5850a3920262cb8ce6900f16bc2da825304b23eb462f43ff8c66188c13983fe8f8b028497b46dd898a16c42d984cf08423372351c591094919ce7c78cdc8c331754672440b84e60b821ffc46716f90aee5f483ff057631ea1ffc0a90b6216d410283f10512201c63c92f685772fa402d802f05761f3408380a9004e16c42d9820d0a0a0ffc3ee8c792212439420e8cd319c6106c0c28cdd181e102484443ff820e3a2a1f8c5b10b6a08041028e65070a081c14483f085772fa4050805b00e200bc2d885b5001a0aec2f8817702fe05946078ce31886040420e87c10f7e2e143fa840b18f6081414483fe883b016c2d885b3221211f4351440b804e102c6588153214e330462f825d00e5102e3e686d70dca1b742d886cf041a0cb40f6850501de1314205841d19b917c60658c2d019a303c2edc0391c75169612e81c283d3083419681e887ff2fa405092f70f8a203c2d885b5040239941c2820707e3317c9948c92857718ac31a83f1057e0e1415d43f197d2334c1aa80cb0b6216d41028c7b07e2303c0668331185a23fc85f43f1819601c401c8e3b0072032c85f43558b6216d41448291040a31ea1a5c107059302bc40682c8837f028c0578be2828b18d431183f0819f0344603407f8c5618d41a4407d86aa06fc06783b300fe18ac31a8a1f028a01f41a4c03700760afa0a2c62b0c6a16c473290b3056d01f62d281bf06920514067807f0c6a16bc31185b10b6a01f4194834b18b231cc85c8808869706fc2ed8aa306aa287c2d286350c460ec473e85a5164216bc58a8649037e0d2c525407d8b4a2c842d78b150c9206fc1a48a4b00fe176c5518355019e0ecc50f807d195a0ec41ff834b85820b5458f8e131d7a0d2a1ffc62b0c6a16bc31185b3056e0a04339808b19760ffc4cf45db819e0ecc31a86e51d310d560a280cf076618d43728354837f051406783b30c6a1b940df8355876a2a8c4ad886a837f287c2d280cf076601fc31586350b6206fc73282b7057e390416a82d105a600dc1aa905f00ad06fe03e86e50d9e0c942d2807f0c5618cc31185b10b6a176c01d82010ce60e1402983550d5a057483e81bf21a9176e06783b30c5618d415f8037118d16960a280cf076601f403f86d70c5618d43678f5f0bb617c455183b512b6287c39f8673056e0afc4ff80b90b4917c62da8f5f0b5e033c1d985db1d0e0774367814500fa01fc36b88090e7e17b42f845db8bb618641d48aa28c33033c1d986350dca0e3455145db8bb6033c0a283b51ebe0ecc03e862b0c6a1b942d786cf143e1e3c8df932e8be3315c63483290ce6314a2edc1451ebe276c52583991115169636b86cf0e7e1d0408c89fc828b01fc53840cf80fe29c40a28a1f06ae033a1a5c5b116362d3c2ed40cf8b622c6c38685af162a295c59086eb0c921d2c06782c106960e5c2d28aa305de2f6446888cf119222247928e590c320e0c11b89db05aa2c7c5a7868c87bb1b5c2d785b10d9e395c39f43858b6216d410f820086af20ec01d8356852f0a5c61d43578c5618d41e48f2d1075033e03f8a5907ba17c41ab8a5706960e5c0a2862b0c6a16bc2d885b5162a2a8c32486eb05de033c15c82010ce6081c6518bf706aa0e14343805f2129033e52c80cf149618d43158cdb118f16d42d9809b231d0d5603e8c66837f1a1c03e86d70c56188c36781bf06aa1d04357860f124120ee372883a8be3033c1a583a114950f76067834b028a16bc5258321162a231c1ee85f0918f16bc58a907d219917c683e815921150f76057821900fa16bc2d88a4b16362c544ab8959169e0c842f88f2f20fa041c4cf435794ae2c82067ca59019e18d43158cdb0dca20ec551435580fa1b5c367873e81ef16d42d9806901a60092067c3730606296452b834b00fe16c41d880cf16de2c6c07b862b0c6a16c42d98e6521020ae415b8c87065a106c0c0830a819f0dcc1818a5706960ec40678a59072e01fc31586330b5e188c2d885ed16422c545a786ef0c922c7c3568bd9118e234431680f7037a09e42e183ed21a9033e06785ed00fa1b5c3678b4f0e7e06fe3c98b1e819f0dcc1818a5706960ec43a882eb072e16942d785b116d21e4c5b7835506ae2c844ab8b1b162a256458f86ef0e1a19245ec8667070a234446788c90c5a3c2c4448f251cb216fc2de85d70d161a340678383037e0f7421180b3047a2e2a5b7c07d1976420407b4b6994ae0d2c1d8807d0dae18d431186cf0e7e4204140808b16dd29660a28a1e94af0d2c1d68a5693ff27fc8144a5786960e5c525888b8c461b3c3b18f5f0b5e0bac58a89db0de619343c78b1f169e222a339c5b10b6a088c100434b828a4d741a58673197d20265258b79162919ce03e8cad0ce6202460680d102d606047628c3d17ce016408389a78146244e4c780909013202403e8cad00fe)) (q (ReplayFast.packedGroup 6 0x325437186330a4630a407386d70a7615cc28884cf09f62e0c2c88ca6946b02bc45281bf013e033c01b80611d8a032c31586350dca2d6c64f817d030e30a41ca8c91013a0adc31a85af0c4605740708c8f1d1e0ddc62a827f146a2a9c0e089c496b715cc0cd87dd0f92422426284cf11163252067c03700c2033c7624aab815e068253ec4250f55296621487aa94531f7c0cd49f58b5e16d48508f9d10b125668a787a48c2320ec20e9086840316bc2d882cf0c2107fe31586350b6216d411081ff040239dc19c80c71e9d23a65dd90a71781231e01c8a58914b02bc0548bbe90bb04240808c16907700d40198c7c904703845b2481da3fe224a407c0b1217920260669098900f1b5c36787428dbb3104339c2a520651866319862308d917c609790be80ff41f403f45db8a22133c3ec45538dae16bc2d886cf0b2e125c2c98f410e8111662d785b10d4a395a20ec33d11490aee68a8d0f1a01096e195911281ef306407b84c70992304207bcced099e305a03fc07f185a03dc0a58c4281ef0aec671807f185a03dc5f480a302a605446608bc704b6016c20e844f9f8201ca15dc07f185a054436e407f857601fc33982bb00fe176c30c80f717d2338c28885f10dc618cc090852300be188c2d88cdf08ce439c23c85530f7e2c8c5ad866f0fae063c0ae8459089e04ac1d98cc106f638d22f8cbc701ee04842f88be900be1b746718511083a40e409446dd978e03dc5f482bb00fe161483c8cdf1c5e337423b8fba81ef01fc15d80f719c619ce2c38ce681ef201c66f80f70162202207bc673181e1b7401b80f7185a01fc2b68b73101318646214673900e337c01b82bb00fe15b406881831d8a338c02c8061178e38bc05680750f76217487b8672900f0aec03f85db8b22339a15dc07f0ada338430c8c430212202461685db181e033415d80eb0f371f2494445db8bb601fc3cd803901a23b140308be9100e186462180a3101230b403f856d19c204240cc87dd18f23e8c671912108fa231a2edc8090c32310c5e380a9101e303c06885db0f361864404815f0dc6310c5e380a9101e303c74a831b196220ec3198c2d0a4618d479e830301a201fc2b68ce1021206643f0881f006e3b140c18ce30302026c4ac85112242334c1ae8aab076a28a2407c809185a18646218ce100fe15b415d8b729013338430c8c43021201fc2b6899f02a605445f48cc1178e028c12d805b2121201e2c58ce68f37338430c8c43021201fc2b68cdf01621e6c616899f02a22fa45e38e2f211e45223cdc6191886337c058807f0b363384084856d0b6216cc0cc87dd18f2157c2108cdd20fe2fa40c18c0f09962dca30cc07f0c661b8c31181570296148c2378c2d0c3238bc673858f19c6144455d4619901201fa15dc4c50996231a03fc61901a2043415d807f06aa3a4c40e4619857601fc84243f181522dca1aac6d70dc600e401e84f680ff0aec26289f50b6241e426f8cdd210e303c1aa803700762fa463d83f118860404051861919ca10a42ea820f11d21e6c03f87c9185a033407546198e6a339a1f8c6330dc6052c2918b6886ab0aec4fa84df181e3a4c08c84c5103a032c5b48c4306aa04049574355857627d426f8c0f1d262da4621880714fa41e466e86330c4616c4407882306aa2dd4595861908ce11bc658815d16f233021aac2bb13ea137c6078e9316d2310c4038a7d0c461b3c3b5835502ba32c45e3832d01520fc463d4b698c66188c3678b6e903b188c76280e5202e3f6c595480794fa0aec4fa84df181e3a4c83c8cdd023218cc2d786230b6216d42d986cf100e33043b58b751656119c80b846f004a030404580cb01c2015c0ee881d0c33229439d861918f529f631182bb13ea137c60786cf064e201c3b58cc11d26046431985af0b6a16cc5958467202e11bc01280c10116032c070805703ba2d8c40ec20718be32c4182881c900f0aec262815902a605746218c2d178e040405480cd00ba03a486b91390fb10d5631186cf0e721d8a15dc9f50c661b8c31a86230d9e0aec01c80d102f2060c762806f010605742918806857716c42da85b3181e01fc61682bb00aa045c08a8119084232c48368c4319c2337410084cb18f60cb42be8a7c80ff27d436b86e501a6267c098817f1d8a2fa4669803b181201fc63d8355066223fa15dcb690c66188c36782bb16df055c0ac846f100f1dac59542bb82422da44fa86330c6a1b9431186cf18860aec0ae8cc107261dac4038b6f08ce2caa5c5c0371ef12dbe4918327020216c420f8cdd16de06645b987e10996207c6708b791962429c452873b215a21647f18ce496f30c9c08085b1065a20ec63d83611cca0c1462f4b6f8b62107c66e8327020200c42be8ce119ce1cd439c8ce5196210a410d832d18f63be473290ac92470404066908c90171f2449148078b6202c405780a319be324c5f4841f006e061c66e916d19a6433c672837718f6175454e42bb98860404066812113ea2f1c0af805d01522dbc15d80e921ae1f2c5c287d700ea14a409442bb81520c9c4038cb1065a0aec63d880b07e1201e4038c9304564d3215dc32706560aec0c38cd296df18cc311846f178e040406690b721261ed42bf857d0f9a337c6708ce701d20c9c8b48739057632c25b4c1351e012d3e3538fee94b303447624a5186ee2a623fbc7f71041) (ReplayFast.packedGroup 6 0x38462281c50982312415b90a71d1e0774840834d052e3b8c1458a7715150ade31186cf0ed618d413f8c35168227ac2c88c4e838b30f431a8623038a09fc61a8b41137a27bc1cd89c4838b1b5c37285af0b62429c7479081069a0a5c4628a7a837f16d42d98b8a81bf037c05582b7210a222c0e28c95180e3274265807f07da18cc311846f037d07161fc82b7210a222c0e280cf013e01fc1f685af0b621164280830b064e0e142fc8bff189231344628c4509962e3c853908a8617140415b90851116037c05080cf0082011403f83ed0c6618d431186cf061600ec29e886b17b62f5c5f88beb099603bc3e9886f0a06429c0ac906906ae2f741428be708de1dac411825d13c50c2e28083f908b20adc842888b038a033c02080450086027c03f830b0bf2312461b88c5188a0f6c2658413224a212c00690da8bf31164674822b0dae18ac31a86a70ffa0b947af90b124761e52185c3f908b20adc842888b01be028406786d70dca16c45ff8bd7061605bc1a8817101ee29fa280c3f908b20adc40343f9856e037c05580a1015a033c6238bef193621ac6408cf7182a1b5c37186e502de33541a88171066233ec27a84c914c90ade15b80df015a02ac64d80a117de033c623809f10d6320401b811d182a01fc2d785b10b66106c7938057196e4ccc112822d065a318c67e83190b722a2215bc1c5013e01fc1f6863321a9071606f80ab014202b4067807f07da18cc31185b1038a0fe415b8593111616145ff8bdb18723114625845910d6133c22e88c508de2cd215bc0ad019e0ada1fcc2b70dae1b8c2c2905709f50ade62385951a01071636b86e32106037c05580a1019e01fc44581c5083a14041fc82b717fd140603f85b118922fc464e858d08b221ac07b8fa108ba2cd220ec07f07da0ffe319862308dd0fe62b680ab0142033c020804500fe16bc2d883f917b630e4622845910d60f6c26588c508262cd45c7884307e6219c28043f980fe0ade2c680f7037d071644580df015a01fc1f686330c4611ac60a8ceb19ee132c67b807f037f11742608b2881bf037c82b8bc881bf2ed40678bb9013e01fc1f6863301be133c2658bcf179a16240e28bb3014e43545e540df80fe0f6c5da80df1796029c5d9899f176e033415b8bcf08ea06fa15bc0a71766071606781711771037e0678bb900fe0f6c5da8041008a037c5d980a5177e11645e8814b176e033407587cb0f9e1f4c41c884710de104c2ea8bbd00760e1410f8e3b2666447c1a98bcd11d2140c2dc92190a660fe206fc0cf1772101c36b86e30dca1b3c4cf8bb702e22f3c27d852500fe0fb4319862308de43c42888bcd09822db2067c045013e01fc05480a3019e037c8548bb308b221ac5e88bbd20ae2f241ed85d5038a2ed44cf8bb7019a0adc2098ff121110ade82b8bc900fe0fb431984cf09962f3c5e6858521a9071605480df01462ecc01b8edf01be02a406780a3176621ac5de90a908b22f4482b8bc90baa18d437285b1176e07145e18393153a0ddc0c08bc4838b037c05480cf01462ecc4358bbd215211645e890571792175403f85af0b624d4c5dd85b9161d037e05882b7019e01fc2da85af1f3a318c0e285b919fa08b4407803700c23b1404f80de838b02c42da80cf0b5e3e7415b8c63101e21ac640803700c23b14065807f07da0ffc66286350dca107466a838d038a1fa42fc88c7182917e602083311fed07160d78043013e16bc36781c7038a094c1cf8399011a4614558441d819e0adc339880e856f16d406786d70b621b3c22c82b70f1a17e401d88a70fca10743a147e5832a41840c445f981460adc3c6905717d601fc067845917ee16d42d78f9d17ba16e402280430dae1b3c5ef85d5100e17e439e88990d4e39a43fe825322fd1e3605182b720ae2fac03f80cf08b22fdc2da85af1f3a2f742dc809f0b621e345eb87e517be17544d18f2726662f941968a888f1b01fc05182b720ae2fac1ed80cf08b22fdc2da85af1f3a2f742dc8045013e1b5c2d880390226015c10f8bdf0baa2d9c3f9883f2432113483384a322ca1e344258bf300fa153c20947f3808a010c43e47e580760e147939332837f010402281be856f0adc01b8061025e3b1215bc03700c23b14067886b08b216d42d78f9d007e027c37282b7013a0a243f2885520ae2294065807f0c661b8c2d88bfd1802300c608830b035e0f6c7fd8a9d0a4620c43f948a580c2231a42ac0cf00c20adc22c88c7183920c603f802b0b5e16c40d785b90f3204945cf42b780c2027c15b809c837f06fc07543bd87b6103a15bc5b5019e16bc7ce8061006e3b14435804305120a9441887d1056e1fe46138c25077a44f2418c0cb019e21ac01b8041013e422407484c5111620c4198832d195e08ac08b8f2a9063032c63b8c7d0656437c6388c830456215215bc0cf054a0a24030815d006e3b14065886b0b6a16bc7ce8045008601fc3e887cb0f921f5c41c87dd056e0ef463b8c7306ee066c09581270a52149c00583f4877b027c198832d24fa32ba15bc8310ff20ef415b8c5d227a31da1decc73227a316215bc3770779096e90280e8837f1f3c423840e819f02bc0588c9b00fe28d42608c9d023222940df803720c2027c06780611d8a032c31586350b6216cc04e841b16b6327c2c28187094a324415b89fd03fe328c12d8c8c96b7))) (q (q (ReplayFast.packedGroup 6 0x1c960778e4b2215198e032808c8a2f1d3c972445f865a248a189c725113506ae1fc8949127e145c49b8949035625442959259127506ae38a86f7260225340d589451e8e1e144ab845f1e06237446d8889102a0c4c2f686630c8e43444754663a59e24ba189d0591d660c4c49d852712650c4e1cb802b00fe00a436382e90626243c18686f51265117e2a3892e83574c044a686f7004e00a4015864103562234447884f1002216c97a87670cc619841cb88eb12560994247861d08bd216e980894d0356210445788851c6217bc32086670f0a1a2c4ab85711e05145e49f8517128a239c42d81ab12a24c044a648e791e224ac4428e3111e6239c4a848f38cc24c0497a894d0f0a4bf44ab48f18a6e2544980894d0bde4d2c4974517927e23c44a8865b0a2e255c3c292f48a2f4c044a6851725f923c6473893e8a2f24bc28b88da91cf14d4499451790c61c2c2a1840d028e24ca1fcc3f90a2e14bc499485f8f16397a42dc029005619245f84787834e4c5a38ec0c10945170611383708a2f0fe4499893b0a72479c49544c38e224c2a1fcc94912a2170449990a3005200ac1fc86270cc6195432d88f911e223dc378852d1efe17bc47a8885111a1e1c7158e3110b6217c47d88f31e06130c28b45c192664c043c890a30dee009c01488e7129a24ac323852d12763d1c3b38945072e3dfc44788010e3a099411b8924835719042e041a9835206ac02b48bf917e3b1c760489b9d124712408c89b102113361dd8be28987131c26684c28b8300a401585ef0b81170e014802b0de6170a5cdc30d173609925f8c6eb0b852fbe081832b17b2443c73a4bed951e0e6c51b4be9819a049a102c2050046106a428c70b081a19c42a4843d095e214423f487d97d2117443e4be99a5611546944be383ce2f8a5f3cd2f04b236c25f2c75524ad2f8e7528ec7248d2f7e2d386f305d622e25eecead12052f6608180e894fb00d453e4bd78e9e3d5252bc0a914ad1ef601487bc97a31d3c98c4b79a0fa2de25b2c48916c9037e01780de877b108c1de4bcf841244f251ac71114692f3605188928f070f343c14a278cd2289a192c6fb0649158e2b18fb48d971b3436786d10d960c7a09cc65d02712f26382926c9747091c5d14bc78e9e482a5e2c1351d992f0e1d59044978300ac8764bbf8076431a5dec22d14852eee873857923fd29f60588a7c88af115c5b74bb78f3e209c176900f0c2a0e0a5dac6f71d712ece37b876a97630ea482c45fd976214ac2fe4bb192fa14d44cc4bad899635725cfc03d007212d48b84b979aee11dc6bd4b9598ea140a59bc10922390f9e05d84a48533195c42a8b8d0b6202145c4903b05320f9c82146078c0e2cda002c42d098200125c7c4cf16e51e76019879d03d525660138958903b028c40e4b8b8f86211c049800b081d0c46110811706220dc25c1c11901ca1bec7fa873b0e5645141f2831e96f3046428687330e561cec899831f1fea12dc8a249a9823a1624286872b2266135c18f436986d23eaa47cc9a90cc623e236ac7170e85175e2eb86d508fd2dde12e807896df02a488c4b6d885610cc7034b69a2b23d325b3c66b1112214c2448f5296cb10e4335847e96b710b41fa4b3580523e52594c10501d52ac613e8283036a076a552c7931fad2a2e24c8f569513015c793822d0e7d29ee063916d1e4e1cfa53bc68322b2473c82691c694a7194c3058fd0949f138c41e80210841293600e8447245928d63c5930693df11f46eb49e385863e2a4e2d193038239645bb49bd9b9e34b412e8daa852708e414948e98cda477a453c6f7114b1dfc44cc6210ec514f6326853c912b1bdc3c8876690fb116c6e948578752212e32a86f70f1e1d92418c39b0c3f0ee442544518e0e20c20f8c45108ba07c430f48558cf64d1a425c239237920fe1ce8770906315143b746dd85d61b723f9c7090fe5208e99f8f02901f237444492b88d1b19a434647f3846e22523f7c7130c0a1cf23f2c6690c861aca3c6c0311e3d1c366778e388dbb169c79446738e224c6a2fcc40d1d35113e02d80a1089e4bda29ec5a7113e1fec6664501883613ea1fcc79125e90d5e39186fb05e21b1a185c03b006e18ec31782be856f452423b8856852f02ec251428b82820c048d941f3804e00bc84b41c58bba07cc7a540df814e44ea040c70d17d900fe06780df007e055c5ff403f81be033c03f83ed0c661b8c31a86e50c461b3c0ab815102ba308c3b58523187a0e4c0e2803f188e119c053845517b606fc0708081154a0ddc36e4081987a02041cd8a8e8103293c2978a4c807f033c06f81570b6a16bc0e28f9d186a054461180cd0dca18d40ae8393187a188c367876b007e01fc1f685b108b21aec1458bdb00be415c62283db056e0a5c6278081186e23140d78a9d07361fba040c6a70b6a16cc01d8385004a4ccc04087fc856f16bc2d885b5175a062445388c4852f037c0ab80cf02ba30f46278151184607141458bdb00be1b9431a83930dc618cc29186230d9e1dac0208c450bb6312c2c58b2b0116208a145c5b50b5e3e7403f83ed02ae116435d86e502a218d40ae8393187a188c367876b0b6221ac0df9057118a038454e8a5307362eb20e2c0df02a2033c0ab86e50c6a05741c986e30c66148c31186cf0ed601fc36b85af0b6216d461c80a501662f6c62381bf20ae) (ReplayFast.packedGroup 6 0x3a666dd85d51bb53a4604381a502bd3a3e31092b49d0f1cfc744831e9d0327441cf8a409cfb39f44b48529133139f64b289a10a6226423b3c6f70ecd39e605f8a8892af255c5738ac50a5a2c0273ac6fb06361cfa735c2171df1399637b8e63875a226a72cd3251bd1392e77d81289c6b4bd45954e2f81722a22658ccb1156a122c55e46098c12015a715c5df0699383e29a85271601382618a86e89c0f1e2c8054e058df60ec2031c0630119375e83e8c5a9937326c0c54dd388d200742238f689b9715fc90b4d49888e01ba064cc01055e03224f7c9ef1a91316e311863308cd0506825814118b5369e06892909897312c55e8d9fa5aa2ada625cc4b1616349e29c8ade989714cc29b8ae6988b01342864a7f8b62312c61d8c4517fe30dc46284cf065a29fa68ece931655311e5b68d9f16590f961f29144842b34746938da7042a372a607c22d181d0a160838e9084ef188c31a828484d309a413b863c97b71884930407780fe23145ed8c47188a01dc5dc4dbf845a41226dec529160109ee498848b128509ae13d826a9b73189c9034db78c8619045894dad953a17bc54d4da9961e2bbc568885115f5367e21784291c0935ee6198ad69aef190c32392b6964b2c945824d73958a123c5854d6f8dde240a692ca1d0a622852136c26d05c1337e66f8d249ad7383c2118e089a7735ac69d4d1d9a4e34726b5c101020e35ac3448d7299bf02bc66f4d2599be02cc0558d2496a71aec5a989d29a7b0cac4914c6fa3b631bc7b54d3b8202041c6b7498f80be263a698c0b10062040489d912e9a5702d40308c9a96db02c40cc87e10fc6141453e8b6c9017202c8444d298202498c0cb4d278432084410b8c691b59244e02d8e8b12261f7c16190749a3b31a468e4d21820e441a634c20720aa31a268ec213043636a268dc02b1df125061c58e970a56324a49fc941127e2cb268cc13b00492d0e22a8b429a2302c489446678cce454a687c03b043e015a67ec5050fc244a267dc5790b02378a677c291089d33660588cd8994f32ac65386e8981f00dc60744579b0234b422b8dd499cf43e40464ce59bce13246b64ce3865a0d72670c6fb06da1d0a66fccdf015202c46954cdf9a4202b46c74cd399a634ec0508d2099bb337466f80ad014e346266fcd25014234f266ec0a90162028c68e4be38e2e2f8a66cc0a31ab5335601b80b500ad1a463488daa99a702a40518d1a8d273d2c6ed4691838e36ea309c6930c261a42662c57f1bc118de31b8cc18a6e14ac55d4637957a14c457c43eba3860faa312c6250c6e11b265fc901058623ba65bc683241132c62478489159d32be066909a9947044419e80fc84b3096403d4c9f86da015a64ec0a50156346264dd23b01393256015912c931f263c0494a59806a2962649c9d10586285a06cc0d901f9323e36c873e95572aac7ea87e0991b041c857881f21c5322606084a697df03345f74c8586060d82641c8f9143d31ee37c8e4c98ef02a48984833805620ca63ac53f0a8e2c0a1a1c34322d51f1e23b907f0f8e0ef218bc6fb062e1ba2637c26f23b531a66348c6f0432082c6de4c6f98d236dc1078dca98d3083410d82171b71319e6df820b1b99319619d926698c30d3c0464c5f8436484a62ec21f03f90d66887835898b73dcc01241d79c5246547a5802303ad0026146800898af315c22d84551a61315e705845d1a6531566a684771bb5310e8ea847908ea355a3b1c7850dee1c4445287850dee1c443b1862102e61df25f3c213042e36aa4dec9bd1a4e2f9a620c5071da92f7e5ef88d898731bec2d887212049200638988008b3316742cc811b8236031488a483f846e20fa487c6690f75213632792528f7708dc1ce902e8b8f00dc7954411819a10c448742a381823fe203bc42307b611dc03b841104cf21343dd41b383660a8c01d85c71cfe099c22190ee985b02c422d8a570fba1f7c3e48b851f924222614c11d0a19309e3a58f6e984b1bec7b34c238b521c2c27f84ab183b103445c88611d35306617687af1e6d305e6cf845d1a49279e24389e6982b1c24382870714fd20a62478828981f02e402b4c09807200ec1a34c07816e015a600c03b0446015a040c2eb0101289675d8eb6938b0bb41cc89c4905719b4335866714490b661cc82d8905312244f2470d84ba16e44e943498c5218841a445e58e2618042f242d985da0b648c985ed105620a43a2862d102a0d4c3864bfd80aa1432337c8db0cdd0de61bc8f2487471bec17983a322ad2fde377839b1f652fce819818897e3157c2ce4be38df60d9c39f4be1889248825dbc05106e12e262f78f8882830c040a0838e8c371bd4176861a92af255c56e8b718a622ada4abc52f0a722aea4a6c7230e422f824a4c3e50801251629180d701c924ee02e8126926f02a449149338456089c13e492f88c60ff2495c0a1216924a60189181084e3c4a492c105084e132c281419f8656067c5b88bd8867f15f4084833e921f04142818929165123ee1cd8bb691f34c8c50483b7141523de066812891eb2b0c1618a0c8cbf1e447a3425b8cbe3f42048c2f1064900261058feb0f820244003800904b523ce19580ee91e3033426480ea91cf02848ff87c4911f0ee47cb488d8e26180442dc6f90e7d213e37d873e90031bdc3028b8920764824735873d023e29ea337c66f266d)) (q (ReplayFast.packedGroup 6 0x4d4c52686330c4601fc1f6846704ea386459542a9865a29d213ac6870f2a09b6680807f07da16bc2d886871cae1d1c59242318462268a12dd0c51619085677d846c840745247e087c483a300dc71740b981721c5410140b98172496459540b9949a00243438215006e411c0e882a905420a948e5879501721374858817d04da022c712825b1cf109b63128119181e311a05cc6870f2a00dc52680090172056c0b4846925e612dc0d140b98d0e1e54526800901720554443808b031a36fc272873f04b71b4c37d835a817302e401b862508d2096c38a85091c662a2212dc4e50226303c42741d181720b8404e82e504ea074400e84470802119a10ace27149a0024343825b042a030c08e815b250211a434d8d0f04da2efc15f81a3177a3b8c170426d823a1c54061816b02e638cc2fe8a8884b7002434387950e6a472c13682e11eae09cc12d8efa842b08540a98bd4842b293410a8625169e135c26e817f0bc6311a10ac0090d0e02fc0aa808b25de102c10a8e25009e0f247028a88969f29340a987150c4a062c62384d90bc51e063c08da10ae6387a3c0c5710afe369238dc71b0f0129363438fe10011256614d82a70c790f0e47c83c3190525062bc819892271f743ef87c9170a3f24075480b819a202a479c0cd211123c60518198900302c45dd47838cd22f723b0c08314991d7e83e8b82856f109415b4755875648fa12cc0ab04b11cce3a792348cab1954400472d821223c238fc10111e51bf61048fc480d701ac70346cd8b222d3a2ebc5632455074630681d08b43159c3c145018cda3dc20f8c65103e1107637e876087cf0f3c77a43e58ce2175a18ac0a912b10ade05682b686271d5c8fd40d78e3e4a0a06ac63b1e3103266778dd0801303240ae815324aa0c6c39c872b0e761ccc00482bb11360c4c3128b2a80131a1c1f380c90636471406b80d50032008493f8e950e661cac39c815d02b2054c08f868717aa32747f2849f194e0dc420e83271c920ce46288c2119162fec0808008842b1374272818a8193057406441db961a2b3c2a68af8819303240a9925516561c540ed8eaf0405076e0ac875f0e6a076c66f8715062641f41d682151d2a42ec37185b10b6634ec280807f005642ac26d90871df10c4e3a98e6284071d4c73240c983b604640a992550d0e11a434d862520fa374c78f871502b2337c2d080370626213c39885e311361b9c26c84d70972252419083ab031a12dc0dd888d0192080c4a083271b2a37846f38d811ada15c486b4313a0fa1cd4396831306420c5473d83e517c91686234862520fa1c540ac8f1f0d0e16840c584d70bc6311c39687548bc71cc436641db8d0e076c24f45a189ca49543438e950df60eb43aa85a083b7054c92a8f1f0e2a107470486870b420f9c0ed45a19d2a136437d832107560c5437485a113d5076e0a992551e3e1c5420e815917aa3824343818b09ae136c7f281db0e62178c366d007062a226a2f1cc9d184232f465581031225076e20e8e750e7e471436686f9003e213c0ed8e8f1da6178c1d883c9078a07f45ba4e098d0e054c78f87150e5a05641f387558f2a1d5491e803901a23a5426c8e3b1c113c7e3a98715083a3992789c6f90c1a1cfa25bc7151c661cfc30684010b9212dc27d4ee39eae074477145fd8bfa25fc4d0852f13213c167ad8fbd09f53bee2348ee387c610025eac18909be063a489cbd518a2244c5fd4ed98ae62b3a719c7150da238cc27d4c699ba235b41958dcc840b177c102421598d20852769c6651b7211ba63acc7525522b6247bc05f11ed3af610b8d209cf70eb43ca4e07855639ea691ceb71d761a3260bcb7d02bd0b4e6918c1685a30b4c16880569b5315fc6d441d183a2096a6d4cb0d13a22a649518a68982b19a460a8d6ba01a1a3a669c6410c8e274a64dd0ff1b4d213e73a8ebd238a0084200482b937a42d21c4ce071ad643fc6d38711071234ac0ab815103150e266b58e071d4e188497a90ff1b4e3dec1e6862b0c5e3d64777882b07661c4408c875509fa1a1c7718cd30906213c2f6873b0e623a2464d812102a63bec74783ed201604d40728ed31db21264114860d064a36a46db82e90d1622bc4568841104e16f41c486f114213bee7718d6b1c0e3a9c34381190c4218bc87f8da719a6213c7828c9b8e22062c2e380bb0c1a326c251801d2459213e6698ee31c0e35ac87f8da71d4e18ac38881190eaa1a1c77d80d31e263a3c5c1884f01c93c4e6b58e071d4e1a1c87f8da71dc6334c77d86211e0b4bd47674efb9d4e18ac31786210e221d540c580bb1936128c00e8ebd2459334e7718d6b1c0e3a9c2cf8fe70c424bd4669859f1fce18bc2908b2a9dc704640d3850c9dbf14844ab4c4398864d248ea4ed9926224f44a58851127125062cf89408167029c0598d4c9dab02a403a4e358a722b22669c1351c69216e20085c510b5327664e8cd29da72a745488a9510a22a5a767c13512ad348e22d84551a453b361e88f3a9d8f028c0548d1e9baf271c4e5853313a136f66de8ac48c6f18dc73e4d6b8ac2402a623cdd71d7a3b1a5b6cb6d165a311c6b54ec788d2057c2008e750042471275ec6f90cba3f447448ff50e7d3ae6573852b15b906de0db81fc9d5b047c2864b7596ea250474cce991bd1250634389409d3720b45854c9d815e3272141c6650505) (ReplayFast.packedGroup 6 0x70432682648bf31c2c2fc44d58dce12a4206870b10c63aac26a46558f1e19ec32a4b758de62dd23cec3b90f3a4b12766ce2d24213ae67818ec115a539ce7398b209d5f1d3433b82351dad3a6e1c58afe951312bc5444e7f8586284273dce7b0a9a152c5654e7ba54a2b3273ac023084139ce50e83bb14dd32863278ca088db125c32b846c9c931a0c8be4baf8586284a131c647058608d413149b7846e08e44db4b91876e298210ac5a904290c2e317863b079e2e448df83cf234e0c2a5c8c3cf1c920c2a0fbc24703ed2a365468b91175d39960c880d9031d044608890009cc7246c39e4e57876e299a72ac483253130961a98c249c9307348d34e459f0e22aa71dc6ed0dde28ea719c4191e992a9e37686eb154d38be3858fdf236e404226ac4d51d490c2e225844906160092712c53b07663baa711cdf71aea13246fc4e218d062d9e3228b6687cb10341f24c278dde309a024c0a70091386638782ef1e49383e33f82d5235d38266498b0884eb0ee413a88a89c0f11148694e058c7606ea3f9c5a70de21fca6f9c0230831375e54c8b0d0772285a6dfc6270c5e1aa236dc6db0e7d323e3688c8e857b028415e4dbd841a085c6dd4daf9d8e028469f4dad99622b542438ac28a37146c2914da980a212926d2cb930ffa08b43a14c8199022b9a6d1c05d00be347a6a4c24b1a91366e4af898512be14cc4b44d898e2e30524afc5350a6e257a352c0c70d4a129a6b8c8f720723e8a195c32b17b10b2610882c89ad318042e849df9a2e3e8a414c9df105227ea685c1051a15359e00f80e49a17042c6b34cf1820e04046b84cef8d4e3f8266fc101032d203e4079310984b07ec1a34c158df64092331ccd3182909460818d688393072419240658c7a019412841f783ee0ae20dac663184a06d436786230ed63a6a612c1b50d9e188c3b589c50cc73a4c0da425b9a1615f462741b58cc606d412d8af915be2ecc3308508951319a472a851884b73bf40da866320b2337c5d9884b0cc2096a1d3c3671f0639fc686425b95da2a645868b09160a2b7c55e89d109561c1c33486f107e60e8c52083a71d6e1dbc1d9825b077214ec7ef8a1703ea46821d3c6f10b4e1d4446e88db0c5a3c9467a82ef0bda486c53443a38b4e1d4417691d31c7106d60da8663074619846128efd02660e4494a8e911d2a15ac04e818a8747198c0da8efd02660e8c1d3815f1d2a2df42b5818a836b198c0da8a890cc22eca623cac70a5a2ba2544ca89184314a42998adc95132aec1bcc527156d06d61bc8af7154606d437d91850dff2b1c0efc53315d106d666f89db20b22c543a98a4b0732070457484ff0a6636bc56381df03ba30846238445036a2a247f243799c8a337c67883791b322ae21bcc6ff0f1e1bec3b5863f0c4241642a28379151e2a7c97e88dd1112408c6d6871316ce2a421bcc6ff0f1e33bc37d876b0c4e416409a85231bae12a41bc853315ca2b84564866925fa169c9324379893e1c1c3a68ac3156e2afc97e8cb109fe1bc42d388db06f236226ccc53315b533c665e8cdf109633bc6788d3b947614cc51b4cf1873233aa677c49f188d33ae4e58533138d337e37b934099830bc41b38f830e2e49ba65eca930a662a3a331c4471dfa198c2238aed15322c345858acf1d8223643cf8adf1f3e14e44e8924b1579198e331879518a2111c09a8fed02bd32064e5839d1525198e2238efd0cc530c6123930c8cc7111c3318c31159e27445868a9915da04d46408a41266a312c1dc9243142d327e1b78c9e994f1b4436c873c8cc7111c77e86629907479462546638cc6320c6104c8b91261a8681c88f68cc730c46418c470d2e1a842238757026a32040af86630f724be44a281172025320e2238c311732320609a815f1896038c92180872066486c6d38c7f87ae0622623cc470afa15fc6f94c319862312a628d34f1b4615ec6d04c31a496111a4c7cc3118a11a76051898e8cc71a74060866298c704cc0af4873887a21cc9464c61947e0e7c4e74c519b4a15f47104c479b3615ec6cc4c318ade15cc6d14c219bee15f46ce4c0f8e922c2a5f2cb0b15320e6c5204a898d2e2a225eec6270c5e1aba5eac69723a12efe03f845d08aa2f2a5ddc07f07da022c1ff4b8381f60f3c1a34b7591b62d3e40a933c964b1ee4544c69d0c7929d60608c60949b385c71185d51b9127fe6608dbc938b383c75c49a380fe10bc2118cf093371c8c739497f92fe266c1f98964910f2b9458883f31585213e29c8abc8f3b3c348aa46258a6a2ba21e5c78507950b5e16b901485b70b6c79845d7876e29b225bc1350bad126e3058c7e842b1d343828f451e05021e32b860b13fa126c043821486b70d6c98084b68bc72be4284c52d157912de92c8447888e2b9c56e852b15bd111e7078b0b0a5e2be2205c0fb20210d6e92c800915ca002458480090a4e2bfa18cca9f0772286a13ace3d111d09b632689c4817318b471c4009817200243438275075a09b47af82e11c4a1e1476683dc84db057405c85b30b62106c13a826d0e7200243438f5f05c20a244ff83ad075218cc3118a4d00fe0fb423393530b5e0e5c0ac81531d2a471499980cb070a0c645928da90d750c6642c807f005630c46758c811796318c18c805d07b606bc3ce426d801202e43198623149a01fc1f6846726a609b213ac0090172))))) (q (q (q (q (ReplayFast.packedGroup 6 0x429c15480cf191206fa154c6cf0c4601f403787650c661b8c15480cf8402033a15cc5af14822c2c582830f13a10806100806f0c461b3c3b28c4a840301f403786230d9e1d9431986e304020aa62c28280840318ac31186af20d63a4c4ab40cf857618ac31186af040101be03f83ed071a01f4169806f04b60d6c72d8bfd07e501be2d885b300fa096c21082b90e6a0b4c366873902ba4d4c2b6858702a601bc43588590416302c99980cf0551082e74a8da703023f7a067c0cf1346082c67b406f8c6618d403788c70315100e0808c1e8573054c780862305710fce7af930105cd0b4e169807d04b6402a1c6c15d07fd0d6e0a9891885a701f416985910c464bd40a98f0100fe0fb4319815d08de255a19cd08700fe00ac5968423182232cc617845f18f90b4e0a98f0100fe0fb462d82d30f22255a169c6230c560b4c356807f07da316c0a98f0125ea0aec0ae8bbf16622cf45a442d380fe0fb462d807d02a63c04311873505734bd44ab42818a3a255a12dc50706b5080603f85af110d06fe31a8623050201fc1f685af05a501f603e81bf100e300c100420b97d621ac41d41bf80fe00ac2d885b5022e429c0df8153133e47741b39051214a0544860803f210a21744458bb704160e3442c8ef8841706fc03f83ed0c66188c0a8846f00fa16bc39b825b12fe17c20dfc1bf00fe0fb4319862308de3c0403e820116564c0424f41bf8402429c03e807f07da16bc0ae87fd0e6e0ae419c81bf186a1aec5a089d2837f16c42da815d0c6a1b941c987fd00fa08043118bb30e6e0ae44b0836720a203840df90a710b223e4780807f07da0fcc10584030f52231a201c07f07da100c06790a50056217477c496180fa429c39b88f90c462ecc5cc48f980fe16bc61e8cc718b2332c260857d16f50ae631a815d214e188c13f86a705711ff6311815d176608040608f01022e01f436b86cf0e7a17f488a43f3953227441ce8b0a867308ac3538b92840301f403f83ed0b5e188c19c815318b641bc5d98200867301f403f83ed0c66188c19c846b20de2efc55e438d84ee01fc2d78bb8867301f403f83ed0c46316c780815d02890ae65dd849e841715f4684420192fe34720a2cbb3165501f637289f5028a01f4403820100aa08a48ee8153064901f60a289f50dae1b3c0a990a700fa054422c827719d21e4c6d2407d822e05148ee8367218242144458bb710ba267c2d885b520a2429485381530ada01fc01583ed0c6a16bc311827f02a2327403e873710b22cb45a9407d828a18d40a990a702a2267c64e862b0b6216d408b91dd06ce414415c90c1210a222c5db885d214a15b4372859d0ac20e340bf8c4900fa082c47c8c90859f01fc2d7896112f60fcc4c4414593ea15b403f83ed0dae18cc31186cf028a1d044038201059e1e442c5845900a608a419c815d08de128a19cc6350dca188c13f8325199105164fa8c370f26162c0a2815f06363a5419c80c70456393c1724339986e05140af831b1d2a421444587371346184442e803f0f22429c2b686350c460a041d88339040e312219cc635028a057c72182dc828b30dc39b89f50b161e2c3c98791214e15b431a815d19ba1ff44488145118e421444589a318fe0ce40708ec499bb18d4372815d0726429c31586230b6216d413f8cc906ce038482881bf05720f5c0c74cc98c6a1b941c9807f1d2a2e646638c2b181a332421684c1195d30de4fa81170dae16bc2d886cf0e7a08bc7a0890b186e057c18d927e98ff00dc0c54c378dae1b3c39e822f08b2429c08b86350c46057413f80c10dae16bc2d886cf0e7a3d0424b8ce697ff1e4c38e4bb799da01fa4fac07f07da1b5c31986230b6a16cc36789f50e82201c3c8879320d62edc830846b0286255a5dbc9f50d9e1b5c3a0879100fe0fb462d8c3693eb31fc2b685b10b6a045c85389f517fe034c4cf8cdd0b36168c072873706ce41447038859214a2eda5ffcd9702be27d66cb807f07da316c63f856d0b6216d40a8859b0b461cdc19c836701c241440df89f5214a2ffc703c55f1b4d2ffe01f8bb790ba312219cd0a7022e18d43118e9501ca006419c8bb71e7609fc04643398c6a188c5ff833903122df4435827e97ff217401f89f517fd36f64938911073625526cbc1530b4605743c88f0100fe0fb4319862308d6255a5ffc26b1891217642e8bfe989301fc0158b2d0f5631244368c5299ef01fc0158b2c97d700d40178bea98ff01fc215842d19ed314e2608b3e989b156c4ab4c379e02255a5dccc35187a2ee43868c4c98070b3c7f282008b33165c39e85990e812ffe624810517fd09ae01980311805082e108820b18a501961358064918b149c4e547a7a06631fa169c74726be274a154c6230c6601fc1f684670b5e30ec5ff86bb05a60aa461b46fd986e2ffc01f807f0056421c3d387f9118a1bf2605cc0b1876040c5ff4c0b8202041c6054d0b89da369a633cdbd18cd33b6211842d19d933c62008e0684a3342c67882511b2d00260048388871b40f41c647c78f8e378214ac67705291f1e6ed8d4d1baa1f1c6c04e2ba29a4afa2f9c5df0be51b5671586d49b232adc56e853115cd15d62ba8d909a1704246854d4788f211d46a346098c12473263ac60118f511c61fd847083b731d40ed4eab8b0210426d6cdad19622c225dbc053176d2ac63328ab084cb) (ReplayFast.packedGroup 6 0x12ac2a2930115863bc446d8863028e101c2d9928b146d16ce52f86f50dba3ddc55f8f4d15810ee655c924f07724c0456143b9956e2a3c38b87070e9a12ac2d983b9141a16d455e85451de213fc46d8863028e101c7148ab50bf22b022dac6f7112a1e4432f8f61072e0eb455f8cd3138e28dc2d386f1183116ce38b86f70b662af444a87910cbe3d841d68abf138e09b451b45b38dee1c1c2a2931111b62364431882709a6039c7b085b5138e0eb42d945b58dee3d8482c89c7198216ce8c98a368b6322f43148bb48b5f04d48d245998f1615847bd459785e23e14602850c868b0d14685432585ea0c922cacf17030a3d622c7c64f0eb9163638388250a9612bc66145538cd6227a28dc121040110760de841c88df2a5c1ce89ce88b3395c54b44218e423882192c1cb06490d462af88b10dce1c8c07d83cf252e0d42201c3b914290d4625c81f506a10ffe52f9331151d0fce09b8d18810317bc04043e58e160f92009c0130d2904460098110862f004c18b43dd802636221d1c013186109a600982688727004c60a4065802601921c6c01312b10e160098b2486b7004c53a435780263a1a1aac013200106ce00981b2869f004c44d434b802626a219fc01306ad0ce600986c6866f004c3644323802639c2036c01300d90c7e00990e08623004c18f430f802644ca169c01320850b3e00983228597004c1a742bb80263a2215cc0130c790ade00986e88553195c81d42818c5218c43544277942a0eec533426b962e286c8ac8b10841f2ebc4e642018a962a220ffc6770f3907de28d88ca83bb1bcc1d1419f8202067a0dfc0711b5d068607d899a807f040c01f41458d0607da07bc58522d1033e19b8310818f04245ca407f820a24a203ec217069501de0578ebc80df193c41f403f841a338a016c4c1067d004e03f83ed0c661b8c311801300de01dc01f8595005a2ecc03e846f22a218da01fc63300de01fc1f6803f009601dc009859300fa435201fc62325ea01bc009807f07da316c01f807d02963c0473e8b59177e258a03ec157002501de037801300ee01f40a693611e0217f203ec0c700fe0fb403b807d00de012c319862308de12943c78200818f1b3c03f83ed00ee01bc3118c5b040200b43b5407780fa01bc1aa803d0072004c03f83ed0b2e163c62d807680fb01bc009807f07da188c97a80c700fa0802063c0130d9e1b5c39e806f06aa00f401c80c70b1a154c03b40c7802615b4037803d006e055c0ee407781ee0b3a037c077002601bc062859300fe0fb4319815721a901de03b8013005a188c5d98e9300fe0fb4595807d82ae0ffa03bc06f00261b5c367858d0b3101be01f8e9300fe0fb462d802d0c46051201fc1a7002500b60ac801380fa033c00981bf009600b435386a2805b033c06386e500de083c1928e4104a616bc2da8f9d00fa004c39a81bf007607fc01e89a300fe00ac0168039007e302c3d285050fc22e1401b861900ee06845df8f8112ca15fc5e541a18ada0682107c0cf018e01f40098735037e00ec0ff803d0072302c859820f134607fc6058c3b0dfa30d2107c03d134601fc015802d007200fc77c41bf837e004c0678cef041d08c694f815e841f01bc3118bb31d2606fc03f83ed18b62caa0ffc1ff0436083c63841ff9976083464341bf80fa004c39a80c7019e01bc2d785b50ada141c2c381bf1f3a17c40af41bf8b6216cc21086e5064a471474a80d3007e302c999838510b20ce453f4013818e033c03786d70dca16bc31185b50d9e1d9439f8459037e004c1928f9d0c3207fc100c07f0b5e08020ffc06f019e16bc2da80c70dca004c1928f9d0dae1b3c39f8459037e00f401b856d03bb01fc1f68d0119e62f4c62b82b717f1004e0df807d002647120dfc0cf0d9e031c03e83dd00de188c3b281dd02320b6c16581be83bb1b94192811920f5031e067807d0dae1b3c39c811f0e7608ac85381dd018e07fc53d8e6d00fe0fb42d785b10e8e08c20eec07d0e721cec135827700fa1cec39c90a700de1b3c08f80cf0dae077213bcc4f0c56188c3548d151a0215fc4ce41dd9cf20772135c07d0e761ce403f83ed214e00ac2d885b50b6615b428384210c2209ac1b390511b4e2164627803f08062db2135c07d023e1ce4067806f0dae1b3c8e2927f01a639e40af41dd84ee0772100cd9b12fd077603f85af199e34545e9870d18d5033e03786e5019e09ac0ee832500fe0fb42d785b51776405c07081d9009e3b120eec0cf0b5e16d40ee80cf00fe0fb462d83ff00fa18d4311806f04fe0a040a88f010b222ecc10041dd97760772140c06f04d6033c03f83ed18b60ffc060807d0c462ecc36b86350dca1b3c39f908104fe04640a88c010726405c5cc88c7187a32b46158c73007e117c606426b819e01fc1f68c5b07fe030403e862b0c6a16bc31185b10e72047c39d81ff0d5609ac1b68c9f129e251c4a585c719b617bc84e890084d7033c03f83ed07fe01bc3118bb30c6a341c13f81511e0209ac683820084d701f408f80cf00fe0fb462d81ff07fe18d4311806f1a0e09fc80b88c704d600fc372815107261cec8508739176600ac2d885b30ada141c21089a3189e2cb45cc8101181908064e282b8837f2e6466740cf80fa033c0df806f0c462ecc62541bf8c661b8c3c885870501033e36b862b0c461b3c10086ab0e7e)) (q (ReplayFast.packedGroup 6 0x1f7c63c8b8502a234b402d9149221643d4226847d1baa3ef46ed42439b2a04046f0859f1a221f7c5c282431b0205f46a6914b0c69090e6ca81011bc2167c29d80b10ada048431190d7048634b428a8513055a02c45b990d70e1e131406681011a221f7c41c87dd0faa31e427e8ca9194a41fc02f881d1f46376c26881270cf208e47a5841910ca21841778dd507b2227445c8455085616ec1fb42ad9a9a167c0738037016a061c6e88c69066236ec1108c9684873654080801d1bc234443ee87d50ada360405886231a5a1f8c2cf803111ee00046a68037016a18343d58207192d00766c080cd1b2a16146f38511003a34b452b805d1c9500762c280e71956007402cc18d031640cc15682b3059500766ca8d810b0a379c35180c10202090c046801d00b210642ed8dda848715b46ca8d810b0a379c38e86a30182090c31e8b8f1bb600f448d463d9b2a046431e42438b0a36046ca80e7031a16146f3856d0cb2181c20f8ddb171e133c05182431572353409d92868d4715b4262879b11e51a5622d86939f7201d2342c51100ba4d0a202c57d0d0a34b423181511b023d2c6ed84270996202455c85390a5a3d6c8e484050a463d1c5c346858afa042405481990fc23c8c7a589251bb519c6084857d015206643ef86711baa1f743e4802700ba44dc22686851ada03345b990df098a1a4a342ccab1c0e034408683a50d0a139c276839301c91a16068810903321f7463c87e1030a37440c180db1a9a2cb48728dbb194637348bc8be71f5237a2338c42d098243f2097c1511bca15f408481951a5a02a40cc87dd0fbe31e45c28671025e379c2ce86851a9a016c885914921ea11f42268dd5093e376c95f925b0bb904be6968de5021215f405481990fbe2e143ee87c902f205f40bf8d6d1a9a3744097805b1b9a43d438f8dd5040b13142658692825f34b46f281090afa02a40cc87df170a04bc37d820502fa353402d807302a60c744de42059ba219c46f281090afa02a40cc87df170a1f7463c81951bce16743428d4d0322016c473910b2292439487a828908fa11346dd8dd5093e376c19e901d040a38aa342c1751ada1324489867d889a45a2338cde5021215f405481990fbe2e146f084312296031c6a6817d02ea3392097c12f246d18f605880a31bc2171c6a6463582a234b2306c431084a10ac238cde51bb6375426d8f4a88d7028c1f9c1831a990e9621684271baa376c1f08fcc8487028c6a682b32065088e2b988f082771134116822f1b9a08a46d582231b76090c6ea845508ba3784696813b074a39a45144243889a090a1d2cb7d02ba094c6e783050385090e3068404835b060c6f3413b8ada45a209bcb971a69035606a83a50c69035606a8301026e3cfa06ac3a501aa3b943328759027638dc1c686708277022c1d282431f5e06b406a8eb11dca199409d8471004a49041fd8fe108d506b61d280d51d62090c4488ee5044a022c54581ad1d1e057c1fd83f288e304dc09d863d004a1a642384671874a035404582431f5e3ac477292e7060218f434c8f568c7b3e4c0724637948214d451d4501846a0b0c28045098a12292451d86370a5e28fa31bc509149228ec8f386368bd717ac42f46378a7228da31ac1331ff9142628486338f221da2284c6f7147628fc3c88e9f0a5a28da24bd04d23d511b628387930553069c5f841558f26125c0aa860f0552141c620855f0a1206a2154c7932146125c15481550bda1e1c28584fd034e479c043929d0a7624c44aa86350c6611b231ac9870a5e25ea319c671081a230c25784ab15b911b64c0852f1329119e388931482ab069c5528793092e36fc23680bf0cae119c354867f02aa013c00b840114a609bc16f4155954a1e4c24b8dbf08da02fc2d1850b1a1e167c48d8f2702aa1c5c60d86d31a19055655284970f26168c2858dbf08da195c23380bf123608947e8840100423c9c354867f0c6219f490a80e50df62ce473c87a702aa4062315c25b260918a6342877e8c47116c89b4045808a066230ccf210a3d185e1bb8be88c23033419880e88bff0a3c4d345f19a8a0cb469b45eb8a0e0e222dac74b1941163e327858f11a60982284c0391969102e2058adf0f0a3d0c2b385e288171e1437b88991d4d0ebe8058f848293052476643098abe16d45b085650ad214ec2f885ff159e2c245828c0f0b4e10f437b83af13a24acc18488dd1482102c44043af875e2b7c8c2850886131bcc17686410b4e08dc99f839924ee4acc0e085eb11023c0c534881706120ecc58380fb184917fe2af92728be32be42f8928b181d102e1d9840b218517c658485f1148217fc82d850915bd17fe5b0837317ca17fc8618dd71616456437786430f462c1a2ffc2ed03fe4c4430b88db11b223ec5178b7f095a1bd45eb82150e122ea48ac8a848be329045b082ed159e274421e82370732191c2f58adf14ee12b437a8bc9160d17ae1b98a171bae09d44548f0d0d7916d62af8569161916ce2ff86df209a45321a8c507034e0d421dcc4b517c23b0a197cab907722adc52f86f709560cbc55e88950cbe3d841cb83a9157e271c3f98a8e865f12ac52f930115861c1c3a685451de2237446d8f0b10c6134c0a384070b6628dc1d685b5157e169c3788f2505d20bbc1978a8f1d9204cc1c88b3915823ff4318871323e217aa2dac74d0e0e) (ReplayFast.packedGroup 6 0x28c0a088f325962dcc3e58cc50a4e2e145e08b6f1baa0a8c69641419ada003426284cb17fa3792064cd951ada00b41a982070192379c0be817f1a9a31a40518d208193365401681030ae6133c0648d4d02f637443cd871e8193028c11189130c6901a60168d6d0206376c1a980c91a9a05046c0816502ce31a46f384cf08fa03bc3e787c3221601a20a0c0c91a9a35b42268ddb005a033402f80ff02e6374419587cb170a1f5c8a48617038a34b207fcd4d00be00b46b68103056503260168d6d0206376c1a9817102de058c6f38c691b02133c06680ef0f961f5c023805582ae34b2023cd8100ba03fa019cddb18aa11d40b88de6805b081c02a80531b9a39dc113822f019236540238141005a0c5419d8e991bc202c46d580291b7600cc0068cab198a2cb408081091ada37940688b790d9639648e885cf0bce2e9a19dcde1016208bc0a082271b5600a402980551cee36ec0198207001a32ac6628b2d020204246b68de501a22de43658dd51cb2173c5a143159b9a03246ca802d1bc202c411780470282089c6d5802900a6015473b8dbb0066081c67e8053009e04040848d6d1bca03445b1883c805b37341178047028203246ca82271b5600a402980551cee36ec0198207001a07ac6ea8e5920ce3fb422684650d0e4b84303867f2066353405183150836107c1ec84c507ee00b441c8de50f4a138c0808d6c862b37a46ed8e9907b617dc8c183f684cf05446c041eb801a0a8a0a0cde9001a10cc2178de105463752023cdcd0192365402980551cee36ec019822f1bd234b40a0804703d6379c0c2817f1ada36041338435085e10a42384267840e014c0069135062a45cc6f041eb9b9a03246ca8d2d0152089c6d5802900a6015473b8dbb006608bc6f48207001a32ac2028de503d610bc5bc8dd483d7081c6e6822f00a6015473b8dbb0066089c6d580290192365469680a902823be4023cd95001a32ac0238101021235b46f2818502ee0cec0c080d116f2379c6c08da7107a35346ea84c51bb63a640f5847d04ce10520a0c0c91b2a34b405482271b5600a402980551cee36ec0d78033045e37a4103800d195637440a08d4d072235b40c181751bce36042028de516f2375472c81eb0f6a1fb40e383031d29101608484350aee2cb21c8c20700a6015473b822f044e36ac6dd81af005203246ca8d2d1ba205046a680a91bd2040419883911bca43643e780ef0c220fce2648d8102fa379a1c8c1011ba234b4054822f1bd2014c02a8e771b76089c1038dab005200cc0068cab16f2375421787ab0f4a1f3c734861122fe36040a989bc83d734b402e80a921e905060548dbb006637a402d829121ca1f043fa900503d60c9c19885d31d3235b45278de502124ab2064c05300aa39dc6dd82270282058c0a68165029e353469689bd019105060ac8dcf1b02003415682271b5600a402980551cee36ec0d78033045e37a402781571a5a24cc4de805d07220fcc5cc837312764ba43ed83d90f6e0504495816f1a990fce18181c313d61fa4287911a8723373c7a38ebf0e1a40b2159c5db1bcd0ab606c8d6d019a043e0a58d8081ff36048a38de681b30344087800d01ca4b5c0b68c83088d007613b8b02801b003400e8de50212069c6ca401d801a00746b68cab034e36540838dcd01a2036400681a71b2a041c6e6801d1ada034407f80fd01bf0d9c74a40d989ca006626c8310801b00746b6856d055a379408981a71b2a00346c081791bce05d46a688f10fba31e409a801901b243fc06f81ed9cf62c0c2a48af681bf442c31a4019803a35b40068d8102ee37440d38d9502660ab46f281791bce15b40ba8d4d11e21f7443b8c79014613144c980fb1bb611f404a93230aa900362b681a71b2a0ab46f2800d017600646a640bb8146277c478400d855a379400680198a0e00746b682ad1bca037c2c28de70a22044c01c80bb01fa007c00c91a122de3bfc0f640bb803a35b41568de501be044c2e38207017600e41938b63034e36542b68dcd1dee066a0f6ce7b160500361568de501be16146f385110242069c6ca801d1ada15b46a6818f00be23c423e87dd1bb61f543f884e3083e449c09485d3064e0d0419d800d1b76319c0f640df834e36541568de5003a35b42b68de10b3e02c468884df0fba1f7c3f18c79107221241598185030637446a68c55112610647a582890522008c1ec8dd51b76115406f842b07ee17cc24a85f51bd10ace0d38d951bc234443ee8c790162167c00e8d6d1f460fca156c1a71b2a15b400e8d6d09fa167423581990fc2207c70383270b4604340bc8185030636046e88d4d0ce220746968291018236ec19e8dcd232230046f4401d834e0072121c20708320f6441941c582b6373a034c14d1a5900766ca801d038a16140348de51baa157c20241c58486168a034c01d1b2a04042b685851bca13040348d4d014606643f08f23167d01a600e85851bca36540be8d810ce234b481981871ba205746e7839106ee2a4a00ecd95020200c42b68de70b3a167c00e82ad1a9a02ec0348dd5005604640a881530b8e34b410380a914ae117459687df085e108c5c28de91bb63e0488089bc80d30ab46a68069020204640a885c71a5a081c01380a914ae1f8c0e28ddb099e2964489813b827637a20e2c5dd22de172430181c4855b040405182230fba))) (q (q (ReplayFast.packedGroup 6 0x337c6b64043800a36545e68c790fba018c0028d9501462f340218dbb00b21f041938c790fba1fb40068cab00ce0c0c3488b371bca2de439d8e5880cf045c000837080b300146ca8bcd18f21f740518059063a018e8138dcc80b30c9c02c8d6d065a373408b85c080b30c9c0028d95021a170402acdcd020e065a021cdbb000a36545e68c790fba028c0cb80051b2a2f343e087cd006635b43fa8bcf1b56041c6e6831d1d2900ce0808fa4800b03646b680051bce059c0b881731b0235346e8805f00661efc3eb861702b2373a019c0d91ada00146f3817102ce36040b98dd1006601546dd80431bca04746a68291056a017c000800d11261f1404b809f016634b47368de11bb6129420680bd171a2422021c3311a9a0a442628105099618446ed87d10f9e1fe43e1889300863f4c0f7405580760152029c7cb0fae15ac28788f6808f17cc2ef8e74806700146f381671b0203646b680cd0066379459487cb00a6378420881711a9a1f3c3e1805f0166024c243804680ab00040d14053800a379c06280d91ada059c6c080cd0066379459487cb001a12842268046806703646b680051bce059c6c080cd02e637440b88d4d032a00040068cab09fa04740198483018a015c7338dbb056a0a441988907120a23fc078858309ba135c60484f905f20e4c3e8887f06a60ba449388fd0ff220541bb8bcf060d00ce0008059000a379c0b88de101b235b40b38d81019a05cc6e88d4d001a32ac6ed87c7006601543e7832b16f23732002c001000a379408e80531a9a00dc603405381b235b40008053099e376c02cc03d0345014e00081a3029603646b68d81019a00146f2800d007a376c23e80550f9e04ec6e680531d5901563e18847221641fc1de8d2d1bc207ac6ea40538296360492a851112dd00160a58d8101b235b4264810502ae3f2c696400180b200146c08001005b04bc6ca4001800a360431a8001005a01542718d6d00b2040c0294059800a043a029c00100aa136c6f384e31ada13140028d81001a3654054814102f6353402d88011bc202a40298e8b22e6244a02ac00d17f90016000802d001a001402a8d9501b235b408181571a5a017480584c509b61f642888de680ab0154226802d020e01640338d2c80b3001402a8121001a057475f8bfd1efa111a002c055089a00b4103800d1bca042c02c8d6d01b236540648d2d00d2018c2be87e1000a37540f58de1086224fa064c0d91b2a019e3d98b6e80c703646ca8069166d01660168de500aa113402c8d9500c61f243ee857d0335018e01680cd06a62f6419690531b750166066810b008e1f2c075832b09920162023cb850fae055c69691491a9a05c402340598192374202ac02d00a6003402a8d95020e016469680631bce019c8b48de10af2188a033cd9500ba00346a6880100cd018e03180591a5a01546ca8207001a45a40c18de11ada183489a406380aa365402c8d2d0152009c0168107040e036c77c8d4d1b2a014c0068e8b0d3a1f7c5c284a100c62dba02cc02d00aa36540838001040e00348338de1016234443f1805901b644ec7de8dd480b32df48198e0f1b59015601680d9055a35b402c8d4d02e205bc6e8832b0f961f5c02a8047855a04840234059805a03646b68103055a0d4c1038053001a055c69680591bce05cc6e88c6906560af43e587cf170a07cc250914900c712146f0405980a600349a28066800300b46ed80631b0200046ca80d91ada033409d87cb0fae016469680ff02e205cc6a68dd100be056c30b8dce81ff376c0318d810002365401680d91ada033409d80591a5a1f2c3eb8de70a2203fc0b78dd102b604ac1bb8dce80b300b46ed80011b2a018c6c080d91ada040c02c8de700ff01742ed4059804e00b46ed80011b2a018c6c080d91ada033409d87cf0f8601641a9820702e205cc6a68c69014241fc03f8de121e2379209dc0d91ada040c19580eb1ba2133c064c1731bcd0006031802d020e360402c8ddb00a600340008d4d02c6019e2508de08003000469680a900c6360402e802d020e376c0338d6d0bb634f46f381871ba1019e0008d2d0152009c031802d020e36046ed8035040e060c6f385731df244dc214813a80030164006800100ce35340648b7c80cf00b408380631b02376c05181631bc207ac6ea842300cd058e6888d1720fd019e0168107006a081c68d4001805a041c0318d8100b2376c01a8207001a143c8338de1198a10940588d11165a1f743ea800080c70164029800d026a019c6968063019309c45954067805a0d4c6ed805900ce35b40818163026a0324029800d08b63784253815310962caa0b1cd6d029a058c0b281671a5a35346348de708fa133c3924141805a35b41a98c691a51019e0bc8de71bb605d46a6847d01b236540068ed880b3376c006805901b236540338d8102ea05e46a68de708fa3b62033c0d91b2a00b4083844d040e01a403385730afa33146f391651bc9019e06c8d95226e066469687dd0fc631e442480671baa07ac6f0907f21ee06b46a64069824203646ca800d016202a42358de11a5a379c23085730a22148457c4059889a376c0168cab1ada040c0348d95019236040a08de70ae644dc5c78d2d016201646f04141805a0d4c2268d6d020636540648d81028235340668207030e37446349111065505066b68207001a) (ReplayFast.packedGroup 6 0x9e2128cfc801f00346a7831d1a821bec1818195007a355c01d8d45007234dc026804b0022005c0278bfb1d8e02bc66c8151000224bc96b8d391aaa03340078ce718de366c4bf825303861fa43e488f321be133c6af85851ac5003e025804f0116118423282df071a49ea006c033001e00ec01c85f11a8a083469b8103001a055c0a88d3f1a720d64479400d9a3e009c01e8d57002e00fc0df80430852108c6b28d5507fa1714200844d1a8216dc529800c808700cc01d80390be235141068d370206036c7ec403f9a3e003c01d80390be234dc081803d1aae05640a58d511a72368c03f80cd1ac603b43e587d70c2e05cc6a9400f801e00ce181927e801f00cc01c8d37007635140078043104200fa021c03d1aae356c212803b007217c44728d37099e358c2658d5f1a8a083408180db14fa1eac69f8589123a123448b4033801e356c01e8d57007200ec1a983471a6e133c6b18d45041a040c38b803f069a208417888e314fa05cc69f400f807a355c01c8d370996357c02684c5099e358c2c2850c801b00ec6a281af007234dc025804f24fe0c0c0e387e90fda1fc43da81e904b20a241728000800b0834196878c80071f4c3e4886f0fba01142814001800a36540008003025e3602001c0031a9a010c6f080051b2a003c6968033170a003433e8b6e8087003c0198b85000237940218d6d000a36540298d8108ae081475540538002379421880051b2a16040078d2d0152010c6b680031a9a05f46f384c9018d003e0008de5000a36540078de10b02014a007c0031a9a003c26280011bca010c6b684cb1bb63d2c6ea8033107200348b48419089a0f642608b5a80a7003400784c5000635340008de5008635b42648de720660a240c38dd102fa36040028d95020200dc058819902ba1f746e781b5105e0ddc3b683c0801f014c3e9886f000237940028d95008635b4080800f1b023aac6f081eb1baa10b42be8502801f00040074053808635b40028d9511e6099a019c7cb00aa37440218d6d00660cc46dd80530fbe00046f280051b2a04040018d4d001a32ac81982ab056201646f080b1224501661659168806700046f280051b2a010c6b681010006353401983f301dd01560008de5008635b40018d4d000a36540bd81871b021cb46f34053800a365469680a90fbe010c02c400180a600146ca8cc500063534000805480a7000c6a6800100a6378402ac1190b8d014e0028d950162010c6b68101000635340068cab00a6379c0be81871b023744066819f1b9a2de40cc90d70fbe0cc45c28dbb08ae033c0ae838f14a2373a029c0431ada00146ca800d00a636040a88d2d00aa30b2029c119000a36540218d6d001a014c69683f100ab13148054053800635340008cd48087000c6a68001021a33540018d4d0306379c0ba8d81000a365408680010b8e37842bc8d2d08b62dbc5c28a28805b131c0634003800636040a880051b2a000c6c0804302fe379c0bb8d6d0202088c3ef8b850fba31e401680a31a5a016c88590f500ea014c23e8dd5089a376c2708f048087000c6c08133005a00146ca800d1ba2010c6b681791bce0544696857303361f7463c87c500a60a248c38dd6808700b402184c500a700348054043800a365405180e70006360409a8001001a34a41938c691e924b5c223402d80063604007c0050059000e02a8d6d000a365408080a300ce001402a8d6d1b2a04040518197008601546b680cd00be049c11c8053060600146ca810100060ecc051802f0fba1f843f18c790f92207c04988f300660c9c17780630e1e19e46e6881b063a003c0148daa80c700146ca81010512117c6dd901d17ce0d82029c0051b2a01546b681010146019c000800d000a365400180551ada0484047818b00c6014c7a48dcd008601a433c80cd0766017c05188f7024e10f411c8289000a36540008ca9194a248c22f8dbb1d5206dc80e88031b56209c450891f0c7e097c1cb830504fe26ea034c0051b2a01546b681010d39019e3eb910480a70c9c1e980530065018e00280551ada365408080a3098a202a02ac003000a365465580d100aa04240838de51b9a0d0c00c8c6480ab3a5402f80051b2a000c0c28de71002378408680390242000400692d7044615cc3ef80bb170a11f46ed80570c3203045958c771a59000e0218121011e00146ca8cab1ba2063c0c482911b7601546e68107000501561a280d11946139c1884003800a36540518121011e063c0c480431ba20a446dd80550fba20bc3ea8289000200346e680030256143c03180fb0ad207f477983c280c7369c2b583270eda0efa001c067000600146ca80a30242023c0c78189008637441488dbb00aa1f7c5c2802f001a0ddc6e7806317ce3be41d290eb1bc9019e0028d9501460484047818f0312010c6e882911b7601543f0881f0fbe2e143ee87d500be049c1da83771b9e018c5f3835e80ab001402a8d94801f13140f181e50f56003c20483d90832376a031c321209a094c13c90b71a59010e0028d95179a010c6b6810118f21f748014043808600146ca8bcd18f21f746558063030a379c0348dcd019e025c6f2810900cd025e06886cb01ba0d0c15b406998f21f7400290271b29019e2bb88f080c7010c0028d95179a31e43ee81210146023c0c7805580aa03440028d951946137c59b8de480b3)) (q (ReplayFast.packedGroup 6 0x11ec46e8255113900464a1801112aa0054295893d002f3d944af4015928e19044a1804b0076005400b8037009e0b9c0ec8001197e0ad4498827b076610042a38e0b1b6a16e44074011928e012c0088015009e09c417388ef03b202ec48883ad23d202344de40bb91de070413d8db4807324c402680830072035c01e8037001a02ec4a78037007a310c05e80dd1286122c01e8e11006e0034025804f0ad20f541c482e500022d7c70d4039929e00e41c48e5e807300f401c855d22f5039e1d4889481af035c1d98599019d035e4aa83b30e22229a059c2c30001020e49880830166013406b834925ea255206bc03d009a02cc01b800d017603741488900817b00dc006803d007202f2041c0b3009a020a05ed3031af1020e05e8bab01ba00dc006803d01760a4406781a724f604cc480867f06921aa42f6892712b60edc49c8915117e020c4a540bd806e00f4621855f006e00f46218565017902ee6ff84771bf902ce026803d006e02ec29d8c43048a25e406b89710a82151405940d78a7609144bc846d12da152c06b896e817700f442a804d01761b841ea893101ba252c48a81e7120102ee05d895a81bb00dc006803d0076370c23b8dc68193071c7e38bce81770ecc026803d007600dc42a80c91886385c6e48e1f017625d42ea88dd149a18b4305897301ba25dc37586490b7a039c22a815512b9039e4b8853512d503767a1895d19ea25aa064c76d009a03747a181550192055406740dd8eda037407393010191039e06e930112d2156c3f5899881bb00f442a83b30176236c431804d019e156c0d3846d007a21542d184fd01ce03744b7853112b9037606e897b0a722ae2073c9950a62259a06ec6750bf210342c6897c81773c0c4408974809b02ec02680cf928614d449a40bd8eb617f2026c0cf01ba253c05d89430f0a039c498804d0096013c335895b01da03bc173892d0c8a10e44778237017a32fc48092bb1932391205ec03b006e02f415a894b07664942077c6f71ec103b649689270b6214a449e404d809a1bdc29d804b009e19848f49185176a3d841cb82e71262249c4ad866b11de00ec01b92771222245417681ff12020f3c15a40e7817609ea06ec0cf017601344d589a101ba1a044d285671332039c2b48977131a214427f898481cf122c4bb40dd81761e52067c0bb009a1e3c3c480c9930a26b401e8855134a268429d80c9131a149c2b2899881933c0c46d886309fe17e44bb40bb809a1e44049c9550126156c49e4097927a024e2978934809b03743c5893101ba024c01e80390192033c0268543012e13cc4c392451b35025e0678543048a03b405d404d81ba032404980cf01ce0134245809701db0e242b1893c812f00f470680371ab200e409b84f31aba04142658987259604d46c5404d809a00f401b89970ac6143404b8d5c81cf1e2406e40cf932226849228adf0a722592064c0c90a7e250a064c0dd0d02024c01e80371286039c6ae80ed0916383429387351302033c06440ed848a26ac297898281cf024c06e80e7007a00e427e84f31271039e4a18037007a00e409b84c501ce122c1c48bad1c19039e4a1852b048a26aa06ec09301ba03b4073852b1285039e01e803901ce45ec49c40e781ba24c44ad8549087a00dc01c80e681db24c421e8037007226b407680ef131a1e4c4d581a70a36062a077c03d007245ea076c9850a4e2682073cec1095e236476881a72562146206ec09301ba266406b89a123ca366a06ec0dd01ce2b7c06b897c81cf25f48f2895e81bb14d406c89910a7247944b240d9927a035e01b8039034e4b1a059c96d173e25ba049c0930165033e01d80370baa350c23b8dc4819300f401b8e151ac211dc70e40bd8e2632da05dc98b0ac6265a059c78512b5024e3c88931007a00e404984fd09e6250c49a84ff1271025e4c584ff1305024e01b803d128624d42a385271aba24f45cf8c4480f701ec6ec4083807a00ec33d918c80ff19ac95e407b9a9611dc6ef407985c22434000407581820232034cddf0ade3772033c5790ae9018e37d8f1d056d0166170800080ab1bd48f04053826a1564290851f0c5e1b64815403f80b2014c4aa8b990ada0e5c09a803f158a14cc573403f888a19940458f65007e015446b405380a62fb429b805980b22f92029c053073636f45cc8397088a19940458f6500c62a7c02a813511ad018e5cc8dbd072e1a1c01f8059872e156c0d391e723ea04d40af84bd238a16745ff859a80ab1a645ed40539492142431b4045949214242958be48087194c24d403f9eca022c7f28fe102722ac2013c7231e0e07ec7148683203e092c20b80d705f603e47c6401981063522007c0d101fa45ac00c400d801e35440a9800f1aa2056469c80271a3e003c6a8800d1a9e00e469b804f1a7e24dc19382dc804f003c0ae8d50801f003c69f8157004d00ce74b8000804f49fc68f800f1a7e009c6aa845d029634e46d1800d1a9e00ec6a28303063a2ddc6a04027801e34fc0a58d391b46347c0068d4f0076351400b927f06060c746a083fd04ba113403c400fa4fe0c0c01c8d37020200346a7803d1aae00ec6a28017063a350400780271a3e09742d287bd0fda108c3da8d55050e01ea013c00f007635140068d4f063a35041048029007234dc080803d1aae005c06d80271ab624bc6aa842321e5) (ReplayFast.packedGroup 6 0x37aa106cb7d20660b5414b414d8ada02bc0518dcf1aa208345be814d206508360518d5100c202bc6e780b11bea027c668846108ca0a92035cded1b3a360c8d68303051237ac0838cd1041a36c404890190c5209bc6e0832b032e34f410e87dd1aea000463c8da705922f340f78253137a3544030806b0562060c1ad8df90b3e076a137c329215e1fdc5e7420d860633441068dcf043a02c405480a31bea34bc6a8826f23120a743dc82d2843b0a240838197191a1f746e08c7905422f346a8420d86060a2408380af17de065c6468d750fba37040868c79043a2f346a880991ccd06ce6f58cd1041a085c10d8dc11b9e06cc6fd42839e9637c2002c1030062084c01481bd0296055c6c18d2f019a084400287a51b822e140df882a842302840b88d5081ef00a47e78d9d01ee334401882831bea402c08c856d0422360c069875f01ca37ac18182130509084608080310052188c5968d2f040e084402680bf1b9d03de05880a9014637d46978d5108c603da198c4c51bf2052c6c18157019a04b43b38d2f0a222cac02e81290fb211345a8432d884e10b46f883e11bdd0cae05180af1aa20a846e74315862a2b7429c8ba0862b14b42988b80829f0c9c0a7408d844a0232153c59318510a9618f809c8507161480541b38b8a00840d942738e2a143210fc4310162031a0e7c0b1128106fe10f808c835b087c0d6417f8852104a0a7c30306b9053616a849f01de073c1418795029a2b0c07782d50a6e2c720a6c14d01de367a0a6c14d25e203bc29b8aa0829b03bc0bf88ad0f3e09a44558e31091e33fc68186450512094c0a68dff054a10e4450837506fe37d46c68273029e06fc0be8780854b2b645c892fd15ae2b2c70980fb202228e2134c6690cd62b620bfc2c102fd05362478d0501de0a2412982c1054a0a9c0df827304d237d421b814d115a05fe77492bb0cd22b620a6c48f19fe19143a88537062a22841bd8d8d029a05fc3c043158cd219ac5b54283839e03bc33989fe839f2af469380ef161506fe699844f1ab502260df823f0cca0a0c13f8089039e013215fc7850ec608bc0048c5082c71a0c0fd8e29048a0afc20b809b02c50c4e75a8e250edd0c1e38a9228860b141c2cd42fb987238a4122904e85ef02c46e542e780ba02b434a42e5897a009216fc74f087a154a16bcc4705ba428c16b42dd95d2149c58642db8f2a01e216bcb2105a314bc5744193887e11043cb40b78326063405b809c816702cc42b8ae4816703bc0598bb115c10af6247801485731a1c170800102b339fc4e540b382b202ca124c6410b4e1d3c21d91b1257502ce57489cb0d0e1e141e582e1016628420accadd057a15040ac88dd1dc24bf453182f915b5056615e8add02b2272c2f78ae30e2619a432085a70ea622246108ab70cc209245088235178e2b22124c24905160f24341901f009e0ae2165c6f7075246120acc5410c824cac45788ab108238c4778931125fa1c0c1d982cb02b22b6a165c9cb1f1228ea15ec0e715bd0ade24587050a8e27b2159c2b70f0a0aca15bcaa1056e14dc54c42b78f160aca15ac5290a5a2b7a159ceff1dde159c54c8529152d0ab625585a90e163072155c3970c35090612091d685470cbc5a2427b8c8a190455f42798eda076c7818afd03f63f7439b8b8284e30d8c0e7809084cf0cbc563425f90c617e212ec2bb01c902ee37d82f301762ce212cc8550e26181437d87ef0e7e136c5fe8e5b06de39b212ac39d046e163a122c0fb23ed08be3c287668447289495d416782ce0352104c677243908161cc827483fb0bbc1c14063857648da006c00d00c5009e006802681ab003406a41f7801a0d420a4c00d029107be00683b883d70034788411b801a046a0f4c00d0c11079e0068e6283c700346b441d9801a07da0eac00d193d06d600681b4838f003479a41c5801a0b5a043c00d010d070e00682da837f003416841b7801a46ea0d7c00d1cf106a600681a8835b003478741a3801a2ef20cfc00d14f5066e0069114832b00344fe4189801a068a0bdc00d1dd9059e006875482cb00349474163801a0bea0adc00d1fe5056600689f682a700341894143801a490a0a0c00d240504ee0069226827300349004137801a2302097c00d0ba104ae00683e6824f003424c411d801a2f0a087c00d2341042e00682f681ff00348d140f9801a242a078c00d165d03b600681d481bb003479340d9801a3bf206bc00d0285033e006916c817b003425c40bb801a3a3204bc00d16c5024e006891a811b00345214083801a2482033c00d1c59015e00688d6809f00342214025801a0092026c00d00ad012e67d8ddc807b33ec6ef403b8c8e140201ccd9300ce363a01bcc8f101900563348d6a80231904966400d802224d400a800d12aa14bc06c40158126003600a800c802f37041968dea802b012c98090a3094500460678955001a012c98084a4800b040c002400d809a00440068955002a24b48f38096802b00f401b8531127a24c42ad8c42801b00dc006803d25ae09c47a38911182623bc4a381c11b6636d423b8930802300e44ad804d0106253c00880151e8e255200ac943002e14ac00a893c802f1bb449a4015809a020c01c894f0c86250c4ad86690e9a00dc006804b007a00ec027801705ce23bc0008cbf056a24c413d83b30a8e33fc70888810f06)))) (q (q (q (ReplayFast.packedGroup 6 0x4524226845d1bde3ef44928df0805300d46f78007005216146fa8d9d001e15b40058d75020233440168d8303321f8440f8061008e1cec3988deb029e32141a740479b3a046401480070b0a37d401a8def00c2003c2b6800b1aea2dcc262810103321f8c0188cd11bf610cc59a8db10146216c6478021008e0392030c00b1aea040401887290e261cac6fd83f9029e0bda023c6fb001635d46688357062e3f0c6d88df1084a03da01acd9d0052003c2b6800b1aea00d42628b731b0600b60a8802c806b001c01485851bea11542158d9d001e15b408c800b1aea040401681511b06435c0cc84931a621f8c103806b1be211dc66a8d50805b001c01485851bea3674007856d1a5e057c0058d75020206643ef8b85229605f46a84029823214346ce80351bea02c4014800b1aea13145b98d8302a234bc22d802c806b00a408c8007001635d46ce810119a2143413984c509ae00d46f58047238a034c6c1806116e5011e08c83030df60c5c0cf800117ce2aaa014c119000e3344286827309ae00a401ac30f062100a608c8d9d0afe37d413980070a1a135c04f8deb006a36c40148213008e34bc0af823102fa1bec0cf807c808f001c08c850d09b637c4262800b1aea367408081510182360c47987cf14b212847f680871bf500d66688119001635d46ce810100620c5c8e2834f0462008416781b9018237ec6f780471929001e6ce8df90ae6001a016c00b1aea04040cc8b731226360c0a88d2e800f3674007800b1aea37e408081990fba1f7c3e48b85006a13142678df1005a435c0748d83000e054469790f500e500b60168035098a37e40058d75099e37c404a8d9d0202003c0cc87e3006201dc596806b801635d40188cd100d637ec10d8b351bd636c4051c30f1fe90256015807280ef01ac6fd842f00e73d2c6f7406b864e002c6ba873b1cde005a01ac00b1aea3674080800f03321f8440f87df170a1f743e4802d023233445b990891b06032c00381511a5e43d46f780e506061d7c6f5814f06c100b62ce800b1c4637dc6ce8df9001635d4080821f000637d459488f3000e360c0a88d2f14ae02a43ef8913018e2e14226845d086a0cb40398def1bf643a435289bc801700d405a800b005a326c0da802d016a01aa016c00b005a369a02dce7b15b100b606f8717064e02d46ce8deb020e01dc6e785e1022602d46ce80351bf2067c0e881af1bea3544697805b1001003e05880611be9002e668800f001637c427784e91d2a034437d83110e81002e05a8d9d001e37dc08480351bf215dc262802d084e140c433886910862e141de840f1bde0f6400580951bea0ff46ce844d08c63b546974095898a00b40078df7084e02d46ce8109006a37e42bb850310ce210c20783d9077a37bc436884901620a1c248400f816a367401a8df9001e15cc04a409f81520534697400f81f6003a04ac0b51b3a027c6fa8061013e02546fa409f898a138c6f88425005a02d46ce80351bf2073c24987dd089a210c8a191171bde0f641fe40958226138c6f884c501f60254007c113016a36746688107001e37aa04ac02d016a367401a8df903321f743f18c7910ee15442888d8302ee05d46f68d5117160254214828f1bf6033c6e7406b806a1672030ccd1015e02a40518dcf1a5e3544030903308c2119418f402d821a034405a8d9d006a37e46688e950df601ac6fb8f851b4e1c543a0873d062213a46f8802d013e066a035ce95021a02d401a8df919a203246f8847508fa37d46a8818102ea171c0af903300d60d8c00740c989c6106489383e907b902d60b08d83006a37e428880b51bee15bc064812d034e03ec0b58a811bda1c6c5ce83b707762ab43808a2a81b7055c69740c982d605a46a88161016a37dc01a8df91936369c1718ded0ade069c0ab81a51a5e375c9a282891bea45cc10140b5834e0584805803502d61c6c09681db1bf100d60b6803480bf11348bb4047840e013201acd9d008e00d42be8df6806b044c023856d006a1432023c035008e037c6d34047830603246f8805f1bee36746f58107006a045c6a881851b4e05e46f683271b06066440e87e105120a4440f8dc12322011c6fd405f9b3a37ac08380c91be200d408b8179016a360c0cc87dd0fc231e40c180db1aa2017c40e8289224e107c0c282e30b2a37b46eb90e50b0a37046fa85df18be37ea064c19702f2360c089803519a203440c28da7030637b41938d51035a328c74a875f1b820c0c18e8def05221cec6d88dfb0b7203220d6c05f1b3a37ac083869d134e17fc23b82911b9e37d40d68dc0832f00d46ce81171bee042408681851b4e05e40c18ded064e360c0cc8d510fba1f8440e8c79103e0a3c148907f1b9e37046fa833d019e37ac8c88dfa829f37ac10981b31b6100d606884e709da33446ce8117029e0c4401a414f99a200a46d883171d29045e05181831aa100d60868deb09be37dc2758df1084e00d46ce8109098a031c7358e5d1b9e033c77c821b1bf502d601580291bde36c46d383e1129a216a03ecd511b3a37ac02d80710002085c08380af032e269c3ef87e105120a345c2881f1b8201cc12989bd209a053c80e406180c202d403e809c805b15dc213802c80fb01f45be8659052d01f65be823f0512083413f807d20c60a5a03ec20d00022df41298229031233546ce807d022e) (ReplayFast.packedGroup 6 0x2a60af8e952499029e56d852f15d5028e1d5827101c619940458127048206da050c17b0a41027e070812e807b00f46c940978e66237478140959b0e36143448d7e812748e4132408d891e279a042c2f50391020e8cc80d480fb3d5c0458db880ef141c1544073943e01cc50487091d6a19d4507407380e601dc2a38a0e80ef285c03980771426153c507407780e603ec507854d1f4e2852039c881141d01ae5348b0d142e2c1c56784cd15d9018608c81b4804300841228e29048e092c17e91c280bf03b457040418b622be201bc7851e8d00d63438da8805b00b40208155156e00d42988add10aa11b420c805f233d00b6016803580824c04573402d88da01040aa8ab70a622b74261802d006a120c5748ac915b62b8c21c854f07c900d60208155156e14c456e879300d600d4016804102aa2adc2988add09861e4c6df86b100c2323c3a285230a1604fc0e2803680c31e4c03086b0806f0f5c1e18e02806b01040aa8ab70a622b743c9807300ee2f8c6df8037006901de039804102aa2adc2988add0f2601aa039c04102aa2adc2988add0f26127404b80730c1e020c8af91f480e7127404b8793006901ae30781a90ab6167a01bc36b026a2512016c5ed0f2600b4358803700c308ac6df804102aa2adc2988add00c2148c36886d90976079c1fe80bf18ad0186298813515b900de2f687930082055455b853115ba00d664791f4805b17b40208155156e14c456e8793093a018428585850126043c01a8c8f005a00dc28e8d0f044a381201ac49d012616140f5803480c301040aa8ab70a622b742f68793194e47d2020d30102aa1e4c03081a70082183c0418c4d0b3d010603080410f261ac42c2815525424c047678ede80831e4c03081a708ce142c042846d038a010424e858503d61a7c34c8d0f005a01b4035871717c63a541a6406b9cca0f5c0998da703150106030850b038a070c3c981a7260211b42cf828100d602fc0398077171a010203bce6118ba37cc42a407397c6390c1d8823080d7018428581c50f260374687802d171a010438b8d0c806f1e4c35892a1006d0106980815508da156c23380411572011c297922f14e6288459d84cd164501863c981a700be1672023c0471571017e2ad81552602255a023cb27169629e451184cd168d01062968539062a2e1c5d28a2d16ba133454140358a1606543c98ea1254214743738c8f044e39dc0dd810e80670b84019400387622e640014031953e175c58f402d8da61b6a015c7511c3100a634b838480430f3c0b1401785e20bea007c7130da9002e38b83a6800f1b6426a40058636057a001c0030052002c6ba80cd001e001400b8dee800b001c6fa80050006002c6ba82a71bee437c14140178006055c697805d001e002c6ba80cd000e37d400280170f621f5409485111bf200840038df50006055c697845d018a001408a800b1aea00c408290df085a13046f8804d0422090a00bc45d0006002c6ba90f5229201040558d5101d203ac6e7801702e2388a00bc0071bea000c0058d7503d606fc00b400f800e37d40028003001e00861538df6801f1f2c3eb800f1aa2002c6ba80cd0006055c697805d025214440b88df8801f000c00780a101b5003e0058d750f9e000c0038df5018a04540078dcf019e37ec86c8db1044a0132007c00b1aea04143e18003000e37d4062811522ea37046008dfb086a08640f980da800f003c6a880a7005a360c0058d75000e37e428884791ae1001e00380051f9e000a007c00302e2002c6ba802d1b0603340018df90a22055c1738d2e800f003c6fb8d2f015a116c241802d1b0644640058d750f6a1f34066800521be37c47a58def08d2130455b40058006052c0108def000a37dc216800b1aea360c0158df9006a001c6574035800a37dc015856f1bf100ae0058d751b06033400280211bde131400181571a5e01746fb800b1aea2ca43e58b85042243d2003c0051bee00842608dee800b000c0a58d83004237bc01584c5001635d40188cd102ae34bc22e80351bf20d2c00382111bd6001488c81031b621ed4282808d042e000201ac05d019a14445ab4021898a000c0058d75006a052c6c180cd004215b42c985891bea37e402384e11be211d489f887910f620d43e68849228203ac1ec804107fa113487b4047800600d40a58d83004216246fc8511001635d42c98df5019a3c140ab844d1a5e01740568692804333440018035029604540058d7516f209cc3b3833102ae135c023802107c6471429186fb062e0d5c0d1827d137a27aa023c15708020ff437c8f13069e03c46e9800c806b000c06d800b006a37e46fb84c5000635d40a586851b0500d60078d2f1bee13140018029001635d4066805d16521f3c3e18003022a05c40b98d511bda02843e290e5051e37046e780c31a1d00b60a580028053052c6c1400f82ae000a003c42d084637dc26d8df08007002c6ba8d9d020200a46fb80071b06000c2b6800f16e6066426284cb0fc237c47918f4b18a637ba001cd9d0052001c6c1800b1aea37dc080857d15be13046f7802d000623ca016cdf7001635d426284cb0505001e0148df7000e3674016857d02a21d9c69780a9001635d40808199026a05f43ef8b2b00be3542016cd9d001e15b40148df7000e002c6ba810102fa35440cc87df0fc22e1479181511a5e)) (q (ReplayFast.packedGroup 6 0x64c0f281b080232a6c2d882cb15f602cc2968abe800f00c406e853b0dee01dc1768011230a0e5c0ff80c301b6001c2878093020628645358027161d040e37b8011230a001c287807701ba00c406180930a760e5c7a180db046e0bb40ff878f01e21d342d386f30c9a03ac083802714da29843348102820f193437985a70e9a283c33a8103887a2d3c3d640938a763d0c11b878f1e064cfc5888647012e2b42003c53b01ba1bdc0089185072e030c06d823705da07fc01880931e0623644138387267e048457d8e4724aa001c56840938a76037437b8011230a0e5c06180db05da07fc330803101de0c0c03b810724b24be43b086e70db212ec25e80250212024c081410994322e8c587410780ee2bf453380271429040e5758a1314ca16bc57840938de6169c11b82ed0e9a1314383856b25f2111425487af03ba1fec04940c381ba0bb437b8011230a0e5c29d8f4303fe1e3c330803101e203bc4e989d7135e030c4e79259026a4be42228153139a27244e584a90d0613fc33389d4818703bc0088f430f1e275c01889d30c82037407880c30bde0adc4e440c38a1e037403b80ef00223d0c3c789d70cd200c44e9864105da1bdc8c283970a7607fc4d788eb11da03c43a689d50186237446d88d910a62224413802713821c2446a86dd0c3a08f411d84b1096612bc3cc89c9108a122c23f817f259d009e010856a8023037401880f10a7603bc01389d3138e004498089d68023192c2d380ef091e040c4ea8f031d760042081c6690e9a03bc38980c311ba040c11c89af0d062d9c4e4410381de227421c89c881874bf478a8209139a270401089ae804f0bb406e80310a7608dc1cc8027157e4c045888669254607fc5358a1902062c3c0108ad101864ce457741038e9a16a478188dd23b22b42013c39905da037429d86f30382009c81a8813061902e63828b8917ea3bc2013c64d0b4e0e6411b837301ba1d3405c82671582496432a933f15762ad45618cb901620b7c33a853d076622ac1ff802711e902e60e086f3073208dc17680b90cd219dc08181c10c9a18b43ff8f891c7233345a683ef04320b3440885fa817319342d38399046e0bb43a68107113e070432686f3061a2e6c40b84530171041e0e085a70e9a22140f88e38820b070437985a707320bb433a92750207205c18640f18a7603bc03b89d1160a031c54c933f01e22c1c32a830916124bec57640f180ee03bc41189d0818f01dc2d882cb0bc602ca018c077006203c492c810315322be416580c71579040e078925900622ec454b80f78a4e2a4a078c0310cb6037429d80ef00ee15ac2d8930115322a7c4e18a951522191c97e848b0e0e237446d80cb1112218c16192cf141617b463d8f4b16d22a7420681471525031e03b8bb10a522a62018c0770062143c2b58031018e01dc07780df918a2742063c03105da037407783030732031c29d807703fe037c58380eb8a4e2b8a06fc65514ee0c242938a10818f08dc176865b0a764bd4062c7050b521e3c78188db17ae2b945648647012d00c6176865b01ba1d3429d86f701de0c0c03b8031018a496438a89cf15762b341cc8f4323de461433a825b24ee07fc5338a15018e03ec13c8afd08362b7427b88db0b521c1437a88ba818b00c417680dd0e9a14ec37b807704ce46141cb81ff01be08dc06d856b1e861bdc8c2830301de47bc06e853b25f2106425486d901ce03145648ad30dea0852062c78f01ba14ec03b8675000e2c5c5838af125fa1c1c46e88db11be218c3d080c481cf18042f4904d1d65031603b81ab162e2c1c571848b018a13fc0a384d3058a0b1c2c1840921e5001e2548f03042a236c37a8a6315b628441e7800681bf03bc181807713a227344d78a771392272c4ea86f5184500c617680dd0a7603bc1818077260200c44e889cf13ae123c92c9059139a27241cb871903fe27544d786830bc900c618180dd05da0e6406f844d06e616dc29d807715fe49645798ad51b5a4cd438c81ff04d600c206fc651046e113432d853b0dee03bc03b80e724b232c407580df00ee03c45768719160d03c621c874d01e223748f9853315c503c697e8f0315e103ae03b8acf01d314cc56440e780ee308457c40dd95d20374581807705b9037637a80dd0cb601dc586853b0dee03bc18185b124b22a8c57b8ad90ea20bb427f82ad1636037e389860118ea3d2c75984971db5037603b80ef13b62c3429d8303162a193457482d7160616c492c930115462bdc56c8b1f073212ac27f85330cce2b1c58d866125f21d8438986e7097612f40128ba3143e24344f188b500fd036e1db8edd1c7a1dca069c9c301a30b0c50540778f2201dc38892f50c4215843be40b18cea02c203bd0a301a60344623879100ee0cba068c0d101a6143c32f879105ae036c0598a3b15c22a4c077930113962b9499f933124e20ae453181f715b5036e29680d38f221da458180e70f224b5c2848633152e2b3431980ef0cbe1e4457d89cf00ee4cfc7608aea81a31e4496b40cf85c23a6c00040cd8d8221c428c40cb8e0e153c00a40c981360062063c02103ad031632383970ffe222420e826081872c3c2108ad08183153404b40bfa5ba3f6a05ad259152901ee03d8d4713dd02c611b843d0e9a464c3628f0d11b23ec2057d30f11062e22056c025017a0faa055c71503dd) (ReplayFast.packedGroup 6 0x1de09c8a1480a71e2c029404b800e3202001c007000500f60038af48067001c625400f800e1e54019400b801e13ca003c03d001601dc00391e915ba0ad455b4007800e28ea01ec03d23d20234293800b000e28fa01ec03d0096002c2998aba8097002c03b8af880830f3c27c81f5017a04c404d8e52807b00f403b82b4807b01dc2938abc807300e401e8577009500de099813a8023218c0a3400ba4b2001c01b801100161db451e91e91b32099a008c6f7006e1c1c0058545098a4c0407781350126004404b8ef111ba236c4448863015e0cbc8c291e9072e010406d8647000e28c403f8a3b148e13fc2fc91a5148901062628037015e0cbc8f48040815f00dc00585450e0e025c77888dd1112214c049848b01de14cc5b28ee920461c6420385ed02b2392457140978016131401b8097065e4c042998ae4812f4c04572803701263b0446d886311ba201497c84bb097a1b6437386f7230a0e5c8f48661002216c4077870700161514980874d09fe17e40a38b17080e039c3b08025174626dc18c861b148e26fc52a8a07052a11ec98e4011a602143c0088037012619d42d880ef0e0e002c2a284c51de223744298889012e0cbc81b88b30a663ba48118407153a17b47248158812f16c48f480071465024e04991e9000e28e2049c4c5006e0cbc074800a8103097c46d4041800e03bc4dd400ba4b203bc01b876d00ee4c045b08081011a47a405f8fdb00160a8c29d86210c4e430c96087750db2237404989fb13e22794020871916ce27e2049c08d017e14ec03b92592602020401b876d0016430c5b0877511ba47a4151928b0e9a08dc5678b09160a10e48f6408d80ee001c520408180ee16c454c403780ee00dc2058077006e2c32005c0ef075a02fc94582f1001500de040803724b247a40ef82668103001c2b39245017e34ea034c0690af615c46f14041905202344ee848b13c100de0038a4a8063044c1aa402b89561bc4015402788b22c0a004c235100a4c74239915c800f001c0048031004e1bdc3c28e9f0e2203bc03b9301114a127c1d982bf04da275a018c6f70f0a3a7c03b930100824a9a013c027000e00240408785006200dc00040818dee1e1474f80770b624c0454f8041893e0afa01bc0ef152e0f2c42b8e9a806303bc0188a970796215c17040318dee1e1474f80ef0b624c0454782b305c1009e00387850dee3a7c004802701d63c5c01883cd151d009e3a780270dee001c3c28e9f00622adc55f8a8f0dea12b41d483cb10ae0f1c5068ac30102297a018c50f001203dc29680b2804f00dc003400980ee03bc4e880070f0a1c4437b9301045e3d1c4528b090752002458283b305b22a62008caff0b622a7a003c00700ee009c0088b0d1606479437f4011804e004400380ef006201044e791e519d50106013804124b22b7437a8011000e01dc0ed9259073200c49808aff2546299c07d86470e2a0bb437b81ff142a008457e8acd01720adc10a8afb0bda12a47a390590c561ce427a4041800e0044013803100822bac56d91e50a66099a020c7070022001c01380310a8a081418193010126025c9558040812f12a42558fe915b9024e07785a70b52024c299832f23ca285457d8a7715f9024e2d485a714222b8453b8ae280834c040038011004e00c42a2870705da1d440498267008203a2049d1e515ba1dbc37a8f44808314cc93a8ae511ba4bf2018c2ed0ea203bc03b89d115f208dc8f29259026a4c046d6849f157a2bb45678b610a3e1944383854f08722b7c2548cf90dea1f9a013c0ef00ee037c03b850f03b64c0416b801105da0dcc0778303046e0e6401380310dea12b40208b05159e2c2421e8647179202c45838a771bad010607780770a1e076c2938031846e2b845728ac90c8e025c0ff8ae314ee2842013c399046e0bb42d3864d004e00c47a180c501b607fc020852715ca2b8c5318a11267e008497e8ada808301dc5838a69159e2c2450b843d119a0084576403180ee0de455e40278a5a0414564401180222a8c2d882d71605004603b802700222c145d88a988023009c0088bb1000e03dc0188041152e479465e404181de16c41d4924f0266483c165885715fe299c13b8e9b157619a43848222804f03bc01380310082024c2d8924f139e030c5334093806203bc4e18a97018602bc52d4041804e00c42a28041016a2a5a020c0770b62076a018c07700822a62013c077004e031c54c402781ee143c049400781de037401880f1000e009c4e185b1139e024e29380b2804f037401880070126493c0139301153d009e06e8031000e024c927807701e214ec00880af152e1d3437b866901722a740138a0b046a0b0c1248a8f230a0e5c29e843d152102be927864d24b204d49808a9515222a7c057848b153a032c8d280d0812714ec00880f10126030c52d85b114cd030e06181030b620b2c55d41038e121d345478a971e86496497c878f152a12a454f8bdf25f9030e384864d018614cc54940c381de16c41d48133241e215c57f8e9b0579024e29d801101e2030c04981070a52040a083c2eb0dee3d0c16591850f1e0e5c54f8b751dc1040e5478f991419030e2878a5b059602cc2968a5e812719dc11a81c10c9a169c3a682eb0e120eec3bb852711ba236c470862d0a2e227440c86dd0b863e2471c83df066a12cc21783f5106e))) (q (q (ReplayFast.packedGroup 6 0x5341e780eb021219a481f9277116e237412b81210196479c06480f100fe030421e80e1020647b40f18118819702fc0758109207e237431682370cd222dc09081131efe04640508162813f002c01c809f01d501e60d48078813f02e411b864700161d441d98669019601fc078843d26261b0c46e8397111247b40d38ee90d1a046408985ed252a027a065c64724b2479c089803d01e2122406540b980160452034c1a7026a156c8f38c170315002e01c83b300d206f4334806f0016270408583b3007201a40de866900de272c29a89d080170f3c0ac800b0a6a324a005c3cf02b206f41d986ed05e20dcc37d8367001614e429780b92591002e334806f0c86187c3c18f510a761c1c382820f136a141c07d800a837b0ecc9ad83cf13b62ba49428a7080d300e403489db007201a41d9820d000201e414d829f079e2ba43768f090a6a14bc12a82e905de2a1c58181bd037603fa106cae9020b04a4297853925b62c0a034c669076601bc321837300d2274410689c1079e084410985390a5e0412109c66900de190c30f89ae84230dcc025861f13610836334806f0217272c334806f06e61bb42978539027a04164e380b9a3ce11ba034c535139500be239802e80730f541e9803900b205343c5877b0ef2023405c810b032a01a40824195891603c2085c4b7071104161ea80b31bba4794895406987aa053427e83d50166491489580688173046c38880590f16023408a810b020a149c05c410b829a0654083810b02110656025852700fd042e11b8647052606540814039807217ac073c0e7105900e62b3871107aa02cc37d85eb026a12dc922810b07121494790820d007238d455a4039a25601ec0b78039109e2b7a106c1590a724b22104c7070a961bbc3f2420596062a5c5fb8a6680fb1a1c03e400f8d0e003a074d32d01d1016634380588127024c074402d805a03a20c9c6870325060e34381828407096407440798d0e01e20ffc5b301d107f623380e883e71a1c9684013802603a20f8ccf101d107be343830a83d736fc07441e7874603a20f2cbdd01d1077e86980e8838f071c0744043808603a20eecbd501d1021e04380e8805300a407441d9853203a20ebca5301d107468a680e8839f4c9c0744143828603a20e4c33701d1071619180e881f303e4074414d8d0e05320e1c5cb01d107065c680e8837f182c07441298d0e04a20dcc60501d106de3c980e8836b19fc07441b38cf603a20d8c65901d105a632b80e881671a1c1704077816601dc0168a1680ef01dc918807702d2011c50a41698236287c0748107140a04cc03b8e37135e38fc4648e3124e2284c17c8a090e124c245074077823603a41d9810700e623643cf8077140a35bc71f8397135e035406c8169141901de0838a110a5e01da04dc2ff013506be046807f035b149c05f40638ab6018a0d5c54d10e502660d38098808b00fc02241a98f1603aa062c65d039a0312074c0e915c906961cf850883471c8c72840e981d214d40d1407d823604a403e41a39612068c8f380e90a722b0a0d1caff0a5e03a20d0c13f03b101062af81a7079e010204cc55b013106762d6819d187d064629789ce813304d40c7404185e2068407d872309f201041108365032213ec04c8e6c833f14242958a4082f305e407b419b8e9a151402a866e83331a1c0948e1e832f14bc5b840a18ab602848fa40c78df2031c0cb874081af035c72341978c1604a2022c045147d033e5098f9114c900ae2d3802a80fb016406782e100fa00020cac3b511d207f208dca350b4205f2088ce810119039e295853515b9031e3a180050e79031694981648187359c087407d8a56382202cc14d00b10126335862d111216fc34591fd037a120c160807c805f00bc02440978e82046c39e40758a4e0232031c5670aca06d2002c0750186018c393872f0e7200143c4875706360aec18884b50369001603a806302521cbc39380c306da0dbc1b387570ace043c7ff8339022204d404b800480eb030c031836d06de1ce42ad80ff0b36006c09380c500ea001609a8004818b018c06183670ab61cbc393875701fe4964088878b232e466c74e83d7055e4b1a006c75705ca0032061c06306da0622057c9c101ce031c06184cd0189011e09a80ae800f001c0234193800e0c1a0c1c00705b500fe003803e808b001c022417f800e2a320bec007088d05ee0038d9082f3001c7514175800e39ca0b9c00717c905c600389c482db001c6bd4169800e34920b1c00712ad05860038db682ab001c6bb4153800e35ca0a8c0071665053e0038b2a829b001c74b414b800e31b2098c00716a904be0038c32825b001c44b4129800e1e5208cc0071625045e0038950822b001c4ec4113800e2b12086c00712a504260038a6e820f001c50e4105800e2aba081c007163103de0038aa081e3001c56b40ef800e2aca075c007164103a60038b1c81cf001c50140df800e2d7206ec0070761036e0038a4881a3001c4dc40c7800e27ca062c00713d1030e0038a00817f001c57340b9800e2aa2059c007143a14d450840b18b8244340dd40af80ce3bcc0ec83950892112c04dc3010049025e695818a80c71cbc393875700c5024e071850d06ce024c19080e3075e1e2438b86fb0e8606d40d2819480c30454030409386ce0eac048408d800e2c2a03fc0071601) (ReplayFast.packedGroup 6 0x3b9c721915b237204540048397020e478c131858b00e21a6a005c06d01d6002c039808d004601dc03f400b80b605f402d807f001601d408a86470e2a01b407586690a0e069c2af859b2622120c46e88531112014c347868b029a17b407881f7017e10f4028847f021212b424080f5080e1c240d5808f024e13c474181210032338405e9013048e02c2005c00b00b601fa005c06d01d619a4005876f1e061c24081810900420be40bc400b876601b4075866911ba23644298ed1035a023405f84ad01e210f428c8121034e157c005925f031d01d603680eb00b601fc03a83b31e3605e409681f7035a023203ac05b00fe01b4075866900e6023403a805280ef15340784075834e002c241855f0a0e1c54078843d0a9a220446e88d910a63b44240847f011e101c27884a90a320484911929a80e705c402dc06d01d6008c7138565011a03c42a3805a80db02fc034807f0bd601d202ec5ed00b901a69228052803714ec2a5801b00fd017e00f807e80bb4b3c078405ba25632c40cc40598a5e2b2202bc03d09fe02fa02ac6ef07361d3471f82370c9e234499d86b280a700cc00f816280a3166c72a84f2809717ac0fe40458df607340e84031888a199402b40238aae006a00fc55b0037069c92c8023003e043c00d803122de4b1a018c01f021e006c011859f026a02dc0c59033013a057c02880c3036e0eac000401f821e091c00f80230eae479409a91f5031a062c36886e70db20abc0dd803101ca0d3c2cd80530b3900c68cd832100d1008e3ab802323ca03fc09a91f50da21b9c36c804500aa166c025803080ab03fc00f804b01fa014e0f981b6809700145e240458b3a00c41e7812b03ea0da2011c0450eae479407f8053026a47d4011801b003e167c2cd85210da21b6420c83fd0c4e10dc317803103f204dc025809924ba478c047806d20660e5c1d5815b041606dc39a81e1144e09ec02a8179000e14e40828a8f0c3e283202ac09500aa282c3a8807311b623643628237070226c44da80d1243e26ca02ac0550ea208e436292de80ab2a3c02e887c809747d436c8757008a166c3688031026e03fc09a85210c761b9c2cf8181068206ec025805900aa02a202cc0dd00ab00040db404b83964a6a022c0ff003645bc04c81770a4218ec28f86e701fe007c6328da7068203cc0dd8e9506420214192800101f101061cd80448077036c0818055007900e601e810301e222cc089402f82f6017c4e5402583da016a00bc6dd0231005600080028013016400491b90005002602c91b9022a03dc11b82f10c8e01641e880eb000203c4004807f01821534081801723ee1a0c0fd863920ca344a004c00100b20cfc00485968017157c1824007800e2a4c57489cb121e298a003c0070082002456e804b15262ba44e58adb0cd2152c38388250fca237435b91c1256500262ad91f5026a148425e81ee800f2a4c3218a110096187c57440018072002c003802f0166028400083d71416027c02e8a9315461bb41b3864307661bec00480150bda348c38380b5004900561cb921b0b0e1644297846f026a01a430c8a91030201ea004c64307663a14481870711a2222434685ed03262a52000c0a1000201dc1e282f30c861d2c1d980a5007604e40d38b39074204cc63189cb14c62ba456e80e10c620934127813b1b4e1c2481f91f115b601e469188dd0a96162c2f68805032e005456491cd114605940048b0e807701dc33683c50766069c59c83a1026604e463186310276369c03c853b014e06442978b0314ce2b343ba84cd11ba2bf4389803a814b0564297813907150006059800102720ae4297838a814302cc0948001192614d415c409f8166034c000405d8586270a017c00700160f24017804d953214d4549402f879e0f24003800b00720ecc0178aa3009a479c09a8a8f01422a9c02e85390095017633486431ea204f43838a5c809b002c1e48025000d00be92c83c9004b2a5c008c52f1525001e0058007079203da003c0390016004433483b3001e053402c8025034e017403b82f3078a2ce41d080e3026604e407082330c6209341278c6301fa47c403c853b0b16161c3ba88dd100a222414a802f02aa1a3c34681510bda47340038ee90a5a037a017c0fd034e15b42268e9102ca07a4669866302960fe4057817f009a075434684331d5e081c128802e80f304cc0d391030315017600580f6804b1c5405d80f6802303bc1e48079001d002e01c83b30016027c00783cf002200940ca808c804b003c37d80eb0cd201744e0903f11ba222434786130c2a18fc0aa8cd30bda22dc2e68e4d024207341fd80e10192009202ec6690c8e1a3c4558e31207e0422008c039013e04a400580110172143c09a912b02a636340528b7d030205bc0c38d331afa36840cc805d02021f64262813101d5029601c809f02520044005800f017204d489581531b1a143c14480cb02d6356c6be80a51915032e04f80110072002c0078129017204d4895850f0512032c0c281531b42356c6be8d8d0d422f32065c011001602e409a80ab0072027c0058011017204d40c5800f079e369a05cc0bf00fe14b408940118072027c00582c1001e0f3c0d78e2723ca4be409a853b030e1b6425d80c9001a05140bf808d01d602fc078803d1d7204bc00888da813f002c3a88039076602e43238237013e)) (q (ReplayFast.packedGroup 6 0x22012c15d0121008e00080e3038d003e00780c68043003c0bc401f801e05d200ec00f07ad006e00780ea803300648f2817c8033053c0008017026a49647f485210da21b6400c878103ca07ac11681888033005c97f8097131d005e0be81350002005c0a18052802f005c92c800f0032006c03540198032052400b4019801e02345868a17153200740078a1715322c3400d8b070e0a005c00c8173148209d429d91e500a500660078001002e006c09a8019015601aa00dc001002e04d40d9801b0062014a00dc00f00362a6450b8b0d011a007642689d08037000400b814113a2006c58285a7001e02343278a17046a005c09a8b0d0cee1d2c00e88d111922274718843706263b0c3838aec803b023400b8e3f0272290200dc7130382006c0eb915b2039006e37c81fe80330cfc049401795f21d2404640158002047c016850c802315b400780610a19002e071850c801306e40e74007805a000600480530016046c0088001000e111406c90310342007c71d83970a760ecc1e487830305001e0058011000204cc08d800700a600243218b03139e19a400a8a670e12318451f86ef1c7e1acc7a888d1076600743168ef301924bb4145804f0da6026c8f78afb171238e457e83ed015a39ea000c00124610056005811b000e2c0c33480110012190c17c915b237201f4575850918c21c1c3778e7b0d650046005808300a5002e029801100163d948ce8757003e4be436886d9129200d4076825c8017004400b800300160cfc00a801f0b2d002e00480190cd2002c00d89cb0f76298a00dc01b11b21e7c004801100163e7c29a801f13a1006e00480190cd200440059331138201bc92c8a651d822e4200cc00f001200643128b0c8033007c00840178022003c00f81288023003c005800700a600243218b030cd200440948acd002e1164533820500de1c2499882ef147e273c46e88db0df62b74076811d10321bb457d8049005617b42f78aeb15fa064c19991cc802f001c00480530cd22b343218019147e005c201806f139e03840514017802e0f3c0fb88dd1fbe2bac78581e103f63a9457e40199062403c50a88c91c622b3400bcec103ee2baa008c00f000e2c0c334800b00a60024008801700de273c00c88dd11b6236431688fb147e03b41d58add15f614d400d8af914ce141c0158aea80372f8c2f691a91f0500660038b0326223adc3838aeb0a0e076a00bc00f000e2c0c334800b0012190c1d980270806005c00c8f0325f62bf40108aea8033237446c8f0b0f3e403c51f90111fbe2f8c07d81e103f617b457585d915f9005e01281f703b500460078007160619a400580090c86004401384031f0a28fc00182ed201e08fc46888cf119222247188add244a2bf42d487051e06487c613853b15d612a40d140118022001c0078b03001600243a58cd71c022b74376801714ce1c2499882ef097d005e00480070016003c581801115ba1bb433486431f0a010451f861f1ea21dc447d8a150e0a08cc4568f0715f90046003800b001e2c0c1d9801115d60aa40be4011800e19a4004806f139e014c3838eb711b6236447d8a3f01da3e1456e8afb0056299a007c0690031002e0038a970012007c0264007800e002c00880088017014c01180d50012005c334800b0036190c71d82f9001e2b7c4e58a63034a1c2498f86b2804700dc005401782360b5a005c11b0016143c00d80530012005c053852f00b22b7c21e8167040204840008f74802f014c06a8023002e1424004811b04d2209446c879f0a5e014c06a8e3f1395005e02980d50012046c287802504d22b2c4e68a3d087a1bbc71f839f002e23443f281210d7e1c242da80ce8047002400d8aed02220824520401b8a56002200cc04b02f9001e0048007001e14ac0258ade801f14bc004400780120164004800b000e094c1348643087a1534297800f002e006448187830fca23241bf86bf05bd0066004850f0dd61bbc017819e802f005c35c86b51d96146200bc9030fca0334464400f8012002c00786430a5e001c12983730a1e014c1cb8041005e038c2d38bd101122842007c54d087a21d446888dd26124c4c36086b50a320ddc481400b85a20022003c00905a2002429780090a562b7c004826906e62b2400389cb087a153402a8a3a8013014c005800902f9002e005803d00da03ac004808d25fa236c43185450e0e02fc007816d028d003e22292c100da03ac005803d0e0e002404692fd11b6218c2a280bf028e101c094801702c22374444805d09763924200919d001d005e38986f90c022234756873c8013017c00c806d01d6002c01e8669104a23743ff88db095e1c1c07881ab0242014c05f801b01b6002404191ab055603da004c0db01e2002c01e806d01d6045499a80f7002e0f14004401781b601b4075800b007a1c1c3a68109002e0bac37c91ef1c6600ea00dc06d01d6002c01e8669104a23740788053095e1c1c00c81ab024210f40d3856d022e04349118001022a48c407b8123024a4acc2d5819c803301b4075800b007a19a441288dd11b612bc078843d0402014c090806d01d6002c01e87070e9a0064084812d02ea059c90680c925da036c369809b23de005a00cc12107661ffc03680eb001600f400d86690e9a002407b817906fe0df48f6811922b202fc081816d1c5e00ea004c1a702ce) (q (ReplayFast.packedGroup 4 0x24001800b09760014200801701ba014c000844503be4104008815700c5000e001800b0976001420086e7027e3cfc0298001027e1d5c22281df01d2019c014400580161b643688009000600143ab834f001d002e97c80528013002c0298001000600143ab8169088a04e43b080130e2e0f7425d81f1001a100401281e70011004e97c800102d21d8409c86d9097607c400681e7003a369c09a815717e5002e00081c3037e075c02281d300a60fec06b84bd00460312004c1dd00c9000e00580090032000c09a856500660004723801522be0dbc043400b8006006400485650015000e001801b003200242b283c50066000409a8757088a3d8c03386d9002a071400980431292474200dc009008e000e0018001003200242b281350066006c72381bf002900260738009035d00566538015191d006e000808b25f212ec0f8400980a604d400080bf0012036c09c80f70036005c7be8143208200f402b81070a76080c383888f01e2020408140098012094c1818003003e0524084401f802e014c00082eb064e04fc00d90090286076401e801f017e066c081400980020c0c00d8017022a06c400c80f10aca19d401e845111ba214c004802701aa02fc01f80f70042186a013c001002e009c01c4009800206c400b81b50392002401c40278366) (ReplayFast.packedGroup 0 0xe05f492c817d026a002c25d8005080200048ce80528003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30514 : (runProg 6 (evenMask 217) (s30514,get4 s30514 0) p30514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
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
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h74 h78 h79 h96 h100 h103 h106 h110 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s30514 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3534,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z967,Z5185,Z967,Z967⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),Z6178,(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨(R u124 Z2694 124),(R Z7790 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u78 Z262 78),Z3762,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1125,Z5481,Z1125,Z1125⟩,⟨Z2001,Z6426,Z2001,Z2001⟩,(R u117 Z2843 117)⟩,⟨⟨(R u4 Z551 4),(R (R Z4204 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1280 121),(R (R Z5630 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2264,(R Z6670 u64 64),Z2264,Z2264⟩,(R u121 Z2981 121)⟩,⟨⟨(R u79 Z748 79),(R Z4572 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1464,(R Z5781 u106 106),Z1464,Z1464⟩,⟨Z2472,(R Z7342 u64 64),Z2472,Z2472⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),Z5250,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1817 u103 103),(R Z6232 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2737 117),(R Z7847 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3803,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1161,(R (R Z5519 u32 32) u96 96),Z1161,Z1161⟩,⟨(R (R Z2078 u100 100) u103 103),Z6484,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,Z2902⟩,⟨⟨Z599,Z4364,Z599,Z599⟩,⟨(R u74 Z1331 74),(R (R Z5652 u32 32) u96 96),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R Z2345 u110 110),Z6781,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u121 Z3040 121)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4668,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u78 Z1532 78),Z5830,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2505,(R Z7478 u64 64),Z2505,Z2505⟩,Z3337⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3641,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),(R (R Z5345 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1891 53),Z6314,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2754 53)⟩,⟨⟨(R u68 Z373 68),Z3854,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1182,(R (R Z5593 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u46 Z2147 46),Z6538,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u79 Z637 79),(R (R Z4443 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1384,Z5686,Z1384,Z1384⟩,⟨Z2404,(R Z6958 u64 64),Z2404,Z2404⟩,(R u124 Z3101 124)⟩,⟨⟨Z882,(R (R Z5089 u32 32) u96 96),Z882,Z882⟩,⟨(R (R Z1577 u15 15) u32 32),Z5986,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2583,(R Z7596 u64 64),Z2583,Z2583⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3718,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1098,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1098,Z1098⟩,⟨Z1954,Z6374,Z1954,Z1954⟩,(R u117 Z2787 117)⟩,⟨⟨(R u78 (R u74 Z472 74) 78),Z3886,(R u78 (R u74 Z472 74) 78),(R u78 (R u74 Z472 74) 78)⟩,⟨(R Z1230 u96 96),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2223,Z6610,Z2223,Z2223⟩,(R u121 Z2941 121)⟩,⟨⟨(R u79 Z732 79),Z4480,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5734 u103 103),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u79 Z2437 79),Z7034,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3199⟩,⟨⟨Z917,Z5134,Z917,Z917⟩,⟨(R u65 Z1689 65),Z6052,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,(R Z7677 u64 64),Z2659,Z2659⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3546,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R (R Z5209 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1770,Z6188,Z1770,Z1770⟩,⟨(R u124 Z2701 124),Z7806,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z270,Z3778,Z270,Z270⟩,⟨Z1129,Z5494,Z1129,Z1129⟩,⟨Z2033,(R Z6446 u64 64),Z2033,Z2033⟩,Z2878⟩,⟨⟨(R u4 Z564 4),Z4236,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1310,(R (R Z5634 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u124 Z2278 124),Z6682,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u79 Z752 79),Z4600,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1473,Z5795,Z1473,Z1473⟩,⟨Z2487,Z7383,Z2487,Z2487⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3593,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z5277,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),Z6246,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2741 117)⟩,⟨⟨(R u4 Z345 4),Z3823,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1165,(R Z5549 u106 106),Z1165,Z1165⟩,⟨Z2083,(R Z6491 u64 64),Z2083,Z2083⟩,Z2906⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4416,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1346,(R Z5663 u106 106),Z1346,Z1346⟩,⟨(R u46 Z2350 46),Z6821,(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u79 Z791 79),Z4713,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u78 Z1536 78),Z5845,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7510,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3353⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3647,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R (R Z5350 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),Z6330,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2758 53)⟩,⟨⟨Z384,Z3873,Z384,Z384⟩,⟨(R Z1203 u32 32),(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2196,Z6558,Z2196,Z2196⟩,(R u57 Z2929 57)⟩,⟨⟨(R u79 Z641 79),(R (R Z4449 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1389,Z5703,Z1389,Z1389⟩,⟨Z2412,Z6976,Z2412,Z2412⟩,Z3105⟩,⟨⟨Z892,(R (R (R Z5116 u32 32) u96 96) u103 103),Z892,Z892⟩,⟨(R u79 Z1593 79),Z6002,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2606,(R Z7631 u64 64),Z2606,Z2606⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3726,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1105,(R (R Z5436 u32 32) u96 96),Z1105,Z1105⟩,⟨(R Z1972 u110 110),Z6394,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u53 Z2808 53)⟩,⟨⟨(R Z514 u15 15),Z3954,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1235,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1235,Z1235⟩,⟨Z2230,(R Z6628 u64 64),Z2230,Z2230⟩,(R u121 Z2945 121)⟩,⟨⟨(R u79 Z736 79),Z4508,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u124 Z1429 124),(R Z5746 u103 103),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u79 Z2446 79),Z7197,(R u79 Z2446 79),(R u79 Z2446 79)⟩,(R Z3208 u110 110)⟩,⟨⟨Z938,(R Z5146 u103 103),Z938,Z938⟩,⟨(R u65 Z1700 65),Z6070,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,(R Z7687 u64 64),Z2663,Z2663⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3551,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1788,Z6206,Z1788,Z1788⟩,⟨(R Z2715 u100 100),(R Z7822 u64 64),(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R Z302 u15 15),Z3784,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1146,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1146,Z1146⟩,⟨Z2052,Z6458,Z2052,Z2052⟩,(R Z2884 u64 64)⟩,⟨⟨(R u68 Z580 68),(R (R Z4264 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u74 Z1317 74),(R (R Z5639 u32 32) u96 96),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u46 Z2299 46),(R Z6706 u64 64),(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u79 Z756 79),Z4624,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1497,Z5809,Z1497,Z1497⟩,⟨Z2497,Z7429,Z2497,Z2497⟩,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3611,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1018,(R (R Z5314 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u4 Z1836 4),Z6270,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2745 117)⟩,⟨⟨(R u4 Z352 4),Z3829,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1174,Z5575,Z1174,Z1174⟩,⟨(R u57 Z2100 57),Z6502,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z2910⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1358,(R Z5668 u106 106),Z1358,Z1358⟩,⟨(R u46 Z2356 46),(R Z6862 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R u124 Z3092 124)⟩,⟨⟨Z833,(R Z5063 u106 106),Z833,Z833⟩,⟨(R Z1548 u96 96),Z5903,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7530 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3372⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3683,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1070,Z5390,Z1070,Z1070⟩,⟨(R u46 Z1929 46),(R Z6348 u64 64),(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3877,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1209,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1209,Z1209⟩,⟨Z2210,(R Z6568 u64 64),Z2210,Z2210⟩,(R u121 Z2933 121)⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R Z4461 u32 32) u96 96),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1393,(R Z5717 u103 103),Z1393,Z1393⟩,⟨(R Z2423 u15 15),(R Z7000 u64 64),(R Z2423 u15 15),(R Z2423 u15 15)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z903,(R (R Z5120 u32 32) u96 96),Z903,Z903⟩,⟨Z1597,Z6022,Z1597,Z1597⟩,⟨Z2611,(R Z7659 u64 64),Z2611,Z2611⟩,Z3428⟩⟩,⟨⟨⟨Z228,Z3733,Z228,Z228⟩,⟨Z1115,(R (R Z5442 u32 32) u96 96),Z1115,Z1115⟩,⟨(R Z1976 u110 110),Z6406,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u53 Z2818 53)⟩,⟨⟨(R Z519 u15 15),Z4141,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u121 Z1265 121),(R (R Z5620 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2236,Z6646,Z2236,Z2236⟩,(R u57 Z2954 57)⟩,⟨⟨(R u79 Z740 79),(R Z4528 u103 103),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R Z1441 u96 96),(R Z5761 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u46 Z2456 46),Z7243,(R u46 Z2456 46),(R u46 Z2456 46)⟩,(R Z3233 u64 64)⟩,⟨⟨Z948,Z5158,Z948,Z948⟩,⟨Z1726,Z6082,Z1726,Z1726⟩,⟨Z2669,(R Z7753 u64 64),Z2669,Z2669⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R Z5241 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6222,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u53 Z2729 53),Z7834,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3794,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1156,(R (R Z5514 u32 32) u96 96),Z1156,Z1156⟩,⟨Z2071,Z6469,Z2071,Z2071⟩,Z2895⟩,⟨⟨(R u74 (R u68 Z587 68) 74),Z4336,(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1325,(R (R Z5645 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2321,Z6716,Z2321,Z2321⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4644,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1505,Z5818,Z1505,Z1505⟩,⟨(R Z2501 u110 110),Z7447,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3319⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3633,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1874 53),Z6302,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2750 117)⟩,⟨⟨(R u68 Z366 68),Z3835,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1178,(R (R Z5589 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u121 Z2125 121),Z6524,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u78 Z632 78),(R (R Z4436 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1372,Z5681,Z1372,Z1372⟩,⟨(R u46 Z2365 46),(R Z6931 u64 64),(R u46 Z2365 46),(R u46 Z2365 46)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u65 Z851 65),Z5071,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1568,Z5970,Z1568,Z1568⟩,⟨Z2576,Z7576,Z2576,Z2576⟩,Z3378⟩⟩,⟨⟨⟨Z175,Z3691,Z175,Z175⟩,⟨Z1088,Z5411,Z1088,Z1088⟩,⟨(R u46 Z1938 46),Z6362,(R u46 Z1938 46),(R u46 Z1938 46)⟩,(R u117 Z2783 117)⟩,⟨⟨(R u65 Z424 65),Z3882,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1218,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1218,Z1218⟩,⟨Z2219,(R Z6598 u64 64),Z2219,Z2219⟩,(R u121 Z2937 121)⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z4467 u32 32) u96 96),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R Z1415 u32 32),(R Z5725 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2430,Z7024,Z2430,Z2430⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z913 u66 66),(R (R Z5125 u32 32) u96 96),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1659,Z6036,Z1659,Z1659⟩,⟨Z2635,Z7670,Z2635,Z2635⟩,Z3445⟩⟩,⟨⟨⟨(R Z253 u14 14),Z3753,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1119,Z5452,Z1119,Z1119⟩,⟨Z1986,Z6416,Z1986,Z1986⟩,(R u53 Z2822 53)⟩,⟨⟨Z535,Z4173,Z535,Z535⟩,⟨(R u121 Z1274 121),(R (R Z5625 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2240,Z6661,Z2240,Z2240⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u79 Z744 79),(R Z4552 u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1453,(R Z5767 u106 106),Z1453,Z1453⟩,⟨Z2463,(R Z7277 u64 64),Z2463,Z2463⟩,Z3246⟩,⟨⟨Z958,Z5173,Z958,Z958⟩,⟨Z1736,(R Z6098 u64 64),Z1736,Z1736⟩,⟨(R Z2690 u60 60),(R Z7767 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z968,Z5192,Z968,Z968⟩,⟨(R (R Z1763 u66 66) u106 106),Z6182,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨Z2696,(R Z7796 u64 64),Z2696,Z2696⟩⟩,⟨⟨(R u78 Z263 78),Z3763,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1126,Z5486,Z1126,Z1126⟩,⟨Z2030,Z6430,Z2030,Z2030⟩,(R u117 Z2845 117)⟩,⟨⟨(R u4 Z554 4),(R Z4212 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1288,(R (R Z5631 u32 32) u96 96),Z1288,Z1288⟩,⟨(R Z2267 u60 60),(R Z6671 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z2999⟩,⟨⟨(R u79 Z749 79),(R Z4576 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1469,Z5789,Z1469,Z1469⟩,⟨(R Z2479 u64 64),(R Z7361 u64 64),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3586,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),Z5256,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),Z6234,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2738 117),(R Z7852 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3805,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1162,(R (R Z5520 u32 32) u96 96),Z1162,Z1162⟩,⟨(R (R Z2079 u100 100) u103 103),Z6486,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,Z2903⟩,⟨⟨Z618,Z4368,Z618,Z618⟩,⟨(R u74 Z1334 74),(R Z5655 u103 103),(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨(R Z2346 u110 110),Z6785,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4676,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1533,Z5831,Z1533,Z1533⟩,⟨(R Z2506 u110 110),(R Z7482 u64 64),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3341⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3642,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),(R (R Z5346 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),Z6318,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2755 53)⟩,⟨⟨(R u68 Z377 68),Z3861,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1186,(R (R Z5594 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z2160 u10 10),Z6544,(R Z2160 u10 10),(R Z2160 u10 10)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u79 Z638 79),(R (R Z4444 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1386,Z5687,Z1386,Z1386⟩,⟨Z2406,Z6968,Z2406,Z2406⟩,(R u124 Z3102 124)⟩,⟨⟨Z885,(R (R Z5102 u32 32) u96 96),Z885,Z885⟩,⟨Z1590,Z5990,Z1590,Z1590⟩,⟨Z2585,(R Z7617 u64 64),Z2585,Z2585⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3719,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1100,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1100,Z1100⟩,⟨Z1963,Z6378,Z1963,Z1963⟩,(R u117 Z2788 117)⟩,⟨⟨(R u78 (R u74 Z478 74) 78),Z3910,(R u78 (R u74 Z478 74) 78),(R u78 (R u74 Z478 74) 78)⟩,⟨(R Z1232 u96 96),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2224,Z6618,Z2224,Z2224⟩,(R u121 Z2942 121)⟩,⟨⟨(R u79 Z733 79),Z4484,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1422,(R Z5736 u103 103),Z1422,Z1422⟩,⟨Z2439,(R Z7035 u64 64),Z2439,Z2439⟩,(R Z3205 u110 110)⟩,⟨⟨Z922,Z5136,Z922,Z922⟩,⟨(R u65 Z1692 65),Z6054,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2660,Z7679,Z2660,Z2660⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R (R Z5222 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1773,Z6190,Z1773,Z1773⟩,⟨(R u124 Z2703 124),(R Z7807 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u78 Z274 78),Z3780,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1134,Z5501,Z1134,Z1134⟩,⟨Z2038,(R Z6448 u64 64),Z2038,Z2038⟩,(R Z2880 u64 64)⟩,⟨⟨(R u4 Z566 4),Z4248,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1311 u10 10),(R (R Z5636 u32 32) u96 96),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u124 Z2287 124),(R Z6686 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u79 Z753 79),Z4608,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1481,Z5800,Z1481,Z1481⟩,⟨Z2488,Z7385,Z2488,Z2488⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3594,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z5285,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),Z6254,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2742 117)⟩,⟨⟨(R u4 Z346 4),Z3826,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1167,Z5551,Z1167,Z1167⟩,⟨(R u57 Z2086 57),(R Z6492 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2907⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4421 u32 32) u96 96),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1347,(R Z5664 u106 106),Z1347,Z1347⟩,⟨(R u46 Z2351 46),Z6823,(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R u124 Z3088 124)⟩,⟨⟨(R u79 Z793 79),Z4716,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u78 Z1543 78),Z5852,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7511 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3355⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3649,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R (R Z5351 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1917 117),Z6338,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2759 53)⟩,⟨⟨Z387,Z3874,Z387,Z387⟩,⟨(R Z1204 u32 32),(R (R (R Z5599 u32 32) u96 96) u103 103),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2198,Z6562,Z2198,Z2198⟩,(R u121 Z2930 121)⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R (R Z4452 u32 32) u96 96),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1390,Z5707,Z1390,Z1390⟩,⟨Z2413,Z6979,Z2413,Z2413⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z895,(R (R (R Z5117 u32 32) u96 96) u106 106),Z895,Z895⟩,⟨Z1594,Z6006,Z1594,Z1594⟩,⟨Z2607,Z7641,Z2607,Z2607⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3727,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1108,(R (R Z5437 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1973,(R Z6398 u64 64),Z1973,Z1973⟩,(R u53 Z2809 53)⟩,⟨⟨(R Z515 u15 15),(R (R Z4137 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u57 Z1239 57),(R (R Z5617 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2233,Z6630,Z2233,Z2233⟩,(R u57 Z2951 57)⟩,⟨⟨(R u79 Z737 79),(R (R Z4516 u103 103) u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u124 Z1430 124),(R Z5752 u103 103),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2448 u103 103),Z7227,(R Z2448 u103 103),(R Z2448 u103 103)⟩,(R Z3209 u110 110)⟩,⟨⟨Z940,(R Z5149 u106 106),Z940,Z940⟩,⟨Z1706,Z6074,Z1706,Z1706⟩,⟨Z2665,(R Z7696 u64 64),Z2665,Z2665⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R (R Z5238 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1789,Z6208,Z1789,Z1789⟩,⟨(R u53 Z2721 53),Z7824,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3786,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1151,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1151,Z1151⟩,⟨Z2055,Z6462,Z2055,Z2055⟩,(R Z2885 u64 64)⟩,⟨⟨(R u68 Z581 68),Z4309,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1319,(R (R Z5641 u32 32) u96 96),Z1319,Z1319⟩,⟨(R u46 Z2302 46),(R Z6708 u64 64),(R u46 Z2302 46),(R u46 Z2302 46)⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u79 Z757 79),Z4628,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1498,Z5810,Z1498,Z1498⟩,⟨Z2498,Z7431,Z2498,Z2498⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3613,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R (R Z5327 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u4 Z1837 4),(R Z6292 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2747 117)⟩,⟨⟨(R u4 Z353 4),Z3830,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1175,Z5586,Z1175,Z1175⟩,⟨(R u57 Z2102 57),Z6506,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z2911⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1363,(R Z5670 u106 106),Z1363,Z1363⟩,⟨(R u46 Z2359 46),(R Z6873 u64 64),(R u46 Z2359 46),(R u46 Z2359 46)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u65 Z840 65),Z5064,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,Z5954,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7551 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3684,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1076,Z5403,Z1076,Z1076⟩,⟨Z1931,Z6350,Z1931,Z1931⟩,(R u117 Z2780 117)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3879,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1211,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1211,Z1211⟩,⟨Z2212,Z6570,Z2212,Z2212⟩,(R u121 Z2934 121)⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R Z4463 u32 32) u96 96),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1394,(R Z5719 u103 103),Z1394,Z1394⟩,⟨(R Z2425 u15 15),(R Z7008 u64 64),(R Z2425 u15 15),(R Z2425 u15 15)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z905,(R (R Z5121 u32 32) u96 96),Z905,Z905⟩,⟨(R u79 Z1598 79),(R Z6026 u64 64),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2613,Z7661,Z2613,Z2613⟩,Z3430⟩⟩,⟨⟨⟨(R Z249 u14 14),Z3735,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1116,Z5446,Z1116,Z1116⟩,⟨Z1981,Z6410,Z1981,Z1981⟩,(R u53 Z2819 53)⟩,⟨⟨(R u79 Z525 79),Z4153,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u121 Z1268 121),(R (R Z5621 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2237,(R Z6650 u64 64),Z2237,Z2237⟩,(R u57 Z2955 57)⟩,⟨⟨(R u79 Z741 79),(R Z4532 u103 103),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1447,(R Z5762 u106 106),Z1447,Z1447⟩,⟨(R u46 Z2458 46),Z7246,(R u46 Z2458 46),(R u46 Z2458 46)⟩,(R Z3234 u64 64)⟩,⟨⟨Z950,Z5163,Z950,Z950⟩,⟨Z1729,Z6090,Z1729,Z1729⟩,⟨Z2670,Z7754,Z2670,Z2670⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3577,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R (R Z5243 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6224,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u53 Z2732 53),(R Z7836 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3799,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1157,(R (R Z5515 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2072,Z6470,Z2072,Z2072⟩,Z2897⟩,⟨⟨(R u68 Z589 68),Z4340,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u74 Z1326 74),(R (R Z5646 u32 32) u96 96),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2334,Z6719,Z2334,Z2334⟩,(R u121 Z3037 121)⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4652,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1507,Z5821,Z1507,Z1507⟩,⟨(R Z2502 u110 110),Z7448,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3323⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3635,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1041 53),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1879 53),Z6306,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u68 Z367 68),Z3837,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1179,(R (R Z5590 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u121 Z2126 121),Z6526,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u78 Z633 78),(R (R Z4437 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1373,Z5682,Z1373,Z1373⟩,⟨Z2401,Z6934,Z2401,Z2401⟩,(R u124 Z3098 124)⟩,⟨⟨Z859,(R (R Z5075 u32 32) u96 96),Z859,Z859⟩,⟨Z1571,Z5974,Z1571,Z1571⟩,⟨Z2577,(R Z7577 u64 64),Z2577,Z2577⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3692,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1090,(R (R Z5418 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u46 Z1939 46),Z6364,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u117 Z2784 117)⟩,⟨⟨(R u65 Z427 65),Z3883,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1221,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1221,Z1221⟩,⟨Z2220,(R Z6600 u64 64),Z2220,Z2220⟩,(R u121 Z2938 121)⟩,⟨⟨(R u78 Z692 78),(R (R Z4468 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1416 u32 32) u60 60),(R Z5727 u103 103),(R (R Z1416 u32 32) u60 60),(R (R Z1416 u32 32) u60 60)⟩,⟨(R u79 Z2431 79),(R Z7026 u64 64),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3158⟩,⟨⟨(R Z914 u66 66),(R (R Z5126 u32 32) u96 96),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u1 Z1663 1),Z6042,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,(R Z7672 u64 64),Z2639,Z2639⟩,Z3446⟩⟩,⟨⟨⟨(R Z254 u14 14),Z3754,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1121,(R Z5468 u106 106),Z1121,Z1121⟩,⟨Z1990,Z6418,Z1990,Z1990⟩,(R u117 Z2833 117)⟩,⟨⟨(R u79 Z538 79),Z4185,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u121 Z1276 121),(R (R Z5626 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2241,Z6662,Z2241,Z2241⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u79 Z745 79),(R Z4556 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1455,(R Z5768 u106 106),Z1455,Z1455⟩,⟨(R u46 Z2465 46),Z7280,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3247⟩,⟨⟨Z961,Z5174,Z961,Z961⟩,⟨Z1744,(R Z6100 u64 64),Z1744,Z1744⟩,⟨(R Z2691 u60 60),(R Z7768 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3540,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z969,(R (R Z5195 u32 32) u96 96),Z969,Z969⟩,⟨(R (R (R Z1764 u66 66) u100 100) u106 106),Z6184,(R (R (R Z1764 u66 66) u100 100) u106 106),(R (R (R Z1764 u66 66) u100 100) u106 106)⟩,⟨(R u124 Z2697 124),Z7797,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u78 Z268 78),Z3775,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1127,Z5492,Z1127,Z1127⟩,⟨Z2031,Z6440,Z2031,Z2031⟩,(R u117 Z2847 117)⟩,⟨⟨(R u4 Z555 4),Z4220,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1299,(R (R Z5632 u32 32) u96 96),Z1299,Z1299⟩,⟨(R Z2268 u60 60),(R Z6672 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u79 Z750 79),(R Z4584 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1470,Z5790,Z1470,Z1470⟩,⟨Z2485,Z7364,Z2485,Z2485⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3589,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u68 Z1008 68),(R Z5263 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),Z6238,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2739 117)⟩,⟨⟨(R u4 Z340 4),Z3806,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1163,Z5530,Z1163,Z1163⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z6489 u64 64),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,Z2904⟩,⟨⟨Z619,(R (R Z4369 u32 32) u96 96),Z619,Z619⟩,⟨Z1336,(R Z5657 u103 103),Z1336,Z1336⟩,⟨Z2347,Z6787,Z2347,Z2347⟩,(R u124 Z3084 124)⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4704,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u78 Z1534 78),Z5837,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2507,(R Z7487 u64 64),Z2507,Z2507⟩,Z3351⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3644,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),(R (R Z5347 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1905 117),Z6322,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2756 53)⟩,⟨⟨(R u68 Z378 68),Z3866,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1195,(R (R Z5596 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2189,Z6546,Z2189,Z2189⟩,(R u57 Z2927 57)⟩,⟨⟨(R u79 Z639 79),(R (R Z4445 u32 32) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1387,Z5692,Z1387,Z1387⟩,⟨Z2407,(R Z6970 u64 64),Z2407,Z2407⟩,(R u124 Z3103 124)⟩,⟨⟨Z887,(R Z5105 u106 106),Z887,Z887⟩,⟨(R u79 Z1591 79),Z5994,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2601,Z7620,Z2601,Z2601⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3721,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1101,(R (R Z5434 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1966,Z6382,Z1966,Z1966⟩,(R u117 Z2789 117)⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u106 106),Z3914,(R (R u74 (R Z490 u66 66) 74) u106 106),(R (R u74 (R Z490 u66 66) 74) u106 106)⟩,⟨(R Z1233 u96 96),(R (R (R Z5613 u32 32) u96 96) u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2225,Z6622,Z2225,Z2225⟩,(R u121 Z2943 121)⟩,⟨⟨(R u79 Z734 79),Z4488,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1423,(R Z5737 u103 103),Z1423,Z1423⟩,⟨(R u79 Z2440 79),(R Z7036 u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3206⟩,⟨⟨Z928,(R Z5141 u103 103),Z928,Z928⟩,⟨(R u65 Z1694 65),Z6058,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2661,(R Z7681 u64 64),Z2661,Z2661⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3548,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R (R Z5235 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1782,Z6194,Z1782,Z1782⟩,⟨(R u124 Z2707 124),Z7820,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z277 u66 66),Z3782,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1135,Z5508,Z1135,Z1135⟩,⟨Z2039,Z6450,Z2039,Z2039⟩,(R Z2881 u64 64)⟩,⟨⟨(R u74 (R u68 Z574 68) 74),Z4252,(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨(R Z1313 u10 10),(R (R Z5637 u32 32) u96 96),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z6688 u64 64),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u79 Z754 79),Z4616,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1495,Z5801,Z1495,Z1495⟩,⟨Z2489,(R Z7387 u64 64),Z2489,Z2489⟩,Z3298⟩⟩,⟨⟨⟨Z88,Z3596,Z88,Z88⟩,⟨(R u68 Z1015 68),Z5290,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1833 4),Z6262,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2743 117)⟩,⟨⟨(R u4 Z347 4),Z3827,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1169,Z5559,Z1169,Z1169⟩,⟨(R u57 Z2089 57),Z6494,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2908⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4424 u32 32) u96 96),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1349,(R Z5665 u106 106),Z1349,Z1349⟩,⟨(R u46 Z2353 46),(R Z6828 u64 64),(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u78 Z797 78),Z4732,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u78 Z1545 78),Z5855,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7520,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3357⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3651,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R Z5353 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,Z6342,Z1924,Z1924⟩,(R u53 Z2760 53)⟩,⟨⟨(R u1 Z398 1),Z3875,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u32 32),(R (R (R Z5600 u32 32) u96 96) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2200,Z6564,Z2200,Z2200⟩,(R u121 Z2931 121)⟩,⟨⟨(R u78 Z680 78),(R (R Z4453 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1391,(R (R Z5715 u103 103) u106 106),Z1391,Z1391⟩,⟨Z2415,(R Z6981 u64 64),Z2415,Z2415⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z899,(R (R Z5118 u32 32) u96 96),Z899,Z899⟩,⟨(R u79 Z1595 79),Z6010,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2608,(R Z7642 u64 64),Z2608,Z2608⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3729,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1113,(R (R Z5439 u32 32) u96 96),Z1113,Z1113⟩,⟨(R Z1974 u110 110),(R Z6400 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u53 Z2810 53)⟩,⟨⟨Z517,(R (R Z4139 u32 32) u96 96),Z517,Z517⟩,⟨(R u57 Z1242 57),(R (R Z5618 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2234,Z6634,Z2234,Z2234⟩,(R u57 Z2952 57)⟩,⟨⟨(R u79 Z738 79),(R Z4520 u103 103),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u124 Z1435 124),(R Z5753 u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2454,(R Z7237 u64 64),Z2454,Z2454⟩,Z3211⟩,⟨⟨Z941,(R Z5150 u106 106),Z941,Z941⟩,⟨Z1712,Z6076,Z1712,Z1712⟩,⟨Z2666,(R Z7740 u64 64),Z2666,Z2666⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R (R Z5239 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1790,Z6210,Z1790,Z1790⟩,⟨(R u53 Z2725 53),Z7830,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3787,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1153,(R (R Z5512 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2056,Z6466,Z2056,Z2056⟩,Z2891⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R (R Z4320 u32 32) u96 96),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨(R u74 Z1320 74),(R (R Z5642 u32 32) u96 96),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u46 Z2304 46),(R Z6710 u64 64),(R u46 Z2304 46),(R u46 Z2304 46)⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z758,Z4632,Z758,Z758⟩,⟨Z1499,Z5816,Z1499,Z1499⟩,⟨Z2499,(R Z7433 u64 64),Z2499,Z2499⟩,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3620,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5330 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),Z6294,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2748 117)⟩,⟨⟨(R u68 Z361 68),Z3832,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1176,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1176,Z1176⟩,⟨(R u121 Z2121 121),Z6508,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1367,Z5675,Z1367,Z1367⟩,⟨(R u46 Z2360 46),Z6914,(R u46 Z2360 46),(R u46 Z2360 46)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u65 Z843 65),Z5068,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1564,Z5962,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7556 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3689,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1078,Z5404,Z1078,Z1078⟩,⟨(R u46 Z1935 46),Z6354,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u117 Z2781 117)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3880,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1212,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1212,Z1212⟩,⟨Z2215,Z6578,Z2215,Z2215⟩,(R u121 Z2935 121)⟩,⟨⟨(R u78 Z686 78),(R (R Z4464 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1396,(R Z5723 u103 103),Z1396,Z1396⟩,⟨(R Z2426 u15 15),(R Z7015 u64 64),(R Z2426 u15 15),(R Z2426 u15 15)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z908,(R (R Z5122 u32 32) u96 96),Z908,Z908⟩,⟨(R u79 Z1599 79),(R Z6028 u64 64),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2623,(R Z7666 u64 64),Z2623,Z2623⟩,Z3441⟩⟩,⟨⟨⟨(R Z250 u14 14),Z3738,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1117,Z5448,Z1117,Z1117⟩,⟨Z1982,Z6412,Z1982,Z1982⟩,(R u53 Z2820 53)⟩,⟨⟨(R u79 Z526 79),Z4157,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u121 Z1270 121),(R (R Z5623 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2238,(R Z6652 u64 64),Z2238,Z2238⟩,(R u57 Z2956 57)⟩,⟨⟨(R u79 Z742 79),(R Z4536 u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1449,(R Z5763 u106 106),Z1449,Z1449⟩,⟨Z2459,(R Z7256 u64 64),Z2459,Z2459⟩,(R Z3235 u64 64)⟩,⟨⟨Z954,Z5165,Z954,Z954⟩,⟨Z1734,Z6092,Z1734,Z1734⟩,⟨Z2679,(R Z7758 u64 64),Z2679,Z2679⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3581,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R (R Z5245 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1815 u100 100),Z6226,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u53 Z2735 53),Z7840,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z330 u103 103),Z3800,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1158,(R (R Z5516 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2076,Z6474,Z2076,Z2076⟩,Z2899⟩,⟨⟨(R u68 Z590 68),Z4344,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u74 Z1328 74),(R (R Z5648 u32 32) u96 96),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R Z2342 u110 110),Z6725,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u121 Z3038 121)⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4656,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1509,Z5822,Z1509,Z1509⟩,⟨(R Z2503 u110 110),(R Z7452 u64 64),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3325⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3637,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z5343 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1885 53),Z6310,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2752 117)⟩,⟨⟨(R u68 Z371 68),Z3839,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1180,(R (R Z5591 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u121 Z2128 121),(R Z6532 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2919 57)⟩,⟨⟨(R u78 Z634 78),(R (R Z4440 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1375,Z5683,Z1375,Z1375⟩,⟨Z2402,Z6940,Z2402,Z2402⟩,(R u124 Z3099 124)⟩,⟨⟨Z864,(R Z5078 u106 106),Z864,Z864⟩,⟨(R (R Z1574 u15 15) u32 32),Z5978,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2581,Z7586,Z2581,Z2581⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3696,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1093,Z5422,Z1093,Z1093⟩,⟨(R u46 Z1942 46),Z6366,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u65 Z428 65),Z3884,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1224,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1224,Z1224⟩,⟨Z2221,Z6602,Z2221,Z2221⟩,(R u121 Z2939 121)⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R Z4472 u103 103),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨(R Z1418 u60 60),(R Z5730 u103 103),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2433,Z7028,Z2433,Z2433⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z915 u66 66),(R Z5127 u103 103),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u1 Z1668 1),Z6046,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2646,Z7673,Z2646,Z2646⟩,Z3469⟩⟩,⟨⟨⟨(R u78 Z256 78),Z3756,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1123,Z5474,Z1123,Z1123⟩,⟨Z1995,Z6422,Z1995,Z1995⟩,(R u117 Z2834 117)⟩,⟨⟨Z543,Z4192,Z543,Z543⟩,⟨(R u121 Z1277 121),(R (R Z5627 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,Z6666,Z2242,Z2242⟩,(R u121 Z2977 121)⟩,⟨⟨(R u79 Z746 79),(R Z4560 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1459,(R Z5769 u106 106),Z1459,Z1459⟩,⟨(R u46 Z2467 46),(R Z7282 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3258⟩,⟨⟨Z964,Z5176,Z964,Z964⟩,⟨(R (R (R Z1760 u66 66) u100 100) u106 106),Z6170,(R (R (R Z1760 u66 66) u100 100) u106 106),(R (R (R Z1760 u66 66) u100 100) u106 106)⟩,⟨(R Z2692 u60 60),(R Z7781 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,Z5204,Z970,Z970⟩,⟨Z1765,Z6186,Z1765,Z1765⟩,⟨Z2699,Z7801,Z2699,Z2699⟩⟩,⟨⟨(R u78 Z269 78),Z3776,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1128,Z5493,Z1128,Z1128⟩,⟨Z2032,Z6442,Z2032,Z2032⟩,Z2859⟩,⟨⟨(R u4 Z563 4),Z4228,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1309 u10 10),(R (R Z5633 u32 32) u96 96),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨(R u124 Z2274 124),Z6678,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u79 Z751 79),Z4592,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1472,Z5794,Z1472,Z1472⟩,⟨Z2486,Z7368,Z2486,Z2486⟩,Z3293⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3591,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5267 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),Z6242,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u4 Z341 4),Z3809,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1164,(R Z5545 u106 106),Z1164,Z1164⟩,⟨(R Z2082 u100 100),(R Z6490 u64 64),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z2905⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4372 u32 32) u96 96),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1341,(R Z5661 u103 103),Z1341,Z1341⟩,⟨(R u46 Z2349 46),(R Z6805 u64 64),(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4708,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1535,Z5838,Z1535,Z1535⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7501,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3352⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3645,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),(R (R Z5348 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),Z6326,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2757 53)⟩,⟨⟨(R u68 Z379 68),Z3868,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1198,(R (R Z5597 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2194,Z6550,Z2194,Z2194⟩,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z640 79),(R (R Z4448 u32 32) u96 96),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1388,Z5700,Z1388,Z1388⟩,⟨Z2409,Z6975,Z2409,Z2409⟩,(R u124 Z3104 124)⟩,⟨⟨Z888,(R (R Z5115 u32 32) u96 96),Z888,Z888⟩,⟨Z1592,Z5998,Z1592,Z1592⟩,⟨Z2602,(R Z7622 u64 64),Z2602,Z2602⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3725,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1103,(R (R Z5435 u32 32) u96 96),Z1103,Z1103⟩,⟨(R Z1971 u110 110),Z6390,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u53 Z2807 53)⟩,⟨⟨Z493,(R (R Z3922 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1234 u96 96),(R (R (R Z5615 u32 32) u96 96) u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2228,(R Z6626 u64 64),Z2228,Z2228⟩,(R u121 Z2944 121)⟩,⟨⟨(R u79 Z735 79),Z4496,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u124 Z1424 124),(R Z5738 u103 103),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u79 Z2443 79),Z7191,(R u79 Z2443 79),(R u79 Z2443 79)⟩,(R Z3207 u110 110)⟩,⟨⟨Z935,(R Z5144 u103 103),Z935,Z935⟩,⟨(R u65 Z1698 65),Z6062,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2662,(R Z7686 u64 64),Z2662,Z2662⟩,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1787,Z6202,Z1787,Z1787⟩,⟨(R u124 Z2710 124),Z7821,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z281,Z3783,Z281,Z281⟩,⟨Z1137,(R (R Z5509 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2044,Z6454,Z2044,Z2044⟩,(R Z2883 u64 64)⟩,⟨⟨(R u68 Z577 68),(R (R Z4261 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1314 u10 10),(R (R Z5638 u32 32) u96 96),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2295,Z6702,Z2295,Z2295⟩,(R u57 Z3015 57)⟩,⟨⟨(R u79 Z755 79),Z4620,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1496,Z5802,Z1496,Z1496⟩,⟨Z2490,Z7428,Z2490,Z2490⟩,(R u124 Z3301 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3606,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),Z5296,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1834 4),Z6266,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2744 117)⟩,⟨⟨(R u4 Z351 4),Z3828,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1172,Z5564,Z1172,Z1172⟩,⟨(R u57 Z2095 57),Z6498,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2909⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1355,(R Z5666 u106 106),Z1355,Z1355⟩,⟨(R u46 Z2354 46),(R Z6847 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u1 Z814 1),(R (R Z5060 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1546 78),Z5868,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7526,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3359⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3677,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),Z5355,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u46 Z1926 46),(R Z6346 u64 64),(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u53 Z2762 53)⟩,⟨⟨(R u1 Z405 1),Z3876,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1208 u32 32),(R (R (R Z5601 u32 32) u96 96) u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2207,(R Z6566 u64 64),Z2207,Z2207⟩,(R u121 Z2932 121)⟩,⟨⟨(R u78 Z681 78),(R (R Z4456 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1392,(R (R Z5716 u103 103) u106 106),Z1392,Z1392⟩,⟨Z2418,(R Z6991 u64 64),Z2418,Z2418⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z901,(R (R Z5119 u32 32) u96 96),Z901,Z901⟩,⟨(R u79 Z1596 79),Z6018,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2610,(R Z7651 u64 64),Z2610,Z2610⟩,Z3427⟩⟩,⟨⟨⟨Z225,Z3732,Z225,Z225⟩,⟨Z1114,(R (R Z5441 u32 32) u96 96),Z1114,Z1114⟩,⟨(R Z1975 u110 110),Z6402,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u53 Z2817 53)⟩,⟨⟨(R Z518 u15 15),(R (R Z4140 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u57 Z1248 57),(R (R Z5619 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2235,Z6642,Z2235,Z2235⟩,(R u57 Z2953 57)⟩,⟨⟨(R u79 Z739 79),(R Z4524 u103 103),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u124 Z1436 124),(R Z5760 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u46 Z2455 46),Z7242,(R u46 Z2455 46),(R u46 Z2455 46)⟩,(R Z3232 u64 64)⟩,⟨⟨Z942,(R Z5155 u106 106),Z942,Z942⟩,⟨Z1724,Z6078,Z1724,Z1724⟩,⟨Z2667,(R Z7747 u64 64),Z2667,Z2667⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3568,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R (R Z5240 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,Z6214,Z1805,Z1805⟩,⟨(R u53 Z2726 53),(R Z7831 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3789,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1155,(R (R Z5513 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2070,Z6468,Z2070,Z2070⟩,Z2893⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R Z4328 u103 103),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨(R u74 Z1322 74),(R (R Z5643 u32 32) u96 96),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2306,(R Z6712 u64 64),Z2306,Z2306⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4636,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1500,Z5817,Z1500,Z1500⟩,⟨Z2500,Z7439,Z2500,Z2500⟩,Z3317⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3632,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5340 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,Z6298,Z1871,Z1871⟩,(R u117 Z2749 117)⟩,⟨⟨(R u68 Z365 68),Z3833,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1177,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1177,Z1177⟩,⟨(R u121 Z2123 121),Z6510,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u78 Z631 78),(R (R Z4433 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1369,Z5680,Z1369,Z1369⟩,⟨(R u46 Z2362 46),(R Z6916 u64 64),(R u46 Z2362 46),(R u46 Z2362 46)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u65 Z849 65),Z5069,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1566,Z5966,Z1566,Z1566⟩,⟨Z2560,Z7567,Z2560,Z2560⟩,Z3376⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u100 100),Z3690,(R (R u68 (R Z174 u66 66) 68) u100 100),(R (R u68 (R Z174 u66 66) 68) u100 100)⟩,⟨Z1087,Z5407,Z1087,Z1087⟩,⟨Z1937,Z6358,Z1937,Z1937⟩,(R u117 Z2782 117)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3881,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1215,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1215,Z1215⟩,⟨Z2216,(R Z6597 u64 64),Z2216,Z2216⟩,(R u121 Z2936 121)⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R (R Z4465 u32 32) u96 96),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1397,(R Z5724 u103 103),Z1397,Z1397⟩,⟨Z2428,(R Z7021 u64 64),Z2428,Z2428⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z911 u66 66),(R (R Z5123 u32 32) u96 96),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R Z1601 u96 96),Z6034,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2634,Z7667,Z2634,Z2634⟩,Z3443⟩⟩,⟨⟨⟨Z251,Z3750,Z251,Z251⟩,⟨Z1118,Z5449,Z1118,Z1118⟩,⟨Z1984,Z6414,Z1984,Z1984⟩,(R u53 Z2821 53)⟩,⟨⟨(R u79 Z531 79),Z4165,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u121 Z1271 121),(R (R Z5624 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2239,Z6654,Z2239,Z2239⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u79 Z743 79),(R Z4548 u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1450,(R Z5766 u106 106),Z1450,Z1450⟩,⟨Z2461,Z7275,Z2461,Z2461⟩,Z3237⟩,⟨⟨Z956,Z5170,Z956,Z956⟩,⟨Z1735,Z6094,Z1735,Z1735⟩,⟨Z2689,(R Z7762 u64 64),Z2689,Z2689⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3583,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z6230 u64 64),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u53 Z2736 53),(R Z7841 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z334,Z3801,Z334,Z334⟩,⟨Z1160,(R (R Z5517 u32 32) u96 96),Z1160,Z1160⟩,⟨(R (R Z2077 u100 100) u103 103),Z6482,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z2901⟩,⟨⟨(R u68 Z592 68),Z4352,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u74 Z1330 74),(R (R Z5649 u32 32) u96 96),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R Z2344 u110 110),(R Z6730 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4660,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1518,Z5823,Z1518,Z1518⟩,⟨(R Z2504 u110 110),Z7462,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3331⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3639,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),(R (R Z5344 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1888 53),Z6313,(R u53 Z1888 53),(R u53 Z1888 53)⟩,Z2753⟩,⟨⟨(R u68 Z372 68),Z3841,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1181,(R (R Z5592 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u46 Z2137 46),Z6534,(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u78 Z635 78),(R (R Z4441 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1381,Z5685,Z1381,Z1381⟩,⟨Z2403,(R Z6945 u64 64),Z2403,Z2403⟩,(R u124 Z3100 124)⟩,⟨⟨Z873,Z5084,Z873,Z873⟩,⟨(R (R Z1576 u15 15) u32 32),Z5982,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2582,(R Z7587 u64 64),Z2582,Z2582⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3713,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1094,(R (R Z5431 u32 32) u96 96),Z1094,Z1094⟩,⟨Z1947,Z6370,Z1947,Z1947⟩,(R u117 Z2786 117)⟩,⟨⟨(R u78 (R u74 Z467 74) 78),Z3885,(R u78 (R u74 Z467 74) 78),(R u78 (R u74 Z467 74) 78)⟩,⟨(R Z1229 u96 96),(R (R (R Z5610 u32 32) u96 96) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2222,Z6606,Z2222,Z2222⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4476 u106 106),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5731 u103 103),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u79 Z2434 79),(R Z7030 u64 64),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3197⟩,⟨⟨(R Z916 u66 66),Z5131,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u1 Z1677 1),Z6050,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2649,Z7675,Z2649,Z2649⟩,Z3470⟩⟩,⟨⟨⟨Z257,Z3760,Z257,Z257⟩,⟨Z1124,Z5476,Z1124,Z1124⟩,⟨Z1998,Z6424,Z1998,Z1998⟩,(R u117 Z2836 117)⟩,⟨⟨Z546,Z4196,Z546,Z546⟩,⟨(R u121 Z1279 121),(R (R Z5628 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2243,(R Z6669 u64 64),Z2243,Z2243⟩,(R u121 Z2979 121)⟩,⟨⟨(R u79 Z747 79),(R Z4564 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1461,(R Z5772 u106 106),Z1461,Z1461⟩,⟨(R u46 Z2469 46),Z7334,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3259⟩,⟨⟨Z966,Z5179,Z966,Z966⟩,⟨(R (R Z1761 u66 66) u100 100),Z6174,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2693,(R Z7786 u64 64),Z2693,Z2693⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30514 ok30514)
