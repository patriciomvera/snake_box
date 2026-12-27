import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s37805 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1007675) (lf 7231817309306648477710) (lf 286725)) (node (lf 88521357615247) (lf 95666437619758) (lf 936849883737489464) (lf 88521357615247)) (node (lf 105015911276715) (lf 918829986595995694) (lf 105015911276715) (lf 105015911276715)) (node (lf 118211661586583) (lf 136347495825508) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1812062219) (lf 3260687) (lf 7305703368091958116372) (lf 1812062219)) (node (lf 15503532199) (lf 981896878013235276) (lf 15503532199) (lf 15503532199)) (node (lf 35738221944865) (lf 981883682330198068) (lf 35738221944865) (lf 35738221944865)) (node (lf 52232909873183) (lf 124804502618132) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 14027071633) (lf 3440955) (lf 8560226081394077073430) (lf 14027071633)) (node (lf 130304812884133) (lf 774706001621647390) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167996995) (lf 116554944118848) (lf 5167996995) (lf 5167996995)) (node (lf 131407277777063) (lf 1022421580158320678) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12416393365) (lf 3457383) (lf 999887084515459104) (lf 12416393365)) (node (lf 1466515) (lf 9298275992726942973982) (lf 1466515) (lf 1466515)) (node (lf 5436465229) (lf 9372081008709192351820) (lf 5436465229) (lf 5436465229)) (node (lf 8523751535) (lf 138002668683344) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 1204363) (lf 69826975227967) (lf 747675609643401230) (lf 1204363)) (node (lf 122606218043535) (lf 927840488345157684) (lf 8191291221909447508030) (lf 122606218043535)) (node (lf 68723839311925) (lf 8043735274921919152174) (lf 68723839311925) (lf 68723839311925)) (node (lf 136354006221012) (lf 1022399588180606988) (lf 136354006221012) (lf 136354006221012))) (node (node (lf 9887797121270128132100) (lf 3244315) (lf 8560226080294565445652) (lf 9887797121270128132100)) (node (lf 7046897705) (lf 963886877550231636) (lf 7046897705) (lf 7046897705)) (node (lf 14161600707) (lf 102261292793914) (lf 14161600707) (lf 14161600707)) (node (lf 1144036915530088654) (lf 124804636835862) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 12013756563) (lf 3293509) (lf 8560117997202043240474) (lf 12013756563)) (node (lf 91277957943850287122169870) (lf 837756396404949022) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388921925) (lf 126450683117632) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807456308923179341512744) (lf 1022435874480783408) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12550627467) (lf 3391859) (lf 891802892347424804) (lf 12550627467)) (node (lf 99517816152213) (lf 8043591158634331406380) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107586627) (lf 9372081009808703979598) (lf 6107586627) (lf 6107586627)) (node (lf 7584161873) (lf 7231790286609372577804) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 122887) (lf 8389599297) (lf 882783598464761870) (lf 122887)) (node (lf 88521290481808) (lf 1135009369739460666) (lf 8560289163674697580624) (lf 88521290481808)) (node (lf 35738356244511) (lf 837768494254080052) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066907) (lf 1044959917515800588) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 81605370723245044522893318) (lf 3309861) (lf 7674566193072293806102) (lf 81605370723245044522893318)) (node (lf 3959775243) (lf 119855828041818) (lf 3959775243) (lf 3959775243)) (node (lf 954875284410613892) (lf 963872582355566650) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 761945) (lf 1044959918455324698) (lf 761945) (lf 761945))) (node (node (lf 14295441557) (lf 3490127) (lf 6789194540624220913696) (lf 14295441557)) (node (lf 8781505959783715651726) (lf 7600977379558972555294) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886822541) (lf 8043708269816829296716) (lf 130305886822541) (lf 130305886822541)) (node (lf 109412288176133264657432618) (lf 1022424880169648188) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12684894357) (lf 3383707) (lf 7674674293757002055728) (lf 12684894357)) (node (lf 12819259559) (lf 1135001672419377196) (lf 12819259559) (lf 12819259559)) (node (lf 51132995510293) (lf 1035944470044786772) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056403) (lf 7969786150348663422988) (lf 2056403) (lf 2056403)))) (node (node (node (lf 598057) (lf 3383707) (lf 7674539170375017906196) (lf 598057)) (node (lf 88255274378863047984037892) (lf 126452897726528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 918833287546896436) (lf 12819226783) (lf 12819226783)) (node (lf 68725718556749) (lf 1022435872199081998) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 3288473615) (lf 3244337) (lf 8191147084731138834454) (lf 3288473615)) (node (lf 33538124849165) (lf 1135033558995271782) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035945575395639430) (lf 981896874993221696) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1859747) (lf 1022413883442593828) (lf 1859747) (lf 1859747))) (node (node (lf 1253401) (lf 3391835) (lf 8191201133424225517600) (lf 1253401)) (node (lf 97318524526761) (lf 963857188387471390) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609573945547) (lf 8486484170782192386124) (lf 122609573945547) (lf 122609573945547)) (node (lf 7584194661) (lf 1022439173955239998) (lf 7584194661) (lf 7584194661))) (node (node (lf 52229017165847) (lf 783720902088310828) (lf 7969930285327948841008) (lf 52229017165847)) (node (lf 16711622837) (lf 963864885774172204) (lf 16711622837) (lf 16711622837)) (node (lf 65427317923927) (lf 1135024762163953750) (lf 65427317923927) (lf 65427317923927)) (node (lf 8523800679) (lf 7674512145478718750734) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 155659) (lf 2056379) (lf 6493974567954688507918) (lf 155659)) (node (lf 105014166282391) (lf 981880385204600878) (lf 1044936275599786040) (lf 105014166282391)) (node (lf 9224227824150620029082) (lf 981880382318706734) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 972895731106496662) (lf 1144052852273938532) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 11476770955) (lf 3195157) (lf 8560081965106489327636) (lf 11476770955)) (node (lf 15503581351) (lf 1117004866834595916) (lf 15503581351) (lf 15503581351)) (node (lf 4362543153) (lf 1116991671688265780) (lf 4362543153) (lf 4362543153)) (node (lf 69825364418591) (lf 1022401787874983958) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1543675923) (lf 3244349) (lf 6493974574551758274586) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 6862972508620426952734) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107521035) (lf 981902372551442496) (lf 6107521035) (lf 6107521035)) (node (lf 1071983720075411622) (lf 1022435873809694758) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14564139161) (lf 3309929) (lf 6936768495413189017636) (lf 14564139161)) (node (lf 33538930286629) (lf 7527055302971760164908) (lf 33538930286629) (lf 33538930286629)) (node (lf 7583965261) (lf 963883576666538062) (lf 7583965261) (lf 7583965261)) (node (lf 7449927759) (lf 1022439175700070488) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1597587) (lf 140204511707326) (lf 792711605917188110) (lf 1597587)) (node (lf 8191210140627843104918) (lf 98964972896308) (lf 7969930296323065118788) (lf 8191210140627843104918)) (node (lf 103916399665325) (lf 963865985285799982) (lf 103916399665325) (lf 103916399665325)) (node (lf 136354006204568) (lf 1022408384273760268) (lf 136354006204568) (lf 136354006204568))) (node (node (lf 13758472331) (lf 3473695) (lf 8560289130689348747284) (lf 13758472331)) (node (lf 15637749927) (lf 1144030862511161428) (lf 15637749927) (lf 15637749927)) (node (lf 55530505150531) (lf 1135009369000771642) (lf 55530505150531) (lf 55530505150531)) (node (lf 1144036915261587614) (lf 1022407285701640218) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 46732801122323) (lf 3227975) (lf 7969930273233320935450) (lf 46732801122323)) (node (lf 105015240155303) (lf 9297996769550045495326) (lf 105015240155303) (lf 105015240155303)) (node (lf 51132727140365) (lf 139646433263680) (lf 51132727140365) (lf 51132727140365)) (node (lf 16644907238) (lf 1044959919931719728) (lf 16644907238) (lf 16644907238))) (node (node (lf 102815008776331) (lf 3539315) (lf 999889283538714660) (lf 102815008776331)) (node (lf 103915996881045) (lf 9371756731943835041836) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916739) (lf 9298122900026426048596) (lf 14295916739) (lf 14295916739)) (node (lf 111225344864161882050265136) (lf 7674521151578461880332) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 1171591) (lf 991345) (lf 8560226076996030562318) (lf 1171591)) (node (lf 11208532131) (lf 112159246352448) (lf 11208532131) (lf 11208532131)) (node (lf 69823350956063) (lf 927840484519837748) (lf 69823350956063) (lf 69823350956063)) (node (lf 1126021967331803290) (lf 1022405085873045518) (lf 1126021967331803290) (lf 1126021967331803290))) (node (node (lf 96217938911371) (lf 3227943) (lf 8560009908611962896406) (lf 96217938911371)) (node (lf 11611234443) (lf 1144034161046044762) (lf 11611234443) (lf 11611234443)) (node (lf 56630687948871) (lf 1035930175722520634) (lf 56630687948871) (lf 56630687948871)) (node (lf 761889) (lf 1022418281220735008) (lf 761889) (lf 761889))) (node (node (lf 47830836371475) (lf 3375445) (lf 7674638256163890004000) (lf 47830836371475)) (node (lf 35737416622125) (lf 9298077834343338311710) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062963875027697804) (lf 9371873843126332932172) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941707) (lf 1022431477239513148) (lf 1941707) (lf 1941707))) (node (node (lf 87971266199692) (lf 3539327) (lf 7674692308155511570480) (lf 87971266199692)) (node (lf 104465954128038) (lf 8043699245025388494892) (lf 104465954128038) (lf 104465954128038)) (node (lf 119311307530437) (lf 1117009263874408532) (lf 119311307530437) (lf 119311307530437)) (node (lf 1728691) (lf 7674674273965792755724) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1384583) (lf 3260681) (lf 6789122476433113088020) (lf 1384583)) (node (lf 774711505958748292) (lf 9060614208) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1144019321196232862) (lf 8486430114392524308532) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 8523604059) (lf 1022399588717477908) (lf 8523604059) (lf 8523604059))) (node (node (lf 5435957261) (lf 3375413) (lf 7674692293861860409366) (lf 5435957261)) (node (lf 103915728511147) (lf 138546787516423) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436416071) (lf 1135019264605519936) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076773038304280644) (lf 1022421580024102948) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5972893719) (lf 3539291) (lf 8560145022098342395936) (lf 5972893719)) (node (lf 797232803100295312) (lf 981871587702292510) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609573945487) (lf 9371927886321861476428) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389501029) (lf 1022435875822960708) (lf 8389501029) (lf 8389501029))) (node (node (lf 17044242358287) (lf 94562295316485) (lf 972874282710007856) (lf 17044242358287)) (node (lf 1116994424494424216) (lf 94565517000748) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 52232641372183) (lf 119854284439642) (lf 52232641372183) (lf 52232641372183)) (node (lf 66528440295481) (lf 6124994650483552600078) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980590828) (lf 7674566188674247294990) (lf 77978150488493595035746308)) (node (lf 122608365609119) (lf 1116988374025961518) (lf 936852082760745020) (lf 122608365609119)) (node (lf 1548349) (lf 1144009971319963694) (lf 1548349) (lf 1548349)) (node (lf 5973401685) (lf 9372081023002843512934) (lf 5973401685) (lf 5973401685))) (node (node (lf 13624270987) (lf 3326229) (lf 828743701471100948) (lf 13624270987)) (node (lf 3288670247) (lf 1144026463994478599) (lf 3288670247) (lf 3288670247)) (node (lf 4765294659) (lf 1116991671688364084) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099679) (lf 1022413882503069718) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 5570256915) (lf 3350935) (lf 720660608948895770) (lf 5570256915)) (node (lf 8707709976289488437388) (lf 9371729702649489375262) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 1117010363385823296) (lf 13758980235) (lf 13758980235)) (node (lf 57731273498697) (lf 1022418282294476848) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 50031738707979) (lf 3441003) (lf 6936804524210208047140) (lf 50031738707979)) (node (lf 93091568025198314593337380) (lf 783720900679024684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912791199888) (lf 981897975981359182) (lf 114912791199888) (lf 114912791199888)) (node (lf 7449731119) (lf 1044959923018727518) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 172037) (lf 8523849841) (lf 8560117990604973473806) (lf 172037)) (node (lf 1318945) (lf 1144013270325116980) (lf 8191327254005001420868) (lf 1318945)) (node (lf 139100906021037) (lf 1035923578652753966) (lf 139100906021037) (lf 139100906021037)) (node (lf 52232909905947) (lf 1022420478901846028) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 13758734477) (lf 3244321) (lf 7231817313704694988822) (lf 13758734477)) (node (lf 12416589993) (lf 117656804786262) (lf 12416589993) (lf 12416589993)) (node (lf 97926090784102505085681668) (lf 9298077849736501100602) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376103969) (lf 1022420479841370138) (lf 6376103969) (lf 6376103969))) (node (node (lf 83418980840614172431630340) (lf 3490121) (lf 8560289133987883630618) (lf 83418980840614172431630340)) (node (lf 131404458762415) (lf 954849988058808350) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827885064449117683724) (lf 1144040757645852736) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16644907176) (lf 1022431476971077688) (lf 16644907176) (lf 16644907176))) (node (node (lf 8043618172539877081226) (lf 3219847) (lf 8560081975002093977638) (lf 8043618172539877081226)) (node (lf 846776247694688404) (lf 918828887084367916) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430134419) (lf 9150566961834990714964) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 6493974566855176880140) (lf 974947) (lf 974947)))) (node (node (node (lf 139271) (lf 3162371) (lf 1044913185855602702) (lf 139271)) (node (lf 12013854883) (lf 116557158711360) (lf 12013854883) (lf 12013854883)) (node (lf 69823216607263) (lf 98962757910580) (lf 69823216607263) (lf 69823216607263)) (node (lf 6241869901) (lf 1022418280012775438) (lf 6241869901) (lf 6241869901))) (node (node (lf 6420178585566483398790) (lf 3375405) (lf 7674593214670058078230) (lf 6420178585566483398790)) (node (lf 12550758563) (lf 126452897726564) (lf 12550758563) (lf 12550758563)) (node (lf 98531217821735768226848774) (lf 1116994970223247418) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 663585) (lf 1022424878290599968) (lf 663585) (lf 663585))) (node (node (lf 10256777031044749778950) (lf 3408215) (lf 6936804522011184791584) (lf 10256777031044749778950)) (node (lf 35737416605713) (lf 8486430102297896402974) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232238784583) (lf 8486457149184428113996) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958059) (lf 124807186972732) (lf 1958059) (lf 1958059))) (node (node (lf 103364831641740) (lf 927828393717252126) (lf 855780692398161968) (lf 103364831641740)) (node (lf 104465551376534) (lf 927836087949836332) (lf 104465551376534) (lf 104465551376534)) (node (lf 118761551708356) (lf 9372081013107238862932) (lf 118761551708356) (lf 118761551708356)) (node (lf 8121131061) (lf 8191291194421656813580) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1253521) (lf 3195149) (lf 8191075026037589147668) (lf 1253521)) (node (lf 1368103) (lf 138547391594560) (lf 1368103) (lf 1368103)) (node (lf 35738356228129) (lf 8043735278220454035508) (lf 35738356228129) (lf 35738356228129)) (node (lf 6376054815) (lf 1022413882368851988) (lf 6376054815) (lf 6376054815))) (node (node (lf 9731956877) (lf 3178809) (lf 8560145016600784257046) (lf 9731956877)) (node (lf 103915460059277) (lf 139646433361927) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973286981) (lf 981897974504865856) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 1022435873675477028) (lf 1892455) (lf 1892455))) (node (node (lf 3825475609) (lf 3375461) (lf 7674737335355692335136) (lf 3825475609)) (node (lf 1466419) (lf 86868935606302) (lf 1466419) (lf 1466419)) (node (lf 131406606491791) (lf 1135019264605716556) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389500973) (lf 1022431477910601798) (lf 8389500973) (lf 8389500973))) (node (node (lf 52228882915343) (lf 94567060602924) (lf 7674692312553558081592) (lf 52228882915343)) (node (lf 94905178124558541550665754) (lf 9372080991117006307372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610110882003) (lf 9298194960918998990938) (lf 122610110882003) (lf 122610110882003)) (node (lf 136904835801273) (lf 7305586271203111387150) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1138823) (lf 139105000063164) (lf 8560009904213916385294) (lf 1138823)) (node (lf 105014032031887) (lf 837768495663366196) (lf 999902477678247996) (lf 105014032031887)) (node (lf 33539064504365) (lf 927837187461464110) (lf 33539064504365) (lf 33539064504365)) (node (lf 103972048106303450790821912) (lf 9372081032898448162936) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 1155085) (lf 3277079) (lf 855765299235373076) (lf 1155085)) (node (lf 3825541157) (lf 113258758275150) (lf 3825541157) (lf 3825541157)) (node (lf 13356277955) (lf 927843783054721082) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579599) (lf 1022424877619511318) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 14161191059) (lf 3178821) (lf 7969786158045244817434) (lf 14161191059)) (node (lf 34637904994319) (lf 810734801056595998) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698504387) (lf 119854284357696) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642341) (lf 1022425978875985968) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12550660251) (lf 3375473) (lf 846766896073637924) (lf 12550660251)) (node (lf 101716973740197) (lf 810742495222071340) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1135020364117344334) (lf 1728595) (lf 1728595)) (node (lf 17114718415) (lf 7674485122781442850828) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1220741) (lf 8523751489) (lf 7674701296663068655630) (lf 1220741)) (node (lf 4362346513) (lf 954865384510095418) (lf 972891874896052304) (lf 4362346513)) (node (lf 16980091053) (lf 1144009971320356910) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357961242) (lf 1022431474018287628) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 81604190059559036492267526) (lf 3457315) (lf 6493974572352735019030) (lf 81604190059559036492267526)) (node (lf 3154485291) (lf 1144031962022789206) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943860034904068) (lf 9298086856935755857978) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 778321) (lf 1022431474957811738) (lf 778321) (lf 778321))) (node (node (lf 12147925139) (lf 3490125) (lf 8191093047033168429088) (lf 12147925139)) (node (lf 131404458745999) (lf 86868935311390) (lf 131404458745999) (lf 131404458745999)) (node (lf 112713566560397) (lf 1135043453861691456) (lf 112713566560397) (lf 112713566560397)) (node (lf 892971) (lf 1044959920468590648) (lf 892971) (lf 892971))) (node (node (lf 10403094669) (lf 3473789) (lf 936839988132839462) (lf 10403094669)) (node (lf 12416606359) (lf 981879282807078956) (lf 12416606359) (lf 12416606359)) (node (lf 1744981) (lf 116555749556308) (lf 1744981) (lf 1744981)) (node (lf 811059) (lf 8560009903114404757516) (lf 811059) (lf 811059)))) (node (node (node (lf 335889) (lf 3293443) (lf 6789077440436839301140) (lf 335889)) (node (lf 55528894275619) (lf 119852807749637) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325179) (lf 1135006070465888308) (lf 17114325179) (lf 17114325179)) (node (lf 68725718605901) (lf 1022424877082640398) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 7600842271574514024582) (lf 3408175) (lf 7231916392896497319958) (lf 7600842271574514024582)) (node (lf 24741897609229) (lf 139646903238756) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023044291) (lf 9372080998813587701818) (lf 127008023044291) (lf 127008023044291)) (node (lf 811075) (lf 124805307924512) (lf 811075) (lf 811075))) (node (node (lf 118208171532435) (lf 3211609) (lf 8191183119025716002848) (lf 118208171532435)) (node (lf 91880723694654925561987088) (lf 954849989132714014) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100949364644900102929465414) (lf 9371900864724097204300) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056363) (lf 1044959920737026108) (lf 2056363) (lf 2056363))) (node (node (lf 34636831121435) (lf 86870479208478) (lf 882802290162434096) (lf 34636831121435)) (node (lf 11511308765289616048152) (lf 8043735273822407524396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 118761551593620) (lf 117655261184086) (lf 118761551593620) (lf 118761551593620)) (node (lf 7852564565) (lf 5534689832924518449166) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1138699) (lf 3326221) (lf 7674584206371291693076) (lf 1138699)) (node (lf 10847144904496058220550) (lf 139646432968711) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4362592289) (lf 9371900851529957670964) (lf 4362592289) (lf 4362592289)) (node (lf 52232909938767) (lf 1022424877485293588) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 10805715085) (lf 3309881) (lf 7674737329858134196246) (lf 10805715085)) (node (lf 103915728511117) (lf 1144052852743716988) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047159881) (lf 1135020364117164096) (lf 7047159881) (lf 7047159881)) (node (lf 65427989127207) (lf 1022413883576811558) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 10805780631) (lf 3539301) (lf 8191291205416773091360) (lf 10805780631)) (node (lf 12148170915) (lf 9150620975343705309214) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092566125297806) (lf 9371981929517390020684) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906480301) (lf 1044959921408114758) (lf 15906480301) (lf 15906480301))) (node (node (lf 86441664369572614550798358) (lf 1144008872412823596) (lf 8560145035292481929272) (lf 86441664369572614550798358)) (node (lf 105016045559987) (lf 7527109347266800336942) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610110881943) (lf 9372063002007264231514) (lf 122610110881943) (lf 122610110881943)) (node (lf 136904768684216) (lf 8559964868217642598414) (lf 136904768684216) (lf 136904768684216)))))) (node (node (node (node (node (lf 90119) (lf 2072827) (lf 7674539167076483022862) (lf 90119)) (node (lf 105014166282395) (lf 95666571837486) (lf 8560226100085774745656) (lf 105014166282395)) (node (lf 105015911276699) (lf 927837185984954414) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976533143) (lf 138546787516516) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 5033385995) (lf 3293455) (lf 7674638249566820237332) (lf 5033385995)) (node (lf 11745419427) (lf 1035940073541779532) (lf 11745419427) (lf 11745419427)) (node (lf 4362575921) (lf 9298140896832749518900) (lf 4362575921) (lf 4362575921)) (node (lf 69825364451359) (lf 1022439171136667668) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 14027202705) (lf 3473723) (lf 8191327228716233981974) (lf 14027202705)) (node (lf 130303739076749) (lf 7527046288075924013086) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107537483) (lf 116555749425216) (lf 6107537483) (lf 6107537483)) (node (lf 128108608413863) (lf 1022424878693253158) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14563877013) (lf 3506535) (lf 1044923081460252704) (lf 14563877013)) (node (lf 12550824099) (lf 9372062969021915398174) (lf 12550824099) (lf 12550824099)) (node (lf 62127843434573) (lf 954876378217087054) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 1022439175163199568) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 1335435) (lf 115457101795695841518534718) (lf 6936768483318561112078) (lf 1335435)) (node (lf 122608365592719) (lf 954862086109429812) (lf 8560226103384309628990) (lf 122608365592719)) (node (lf 68723839311917) (lf 954858786031042606) (lf 68723839311917) (lf 68723839311917)) (node (lf 119311374647448) (lf 1022401787203895308) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 9887797121270329483268) (lf 3277083) (lf 972858889547218964) (lf 9887797121270329483268)) (node (lf 11342766245) (lf 981901276059746388) (lf 11342766245) (lf 11342766245)) (node (lf 14161633475) (lf 1035930175722225722) (lf 14161633475) (lf 14161633475)) (node (lf 1004422578034032798) (lf 1022439171270885398) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 14161240211) (lf 3342661) (lf 7674692296060883664922) (lf 14161240211)) (node (lf 91277957943849737030778894) (lf 7527109338470707314718) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 42336231399437) (lf 7517012032) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751456828358694338600) (lf 124806381666352) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14698111115) (lf 3424627) (lf 936838888621211684) (lf 14698111115)) (node (lf 103916265447589) (lf 810742498443296812) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107586579) (lf 8043744303011894837332) (lf 6107586579) (lf 6107586579)) (node (lf 7584161841) (lf 7674512144379207122956) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 188423) (lf 1024113) (lf 7969930266636251168782) (lf 188423)) (node (lf 1335331) (lf 1144016568860000314) (lf 999917870841036888) (lf 1335331)) (node (lf 69823350956091) (lf 9297996781644673400884) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245001371) (lf 1022398488803180558) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 96216999387275) (lf 3326245) (lf 7969714098252183502870) (lf 96216999387275)) (node (lf 11745468587) (lf 1117012563281772634) (lf 11745468587) (lf 11745468587)) (node (lf 116561924366468) (lf 9371909862027747311674) (lf 116561924366468) (lf 116561924366468)) (node (lf 6241853473) (lf 1022407286104293408) (lf 6241853473) (lf 6241853473))) (node (node (lf 14295670933) (lf 3539279) (lf 6936768493214165762080) (lf 14295670933)) (node (lf 8781505959783715618958) (lf 8043699237328807100446) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062963875027697860) (lf 927853680135880780) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1958125) (lf 891816086956720188) (lf 1958125) (lf 1958125))) (node (node (lf 12684894349) (lf 3408255) (lf 828759094633889840) (lf 12684894349)) (node (lf 12819259543) (lf 1144008871808335916) (lf 12819259543) (lf 12819259543)) (node (lf 102762974726248130400632900) (lf 9150621005030519259220) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056371) (lf 792710506405560332) (lf 2056371) (lf 2056371)))) (node (node (node (lf 79791760605869320014184452) (lf 3178761) (lf 8559982885914686996500) (lf 79791760605869320014184452)) (node (lf 88255274414891845003001860) (lf 7516717061) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 9298077846437966217268) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 124804099964942) (lf 1826911) (lf 1826911))) (node (node (lf 5435957263) (lf 3260721) (lf 8560081966206000955414) (lf 5435957263)) (node (lf 90673421238059478307651620) (lf 1144040758115811430) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575865442438) (lf 112156897542208) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 59930430971973) (lf 1022418281489170468) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1677910037) (lf 3440987) (lf 7305766425083811184672) (lf 1677910037)) (node (lf 97318524526737) (lf 963857189192777758) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912858300559) (lf 981896876469731404) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389533805) (lf 1044959920871243838) (lf 8389533805) (lf 8389533805))) (node (node (lf 34636831121423) (lf 810742499852582956) (lf 936845485690978352) (lf 34636831121423)) (node (lf 16711622825) (lf 981879284283686956) (lf 16711622825) (lf 16711622825)) (node (lf 52232775720983) (lf 1144031961552912470) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 8559955861018387841038) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 286731) (lf 2072701) (lf 6789122473134578204686) (lf 286731)) (node (lf 122606352326807) (lf 95666437914670) (lf 8560289150480558047288) (lf 122606352326807)) (node (lf 9224227824150619963546) (lf 95664223027246) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 999917878962077846) (lf 1135033558256975974) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 13624254603) (lf 3227925) (lf 7231952420594004721684) (lf 13624254603)) (node (lf 8486285992611741450374) (lf 1135019265344110668) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362543137) (lf 1144013269855141940) (lf 4362543137) (lf 4362543137)) (node (lf 69825364353055) (lf 1022405086409916438) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 1812111379) (lf 3277117) (lf 7010483408616565243930) (lf 1812111379)) (node (lf 8707655931444491223180) (lf 783713200876404766) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893214411) (lf 117654455763008) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 124805710577702) (lf 1908841) (lf 1908841))) (node (node (lf 1269787) (lf 3342697) (lf 7674638258362913259556) (lf 1269787)) (node (lf 33538930286613) (lf 7600842279266732589100) (lf 33538930286613) (lf 33538930286613)) (node (lf 101553901283135817486237712) (lf 963883577471844430) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449927727) (lf 1044959922616074328) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1597603) (lf 140204511576254) (lf 8191147080333092323342) (lf 1597603)) (node (lf 8191210140627843104910) (lf 98963563118599) (lf 936856480807256132) (lf 8191210140627843104910)) (node (lf 12685107381) (lf 981880383795314734) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 1022413881831981068) (lf 1794139) (lf 1794139))) (node (node (lf 112711552835723) (lf 3490079) (lf 5903651740395191353366) (lf 112711552835723)) (node (lf 11879653541) (lf 1144030862041055239) (lf 11879653541) (lf 11879653541)) (node (lf 55531042021443) (lf 1144016568389730362) (lf 55531042021443) (lf 55531042021443)) (node (lf 6376104025) (lf 1022408385213284378) (lf 6376104025) (lf 6376104025))) (node (node (lf 46732801155093) (lf 3260743) (lf 936833391063072794) (lf 46732801155093)) (node (lf 97318524477583) (lf 9371783745845017919518) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132458639373) (lf 126451354222656) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638249640) (lf 846777891659677752) (lf 15638249640) (lf 15638249640))) (node (node (lf 120409073901723) (lf 3252619) (lf 6789194543922755797030) (lf 120409073901723)) (node (lf 846777897163571364) (lf 837764092986343468) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14295916691) (lf 981901273710936148) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 6493947545257412608012) (lf 958563) (lf 958563)))) (node (node (node (lf 1237127) (lf 8121098305) (lf 972855591012335630) (lf 1237127)) (node (lf 11476967587) (lf 113254932676613) (lf 11476967587) (lf 11476967587)) (node (lf 34638576082975) (lf 954862082686713908) (lf 34638576082975) (lf 34638576082975)) (node (lf 1126020317460381850) (lf 1022407284896333838) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 113810124955787) (lf 3260711) (lf 7674584207470803320854) (lf 113810124955787)) (node (lf 11745452195) (lf 1144034161180262490) (lf 11745452195) (lf 11745452195)) (node (lf 98530627489893313900199942) (lf 102262098395194) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 729169) (lf 846764697520144416) (lf 729169) (lf 729169))) (node (node (lf 10256524826167014998022) (lf 3424597) (lf 792721501521838112) (lf 10256524826167014998022)) (node (lf 62125695688749) (lf 9371864810638310735902) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062962225558880396) (lf 7896161338824648720460) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941675) (lf 972880880249536572) (lf 1941675) (lf 1941675))) (node (node (lf 103364831690900) (lf 9060220933) (lf 846773493143404592) (lf 103364831690900)) (node (lf 104465954128022) (lf 918828889500385324) (lf 104465954128022) (lf 104465954128022)) (node (lf 119311307530389) (lf 1135023662652325972) (lf 119311307530389) (lf 119311307530389)) (node (lf 137454121795762) (lf 7674692288364302270476) (lf 137454121795762) (lf 137454121795762)))) (node (node (node (lf 1187973) (lf 3293449) (lf 7231844334202947633172) (lf 1187973)) (node (lf 810740302977712260) (lf 136347495432197) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 35738356260921) (lf 927840486801653812) (lf 35738356260921) (lf 35738356260921)) (node (lf 6376087583) (lf 1022405086275698708) (lf 6376087583) (lf 6376087583))) (node (node (lf 3288604689) (lf 3424565) (lf 846759199492243478) (lf 3288604689)) (node (lf 97318390292621) (lf 138547525812336) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286983) (lf 1144026463994478656) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076773038304280612) (lf 1022424878559035428) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 2214797333) (lf 3318163) (lf 7305793446681575456800) (lf 2214797333)) (node (lf 97318457409680) (lf 9298140884738121613342) (lf 97318457409680) (lf 97318457409680)) (node (lf 122609439695047) (lf 1035940071327170636) (lf 122609439695047) (lf 122609439695047)) (node (lf 7315693645) (lf 124807723843652) (lf 7315693645) (lf 7315693645))) (node (node (lf 34636696870935) (lf 94566925991980) (lf 999895880608481328) (lf 34636696870935)) (node (lf 1531963) (lf 1116987273641852972) (lf 1531963) (lf 1531963)) (node (lf 65427317907479) (lf 1117012562409193562) (lf 65427317907479) (lf 65427317907479)) (node (lf 8121032793) (lf 6493929531958414721038) (lf 8121032793) (lf 8121032793))))) (node (node (node (node (lf 1138821) (lf 139105000063164) (lf 7969714093854136991758) (lf 1138821)) (node (lf 87421577519247) (lf 1135002772669693998) (lf 8191291220809935880252) (lf 87421577519247)) (node (lf 35738222026805) (lf 7600977388355065577518) (lf 35738222026805) (lf 35738222026805)) (node (lf 66526426882133) (lf 1135043453861691504) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 11476885643) (lf 3162391) (lf 8560117993903508357140) (lf 11476885643)) (node (lf 3825541159) (lf 1144026464598868044) (lf 3825541159) (lf 3825541159)) (node (lf 5033730115) (lf 1135006070466281524) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612367) (lf 1022418280549646358) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 10134659219) (lf 3375425) (lf 8191075029336124031002) (lf 10134659219)) (node (lf 1433647) (lf 6862999530218191224862) (lf 1433647) (lf 1433647)) (node (lf 13893198019) (lf 1135024762163740736) (lf 13893198019) (lf 13893198019)) (node (lf 57731273498665) (lf 846773493613166640) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10404368998033136959498) (lf 3457387) (lf 7674674287159932289060) (lf 10404368998033136959498)) (node (lf 93091568025198314593337364) (lf 9297942734051098345516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912791199888) (lf 9371927887421373104206) (lf 114912791199888) (lf 114912791199888)) (node (lf 17114718439) (lf 5903597691702104670220) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 303109) (lf 1040509) (lf 7674692289463813898254) (lf 303109)) (node (lf 2214846489) (lf 102258876825605) (lf 999906875724759108) (lf 2214846489)) (node (lf 16980091067) (lf 95665028628526) (lf 16980091067) (lf 16980091067)) (node (lf 52232909840411) (lf 1022421578413490188) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 7527046280383705464964) (lf 3277089) (lf 7674539171474529533974) (lf 7527046280383705464964)) (node (lf 15637815465) (lf 1117010364258517078) (lf 15637815465) (lf 15637815465)) (node (lf 97926681079912863791333380) (lf 9371864826031473524794) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376071249) (lf 1022421579353014298) (lf 6376071249) (lf 6376071249))) (node (node (lf 10182981059645083369476) (lf 3375437) (lf 6493992592248802672672) (lf 10182981059645083369476)) (node (lf 105015105904807) (lf 963857187447767070) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939107644646129676) (lf 136347495825472) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893027) (lf 1022435875017654328) (lf 893027) (lf 893027))) (node (node (lf 10805797013) (lf 3375485) (lf 7674674288259443916838) (lf 10805797013)) (node (lf 846777897163456660) (lf 927836086473326636) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14698569923) (lf 9298140914424935563348) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 6789122472035066576908) (lf 974931) (lf 974931)))) (node (node (node (lf 204807) (lf 3195139) (lf 8560289127390813863950) (lf 204807)) (node (lf 12013887651) (lf 116557292929088) (lf 12013887651) (lf 12013887651)) (node (lf 11732417495893935505438) (lf 1035926877187342388) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8389369947) (lf 846754801915494414) (lf 8389369947) (lf 8389369947))) (node (node (lf 7600770206283894702214) (lf 3440941) (lf 6789194535126662774806) (lf 7600770206283894702214)) (node (lf 12550758539) (lf 8926396516) (lf 12550758539) (lf 12550758539)) (node (lf 98531217821735768159698950) (lf 1135009369001164858) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12986931216839938277408) (lf 1022425977802244128) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 10671562903) (lf 3424599) (lf 7231952427191074488352) (lf 10671562903)) (node (lf 62126769446957) (lf 927828392173748254) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535523106831) (lf 954875278705459276) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859787) (lf 999902478013808700) (lf 1859787) (lf 1859787))) (node (node (lf 1302559) (lf 963857190602063902) (lf 8191210149419573297200) (lf 1302559)) (node (lf 1515577) (lf 8486430109994477797420) (lf 1515577) (lf 1515577)) (node (lf 118761551708308) (lf 981902374027870294) (lf 118761551708308) (lf 118761551708308)) (node (lf 8389566565) (lf 8560226075896518934540) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1384593) (lf 3244301) (lf 8560009907512451268628) (lf 1384593)) (node (lf 56627600613411) (lf 138547525812288) (lf 56627600613411) (lf 56627600613411)) (node (lf 4362592313) (lf 954862083760619572) (lf 4362592313) (lf 4362592313)) (node (lf 8523604047) (lf 1022418280415428628) (lf 8523604047) (lf 8523604047))) (node (node (lf 10805715087) (lf 3211577) (lf 7674728322658879438870) (lf 10805715087)) (node (lf 103915728511141) (lf 139647037456496) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028805) (lf 113256409186368) (lf 7047028805) (lf 7047028805)) (node (lf 65428391796839) (lf 124805576359972) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 5972959257) (lf 3424613) (lf 8191246169420499304480) (lf 5972959257)) (node (lf 3959857203) (lf 1116979577060360222) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297862) (lf 1144026463994675276) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315497005) (lf 1022435875957178438) (lf 7315497005) (lf 7315497005))) (node (node (lf 34636696838159) (lf 1144008871808172037) (lf 846777891189915704) (lf 34636696838159)) (node (lf 94905178124558541550600218) (lf 810743594733699118) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441748167) (lf 1135026961187209306) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712007896) (lf 7674521152677973508110) (lf 16712007896) (lf 16712007896))))) (node (node (node (node (lf 1204359) (lf 2089087) (lf 7674584203072756809742) (lf 1204359)) (node (lf 122606218076303) (lf 98960341893125) (lf 7674737351848366751806) (lf 122606218076303)) (node (lf 68723570860085) (lf 8486430111093989425198) (lf 68723570860085) (lf 68723570860085)) (node (lf 136903762043093) (lf 138001326563388) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 9887652990688889487364) (lf 3293463) (lf 8560145015501272629268) (lf 9887652990688889487364)) (node (lf 7046766629) (lf 1117005966212005966) (lf 7046766629) (lf 7046766629)) (node (lf 13624713411) (lf 954865381221597242) (lf 13624713411) (lf 13624713411)) (node (lf 122609976598687) (lf 1022425977131155478) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 10403111059) (lf 3195205) (lf 792718202986954778) (lf 10403111059)) (node (lf 34637770711055) (lf 810734801861902366) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698504331) (lf 1117012562409111616) (lf 14698504331) (lf 14698504331)) (node (lf 62129454227529) (lf 1022431476434206768) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14698143899) (lf 3457393) (lf 855774095328395300) (lf 14698143899)) (node (lf 101716973740181) (lf 7527082324569524437036) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 9298194954321929224270) (lf 5839167571) (lf 5839167571)) (node (lf 17114718383) (lf 5903624713299868942348) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1351813) (lf 1040449) (lf 855762000700489742) (lf 1351813)) (node (lf 10625612834976808763408) (lf 102263641997370) (lf 8191327260602071187536) (lf 10625612834976808763408)) (node (lf 1135011022429913260) (lf 837768491032854580) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 104576584825608357357895706) (lf 1022435872064864268) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 81605370651179753903570950) (lf 3178789) (lf 6789122477532624715798) (lf 81605370651179753903570950)) (node (lf 3959791659) (lf 119855693725786) (lf 3959791659) (lf 3959791659)) (node (lf 117111747289283) (lf 9371873833230728282170) (lf 117111747289283) (lf 117111747289283)) (node (lf 6376005665) (lf 1022435873004388378) (lf 6376005665) (lf 6376005665))) (node (node (lf 14295408787) (lf 3408207) (lf 6494001599448057430048) (lf 14295408787)) (node (lf 7010555477762724118670) (lf 1116979577060065310) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 1144050653250650176) (lf 130306155323589) (lf 130306155323589)) (node (lf 811083) (lf 1130531062167699512) (lf 811083) (lf 811083))) (node (node (lf 12684845205) (lf 3506557) (lf 8560226090190170095654) (lf 12684845205)) (node (lf 12819308711) (lf 94564711399468) (lf 12819308711) (lf 12819308711)) (node (lf 51133264076869) (lf 1117009263874310228) (lf 51133264076869) (lf 51133264076869)) (node (lf 679987) (lf 7231862344203410636812) (lf 679987) (lf 679987)))) (node (node (node (lf 598033) (lf 3326211) (lf 7674521155976508391444) (lf 598033)) (node (lf 55528894308389) (lf 119855693643840) (lf 55528894308389) (lf 55528894308389)) (node (lf 105015911243935) (lf 1144013269854847028) (lf 105015911243935) (lf 105015911243935)) (node (lf 6241820749) (lf 1022425976594284558) (lf 6241820749) (lf 6241820749))) (node (node (lf 1187857) (lf 3457327) (lf 7674638250666331865110) (lf 1187857)) (node (lf 33538393350181) (lf 126451354222597) (lf 33538393350181) (lf 33538393350181)) (node (lf 127008023109831) (lf 927853678659469376) (lf 127008023109831) (lf 127008023109831)) (node (lf 811043) (lf 1022439171941974048) (lf 811043) (lf 811043))) (node (node (lf 14429642899) (lf 3227993) (lf 8560118000500578123808) (lf 14429642899)) (node (lf 91882494582086001678942224) (lf 954849989938020382) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 100949364644900102929465358) (lf 963882477960216652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1663147) (lf 1022424880303865918) (lf 1663147) (lf 1663147))) (node (node (lf 52229017165851) (lf 1116979577932939294) (lf 8560172052492199690288) (lf 52229017165851)) (node (lf 11511308769138242289688) (lf 954857686519414828) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1761367) (lf 1117010363385938006) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 5682263785514463297550) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1006739467) (lf 3162383) (lf 8560036929110215540756) (lf 1006739467)) (node (lf 10847144907794660253702) (lf 139647037456448) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 35738222010417) (lf 963869283820683316) (lf 35738222010417) (lf 35738222010417)) (node (lf 69825364451415) (lf 1022425976996937748) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 11879456909) (lf 3326265) (lf 7969930271034297679894) (lf 11879456909)) (node (lf 130304812916909) (lf 1144052852273938439) (lf 130304812916909) (lf 130304812916909)) (node (lf 99135754527527676485877828) (lf 1144027563506122816) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 57731273252903) (lf 1022418281623388198) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12416393367) (lf 3359079) (lf 8560226086891635212320) (lf 12416393367)) (node (lf 12148170899) (lf 9371981904228622581790) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092566125265038) (lf 1135019264605814860) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554371571884) (lf 972891875365814352) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 86441664369572614550798350) (lf 810743599364210734) (lf 7674728341350577111096) (lf 86441664369572614550798350)) (node (lf 105016045559979) (lf 837765195719196718) (lf 105016045559979) (lf 105016045559979)) (node (lf 119311441649815) (lf 126451354222692) (lf 119311441649815) (lf 119311441649815)) (node (lf 1024123) (lf 5903651735997144842254) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 155655) (lf 2089211) (lf 693632414114856974) (lf 155655)) (node (lf 122606352326811) (lf 918829990421299246) (lf 972878680756518968) (lf 122606352326811)) (node (lf 105015911211163) (lf 954858784151830574) (lf 105015911211163) (lf 105015911211163)) (node (lf 999917878962176198) (lf 139646433362020) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 9597722763) (lf 3326223) (lf 792714904452071444) (lf 9597722763)) (node (lf 127005338427555) (lf 112159246647372) (lf 127005338427555) (lf 127005338427555)) (node (lf 4362575905) (lf 1035926877187637300) (lf 4362575905) (lf 4362575905)) (node (lf 69825364418639) (lf 1044959918052671508) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7674638256168252850316) (lf 3506491) (lf 999881586957320214) (lf 7674638256168252850316)) (node (lf 130304812884109) (lf 774706004842872862) (lf 130304812884109) (lf 130304812884109)) (node (lf 5167996939) (lf 1135023662652096576) (lf 5167996939) (lf 5167996939)) (node (lf 1071984270166999238) (lf 1022425978204897318) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 12416458905) (lf 3178857) (lf 8560289137286418513952) (lf 12416458905)) (node (lf 12550824083) (lf 6641611587432091074604) (lf 12550824083) (lf 12550824083)) (node (lf 5436465225) (lf 9371900865823608832078) (lf 5436465225) (lf 5436465225)) (node (lf 7584210991) (lf 1044959922079203408) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 1597579) (lf 140203773386943) (lf 7010555459613533536270) (lf 1597579)) (node (lf 7010483411371519295630) (lf 1035926877187244037) (lf 972881979291402302) (lf 7010483411371519295630)) (node (lf 68723570810925) (lf 9298113871936450363438) (lf 68723570810925) (lf 68723570810925)) (node (lf 1117012018962530456) (lf 1022405085738827788) (lf 1117012018962530456) (lf 1117012018962530456))) (node (node (lf 9731940491) (lf 3293467) (lf 8560262109091584475156) (lf 9731940491)) (node (lf 11879653543) (lf 1135023663390621780) (lf 11879653543) (lf 11879653543)) (node (lf 8338874188302428700867) (lf 102262098100282) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144036915530088606) (lf 1044959918186889238) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 7748434236364146507923) (lf 3162439) (lf 7674701303260138422298) (lf 7748434236364146507923)) (node (lf 105015240155307) (lf 837756399626174494) (lf 105015240155307) (lf 105015240155307)) (node (lf 51132727140421) (lf 136347495727168) (lf 51132727140421) (lf 51132727140421)) (node (lf 108807751488355205487591464) (lf 138000521199664) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14698373275) (lf 3473779) (lf 8560226089090658467876) (lf 14698373275)) (node (lf 103916265447573) (lf 9150395803058917769260) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 963886875201421396) (lf 14430150867) (lf 14430150867)) (node (lf 62129454063665) (lf 5903633720499123699724) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 319495) (lf 8389533761) (lf 936826793993306126) (lf 319495)) (node (lf 2617548835) (lf 112155286831109) (lf 2617548835) (lf 2617548835)) (node (lf 35738356146207) (lf 9371783757939645825076) (lf 35738356146207) (lf 35738356146207)) (node (lf 1126021967331868874) (lf 1022399588314824718) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 96217938927759) (lf 3162407) (lf 720658409925640214) (lf 96217938927759)) (node (lf 11611234467) (lf 1117012563415990362) (lf 11611234467) (lf 11611234467)) (node (lf 1630279) (lf 981886980865081402) (lf 1630279) (lf 1630279)) (node (lf 761937) (lf 1022408385615937568) (lf 761937) (lf 761937))) (node (node (lf 7822230218758660702340) (lf 3178833) (lf 7010555469509138186272) (lf 7822230218758660702340)) (node (lf 8781505959233624260750) (lf 918821192113684510) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 936861435992506508) (lf 927853680941187148) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1941731) (lf 1022425979681292348) (lf 1941731) (lf 1941731))) (node (node (lf 12684796045) (lf 3473791) (lf 8560118009296671146032) (lf 12684796045)) (node (lf 12013854871) (lf 7600977387255553949740) (lf 12013854871) (lf 12013854871)) (node (lf 102762974726248130400632852) (lf 9298194957620464107604) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859795) (lf 8191147079233580695564) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1187975) (lf 3211529) (lf 6125039689778361270292) (lf 1187975)) (node (lf 99517413499043) (lf 8926396480) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325151) (lf 9371864822732938641460) (lf 17114325151) (lf 17114325151)) (node (lf 6376087639) (lf 1022439170734014478) (lf 6376087639) (lf 6376087639))) (node (node (lf 2214731789) (lf 3309873) (lf 7674674279463350894614) (lf 2214731789)) (node (lf 90673421238057828838834188) (lf 138546787516421) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486466157489704943750) (lf 112157702848576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 59930430971941) (lf 846766896543399972) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 2214797335) (lf 3473755) (lf 7674701306558673305632) (lf 2214797335)) (node (lf 797232803100295312) (lf 9371909846634584522782) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609573945543) (lf 9150566957436944203852) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194637) (lf 1022425980218163268) (lf 7584194637) (lf 7584194637))) (node (node (lf 52229017165839) (lf 810742494416699399) (lf 8191291214212866113584) (lf 52229017165839)) (node (lf 16711622809) (lf 9150566939844758159404) (lf 16711622809) (lf 16711622809)) (node (lf 48934106488855) (lf 9298276023513268551766) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 5682272792713718054926) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 548875) (lf 8389369917) (lf 7010483402019495477262) (lf 548875)) (node (lf 105014166282383) (lf 95666438012974) (lf 7674701321951836094524) (lf 105014166282383)) (node (lf 9224218816401005428890) (lf 95665028333614) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 999917328870719638) (lf 1144040757645934694) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 10403045515) (lf 3277077) (lf 7674674278363839266836) (lf 10403045515)) (node (lf 1384489) (lf 1144026463994478597) (lf 1384489) (lf 1384489)) (node (lf 4362477601) (lf 9150620987438333214772) (lf 4362477601) (lf 4362477601)) (node (lf 122610245099727) (lf 1022407285433204758) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 5570207763) (lf 3309885) (lf 7231844337501482516506) (lf 5570207763)) (node (lf 8707709976289488486540) (lf 783713204097630238) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980291) (lf 1035945568885194816) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243941) (lf 1022439172344627238) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 50031738740763) (lf 3359083) (lf 792723700545093668) (lf 50031738740763)) (node (lf 31339638464533) (lf 7895990184446622285868) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858316945) (lf 9298122896727891165262) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523735119) (lf 124809468690524) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 7158066364012550996100) (lf 1148555359906676926) (lf 8560081961807954444302) (lf 7158066364012550996100)) (node (lf 8191210140627843072142) (lf 98965107114036) (lf 8191291225207982391364) (lf 8191210140627843072142)) (node (lf 139100906021045) (lf 9150566940944269787182) (lf 139100906021045) (lf 139100906021045)) (node (lf 52233044189267) (lf 1022418279878557708) (lf 52233044189267) (lf 52233044189267))) (node (node (lf 11611021453) (lf 3178785) (lf 6493947550754970746902) (lf 11611021453)) (node (lf 12416524453) (lf 117656804687958) (lf 12416524453) (lf 12416524453)) (node (lf 55530505183301) (lf 7600977394952135344186) (lf 55530505183301) (lf 55530505183301)) (node (lf 6376104017) (lf 1022413882771505178) (lf 6376104017) (lf 6376104017))) (node (node (lf 10182836929063844724740) (lf 3293511) (lf 8191291202118238208026) (lf 10182836929063844724740)) (node (lf 131403519221927) (lf 918821190502973470) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947140) (lf 1117019159478976576) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136355080093864) (lf 1022420481854636088) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 120409073868947) (lf 3449251) (lf 7674638259462424887334) (lf 120409073868947)) (node (lf 846777897163571348) (lf 837764096207568940) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14698602707) (lf 8486484175180238897236) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 7674539165976971395084) (lf 958547) (lf 958547)))) (node (node (node (lf 1368199) (lf 991297) (lf 8191327224318187470862) (lf 1368199)) (node (lf 12013838499) (lf 113258757996608) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705583) (lf 963869282075672628) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956382669815962) (lf 1022408384407977998) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 113811198697611) (lf 3309863) (lf 738672808435154966) (lf 113811198697611)) (node (lf 12550791339) (lf 126450683117573) (lf 12550791339) (lf 12550791339)) (node (lf 98531217785703672605851654) (lf 1135009369001066554) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 5973352481) (lf 1022420480244023328) (lf 5973352481) (lf 5973352481))) (node (node (lf 84023517438318590189256710) (lf 3473749) (lf 8191147090228696973344) (lf 84023517438318590189256710)) (node (lf 62126769446959) (lf 7896134291938117009438) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062963875027648652) (lf 8043735291414593568844) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1958115) (lf 1022435875286089788) (lf 1958115) (lf 1958115))) (node (node (lf 103364831690892) (lf 810734803271188510) (lf 8560136023695180660784) (lf 103364831690892)) (node (lf 101167016493206) (lf 9298077842039919706156) (lf 101167016493206) (lf 101167016493206)) (node (lf 117112149942421) (lf 1144030862041284692) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131109) (lf 8191237151226128269324) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1253509) (lf 3326217) (lf 7674566191972782178324) (lf 1253509)) (node (lf 810742502000967812) (lf 136348502523968) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 35738356260897) (lf 9150512901047276126260) (lf 35738356260897) (lf 35738356260897)) (node (lf 6376054863) (lf 1022407285298987028) (lf 6376054863) (lf 6376054863))) (node (node (lf 5436088337) (lf 3473717) (lf 7674701301061115166742) (lf 5436088337)) (node (lf 103915460059301) (lf 139646433361925) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047028807) (lf 954876376337989696) (lf 7047028807) (lf 7047028807)) (node (lf 107598382910851810972958756) (lf 1022425978070679588) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 3825410069) (lf 3375457) (lf 7674728328156437577760) (lf 3825410069)) (node (lf 97318457376912) (lf 9371927861033094037534) (lf 97318457376912) (lf 97318457376912)) (node (lf 122609439694991) (lf 112157703045196) (lf 122609439694991) (lf 122609439694991)) (node (lf 7315693613) (lf 1022439174357893188) (lf 7315693613) (lf 7315693613))) (node (node (lf 52228882915351) (lf 1035922479140667397) (lf 1044931877553274928) (lf 52228882915351)) (node (lf 34638710399003) (lf 1135001672419770412) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511432038939215151174) (lf 1135026961187111002) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121032761) (lf 7010438366023221690382) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 1204357) (lf 16980590780) (lf 720654011879129102) (lf 1204357)) (node (lf 105014032031895) (lf 1144009971790233646) (lf 8560226102284798001212) (lf 105014032031895)) (node (lf 35738222026797) (lf 918829989012013102) (lf 35738222026797) (lf 35738222026797)) (node (lf 8120901719) (lf 1144050653250650224) (lf 8120901719) (lf 8120901719))) (node (node (lf 13624369291) (lf 3211543) (lf 7674692292762348781588) (lf 13624369291)) (node (lf 7046766631) (lf 981897977524863054) (lf 7046766631) (lf 7046766631)) (node (lf 5570650179) (lf 1144013269855240244) (lf 5570650179) (lf 5570650179)) (node (lf 122610245034143) (lf 846759199962005526) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 10403094675) (lf 3547567) (lf 7674584209669826576410) (lf 10403094675)) (node (lf 34637904994343) (lf 810734798640676894) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698537163) (lf 1144031961552699456) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642343) (lf 1022420481317765168) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10671579283) (lf 3506539) (lf 828752497564123172) (lf 10671579283)) (node (lf 93091568025196665124454420) (lf 9371729710346070769708) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027440272) (lf 113257214672974) (lf 14027440272) (lf 14027440272)) (node (lf 16040911055) (lf 6493893502061884063756) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 565253) (lf 1040505) (lf 846754801445732366) (lf 565253)) (node (lf 35736342749201) (lf 102263507386426) (lf 8560226107782356140102) (lf 35736342749201)) (node (lf 12685058221) (lf 1116988373153480750) (lf 12685058221) (lf 12685058221)) (node (lf 50033349713947) (lf 1022424876948422668) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1171471) (lf 3359011) (lf 693636812161368086) (lf 1171471)) (node (lf 15637881001) (lf 1117010364392734806) (lf 15637881001) (lf 15637881001)) (node (lf 97926681115941660810297348) (lf 927843784531230778) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778329) (lf 1022424877887946778) (lf 778329) (lf 778329))) (node (node (lf 10182981059645284720644) (lf 3440973) (lf 6936714450018637217824) (lf 10182981059645284720644)) (node (lf 105015105904783) (lf 86868130005022) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114897932) (lf 138546787516480) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007725) (lf 124806918537272) (lf 1007725) (lf 1007725))) (node (node (lf 10805797005) (lf 3416479) (lf 8560118003799113007142) (lf 10805797005)) (node (lf 12819308723) (lf 954857684640202796) (lf 12819308723) (lf 12819308723)) (node (lf 14698569875) (lf 9371927890719907987540) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 7674566187574735667212) (lf 974899) (lf 974899)))) (node (node (node (lf 204805) (lf 3227907) (lf 5682272796012252938260) (lf 204805)) (node (lf 8338730055520019054755) (lf 117653516058629) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325103) (lf 98963563216948) (lf 12819325103) (lf 12819325103)) (node (lf 51133398294605) (lf 1022420479036063758) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 7600842263877932630150) (lf 3457325) (lf 6936768487716607623190) (lf 7600842263877932630150)) (node (lf 6862972516324592599178) (lf 9060614244) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118211393151171) (lf 1144016568390123578) (lf 118211393151171) (lf 118211393151171)) (node (lf 827491) (lf 1022431475360464928) (lf 827491) (lf 827491))) (node (node (lf 14429659287) (lf 3473751) (lf 7674674284960909033504) (lf 14429659287)) (node (lf 62125695672337) (lf 9298086841542593069086) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232238784527) (lf 9150539935839179931724) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859755) (lf 1022439173821022268) (lf 1859755) (lf 1859755))) (node (node (lf 18144022454295) (lf 981871589245796382) (lf 8560145030894435418160) (lf 18144022454295)) (node (lf 66524816023605) (lf 927836088755142700) (lf 66524816023605) (lf 66524816023605)) (node (lf 972894631594852500) (lf 9150566962934502342742) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8389566549) (lf 972854491500707852) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1384601) (lf 3260685) (lf 6493992585651732906004) (lf 1384601)) (node (lf 10846892702916925472774) (lf 139646432968709) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 35738356162593) (lf 954862084565925940) (lf 35738356162593) (lf 35738356162593)) (node (lf 6375989279) (lf 846758100450377748) (lf 6375989279) (lf 6375989279))) (node (node (lf 11879456911) (lf 3227961) (lf 7969876227838769135638) (lf 11879456911)) (node (lf 97318390243469) (lf 1135043454599921784) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973352521) (lf 113257214492736) (lf 5973352521) (lf 5973352521)) (node (lf 61029942616103) (lf 1022439172210409508) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5973155865) (lf 3457381) (lf 7969930276531855818784) (lf 5973155865)) (node (lf 1482931) (lf 1134993975838277662) (lf 1482931) (lf 1482931)) (node (lf 8191291231262545068174) (lf 1035940071998275660) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484301) (lf 124807858061382) (lf 16980484301) (lf 16980484301))) (node (node (lf 52228882882575) (lf 1144008872278605868) (lf 7674701319752812838968) (lf 52228882882575)) (node (lf 94905178115550791936065562) (lf 810743597954924590) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441748119) (lf 1144034160576168026) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712007864) (lf 7969669057857863204878) (lf 16712007864) (lf 16712007864))))) (node (node (node (node (lf 1335431) (lf 8523604031) (lf 7305658328797149446158) (lf 1335431)) (node (lf 122608365592731) (lf 98964972503092) (lf 8560181067388035842110) (lf 122608365592731)) (node (lf 68723570860077) (lf 927837188266770478) (lf 68723570860077) (lf 68723570860077)) (node (lf 136903762043033) (lf 1022395190134030348) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 9887797105876965343236) (lf 3326231) (lf 7674728321559367811092) (lf 9887797105876965343236)) (node (lf 3825606697) (lf 1144027563976278094) (lf 3825606697) (lf 3825606697)) (node (lf 14161584323) (lf 963872580610555962) (lf 14161584323) (lf 14161584323)) (node (lf 140202699579551) (lf 1022431474689376278) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 12013723795) (lf 3227973) (lf 8191147086930162090010) (lf 12013723795)) (node (lf 61027123585063) (lf 9297969747952281223198) (lf 61027123585063) (lf 61027123585063)) (node (lf 8043708269824413548682) (lf 1135026961187029056) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454227497) (lf 936845487771353136) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12550627475) (lf 3482023) (lf 7674728330355460833316) (lf 12550627475)) (node (lf 103915996995749) (lf 7600869300864496861228) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107603027) (lf 1135020364117442638) (lf 6107603027) (lf 6107603027)) (node (lf 16040714415) (lf 6051198665889813790732) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1613957) (lf 8389599345) (lf 8560145012202737745934) (lf 1613957)) (node (lf 10805829785) (lf 1116994971095728186) (lf 999913472794525776) (lf 10805829785)) (node (lf 1564735) (lf 7600896326860307644468) (lf 1564735) (lf 1564735)) (node (lf 104576584816600607743361050) (lf 124803965747212) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 81605370723237347941498886) (lf 3195173) (lf 7010483406417541988374) (lf 81605370723237347941498886)) (node (lf 3959808043) (lf 119855827943514) (lf 3959808043) (lf 3959808043)) (node (lf 112163408068740) (lf 954865383100809274) (lf 112163408068740) (lf 112163408068740)) (node (lf 778273) (lf 124804905271322) (lf 778273) (lf 778273))) (node (node (lf 117110136283283) (lf 3440975) (lf 7231871362397781671968) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 1134993975837982750) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 1144052852273938496) (lf 114912724033677) (lf 114912724033677)) (node (lf 811051) (lf 855787289937690684) (lf 811051) (lf 811051))) (node (node (lf 12684845197) (lf 3539325) (lf 6936804530807277813808) (lf 12684845197)) (node (lf 12819308695) (lf 94565516705836) (lf 12819308695) (lf 12819308695)) (node (lf 51133264076821) (lf 1135023662652227668) (lf 51133264076821) (lf 51133264076821)) (node (lf 111830139851395718072385586) (lf 7231916387398939181068) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 335897) (lf 3514795) (lf 8559964871516177481748) (lf 335897)) (node (lf 55528894341157) (lf 6711410693) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866543) (lf 7600977391653600460852) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389369941) (lf 936826794463068174) (lf 8389369941) (lf 8389369941))) (node (node (lf 1140973581) (lf 3506479) (lf 7969786155846221561878) (lf 1140973581)) (node (lf 26941055082509) (lf 126452897808486) (lf 26941055082509) (lf 26941055082509)) (node (lf 963883583311200390) (lf 954875276826345536) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892579) (lf 1044959918857977888) (lf 1892579) (lf 1892579))) (node (node (lf 14429708439) (lf 3277145) (lf 7674692299359418548256) (lf 14429708439)) (node (lf 91882494649641645491159056) (lf 9371900839435329765406) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 100949364644900102929432590) (lf 9371909871923351961676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023323630321834) (lf 1022431477373730878) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 18144022421519) (lf 1134993976576671774) (lf 7674737344151785357360) (lf 18144022421519)) (node (lf 94300641436780481642561560) (lf 9298113870836938735660) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 52232775721043) (lf 9150621006130030886998) (lf 52232775721043) (lf 52232775721043)) (node (lf 7852433461) (lf 5903624714399380570126) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1812045835) (lf 3211535) (lf 6789194534027151147028) (lf 1812045835)) (node (lf 10847144907794593103878) (lf 954875280248963148) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 35738222010401) (lf 9150548929844295155764) (lf 35738222010401) (lf 35738222010401)) (node (lf 52232909938719) (lf 1022431474555158548) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 14026940557) (lf 3359035) (lf 936831192039817238) (lf 14026940557)) (node (lf 130304007577741) (lf 1144052852877934716) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 963886874261880896) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798918) (lf 846767996055027750) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14563877015) (lf 3408231) (lf 972865486616985632) (lf 14563877015)) (node (lf 1532083) (lf 1134993975838375966) (lf 1532083) (lf 1532083)) (node (lf 8781650092016033906830) (lf 1144026463994773580) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1022435876628267088) (lf 1957999) (lf 1957999))) (node (node (lf 86441664369572064459407374) (lf 837765197128482862) (lf 7969876246530466807864) (lf 86441664369572064459407374)) (node (lf 105016045559963) (lf 9297996778346138517550) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609976631495) (lf 1117019159478976612) (lf 122609976631495) (lf 122609976631495)) (node (lf 1040507) (lf 6493947546356924235790) (lf 1040507) (lf 1040507)))))) (node (node (node (node (node (lf 548871) (lf 2056411) (lf 6125039686479826386958) (lf 548871)) (node (lf 88521357582479) (lf 963865986695086126) (lf 8560262128882793775160) (lf 88521357582479)) (node (lf 9224227824150620029098) (lf 963865983540789294) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 999917878962176150) (lf 1135043453861691492) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 10403029131) (lf 3178773) (lf 8191147083631627206676) (lf 10403029131)) (node (lf 15503515811) (lf 1117004866700378188) (lf 15503515811) (lf 15503515811)) (node (lf 35737953509409) (lf 98963563511860) (lf 35737953509409) (lf 35737953509409)) (node (lf 52232641437727) (lf 1130531059751780372) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 1204243) (lf 3522875) (lf 8560289131788860375062) (lf 1204243)) (node (lf 6936768500368374268044) (lf 9297933719155262193694) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107553867) (lf 1144030862041055296) (lf 6107553867) (lf 6107553867)) (node (lf 1071984270166999206) (lf 1022431475763118118) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 14563942553) (lf 3211625) (lf 6789194542823244169252) (lf 14563942553)) (node (lf 1482805) (lf 783720897457799212) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 8043744299713359953998) (lf 7583965263) (lf 7583965263)) (node (lf 8523735143) (lf 124809066020952) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1335443) (lf 140204511707358) (lf 7674638246268285353998) (lf 1335443)) (node (lf 8191075032088930599054) (lf 1035926879402246196) (lf 1044939574134669374) (lf 8191075032088930599054)) (node (lf 11658900736126696718380) (lf 9371900848231422787630) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 136354006220952) (lf 1022407284762116108) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 11610988683) (lf 3408159) (lf 1044916484390486036) (lf 11610988683)) (node (lf 12416524455) (lf 1144030862041055237) (lf 12416524455) (lf 12416524455)) (node (lf 1613893) (lf 1116994970222854202) (lf 1613893) (lf 1613893)) (node (lf 1144036915530023070) (lf 1022405086678351898) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 1220629) (lf 3211591) (lf 7674728324857902694426) (lf 1220629)) (node (lf 97318524510351) (lf 9150422816960100646942) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388872717) (lf 138546787418176) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915945) (lf 1022439173015715888) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 102815008776339) (lf 3506547) (lf 972867685640241188) (lf 102815008776339)) (node (lf 101716973625493) (lf 9297969755648862617644) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698586323) (lf 963886876006727764) (lf 14698586323) (lf 14698586323)) (node (lf 7583965233) (lf 6493929530858903093260) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 581639) (lf 1024065) (lf 8191291195521168441358) (lf 581639)) (node (lf 87650737709102135901454371) (lf 112159112134720) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 69823350956079) (lf 918833285130879028) (lf 69823350956079) (lf 69823350956079)) (node (lf 1126021967331868826) (lf 1022401787338113038) (lf 1126021967331868826) (lf 1126021967331868826))) (node (node (lf 113810124972175) (lf 3211559) (lf 8191075027137100775446) (lf 113810124972175)) (node (lf 12550774955) (lf 1135026961925505114) (lf 12550774955) (lf 12550774955)) (node (lf 56630687899719) (lf 9150566947541339553850) (lf 56630687899719) (lf 56630687899719)) (node (lf 6241787937) (lf 1022413883174158368) (lf 6241787937) (lf 6241787937))) (node (node (lf 1237015) (lf 3244369) (lf 7231916398394055458848) (lf 1237015)) (node (lf 1450033) (lf 918821192918990878) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 9150512914241415659596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056429) (lf 936852083230507068) (lf 2056429) (lf 2056429))) (node (node (lf 846764701211852940) (lf 3506559) (lf 7010609521500759752752) (lf 846764701211852940)) (node (lf 12819161239) (lf 7822338316140471222316) (lf 12819161239) (lf 12819161239)) (node (lf 102762974726246480931749908) (lf 9371981933915436531796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 8560081960708442816524) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1253511) (lf 3227913) (lf 6493974571253223391252) (lf 1253511)) (node (lf 6641602578041397330052) (lf 7516717063) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551768223) (lf 927840485996347444) (lf 140200551768223) (lf 140200551768223)) (node (lf 6376087631) (lf 1044959917650018318) (lf 6376087631) (lf 6376087631))) (node (node (lf 3288473613) (lf 3326257) (lf 8560117995003019984918) (lf 3288473613)) (node (lf 97318390292645) (lf 138547391594608) (lf 97318390292645) (lf 97318390292645)) (node (lf 4899528773) (lf 1117004865827602496) (lf 4899528773) (lf 4899528773)) (node (lf 57731139018789) (lf 1022420480512458788) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3825410071) (lf 3490139) (lf 855771896305139744) (lf 3825410071)) (node (lf 97318457409704) (lf 981871586896986142) (lf 97318457409704) (lf 97318457409704)) (node (lf 114912858267791) (lf 9298140910026889052236) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194605) (lf 1022431477776384068) (lf 7584194605) (lf 7584194605))) (node (node (lf 52231030448159) (lf 810742499986800684) (lf 8560226095687728234544) (lf 52231030448159)) (node (lf 136901614280873) (lf 9298140892434703007788) (lf 136901614280873) (lf 136901614280873)) (node (lf 65427317907527) (lf 1035947767908565082) (lf 65427317907527) (lf 65427317907527)) (node (lf 2039929) (lf 5903633721598635327502) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 286739) (lf 114852565098911132447113276) (lf 7231844330904412749838) (lf 286739)) (node (lf 122606352326799) (lf 95666572230702) (lf 882808887232200764) (lf 122606352326799)) (node (lf 9224227823600260169882) (lf 1135002771931004974) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777753) (lf 9298276032309361573990) (lf 1777753) (lf 1777753))) (node (node (lf 11476787339) (lf 3293461) (lf 7969822183543728963604) (lf 11476787339)) (node (lf 2751782949) (lf 1144026464464650316) (lf 2751782949) (lf 2751782949)) (node (lf 96716463925156082222497824) (lf 9298194940028278063156) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 140202699612375) (lf 1022408384944848918) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1812127763) (lf 3309887) (lf 7674566195271317061658) (lf 1812127763)) (node (lf 8707709974640019669132) (lf 9297942726354516951070) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698520779) (lf 117655261069376) (lf 14698520779) (lf 14698520779)) (node (lf 66527500755045) (lf 1044959919260631078) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 50031738707987) (lf 3391851) (lf 8191147092427720228900) (lf 50031738707987)) (node (lf 33538661720085) (lf 8043564137036567134252) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027440332) (lf 9371909873022863589454) (lf 14027440332) (lf 14027440332)) (node (lf 8523735087) (lf 127558583386204) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 106501) (lf 1148555359906676926) (lf 7674674275065304383502) (lf 106501)) (node (lf 8191210140077751713934) (lf 1116991672560844852) (lf 972885277826285636) (lf 8191210140077751713934)) (node (lf 12685107373) (lf 9298140893534214635566) (lf 12685107373) (lf 12685107373)) (node (lf 52233044189211) (lf 846753702403866636) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 13758505101) (lf 3211553) (lf 7010456384819777716246) (lf 13758505101)) (node (lf 15637749925) (lf 1035945571099918422) (lf 15637749925) (lf 15637749925)) (node (lf 55531042086981) (lf 918836586081779770) (lf 55531042086981) (lf 55531042086981)) (node (lf 778333) (lf 846761398985261082) (lf 778333) (lf 778333))) (node (node (lf 10182981044251920580612) (lf 3342663) (lf 8560226083593100328986) (lf 10182981044251920580612)) (node (lf 105015240155279) (lf 927828389891932190) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344237589254090412032012) (lf 1135033558256894016) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136355080093864) (lf 1022424879901212728) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 120409073868939) (lf 3187075) (lf 792724800056721446) (lf 120409073868939)) (node (lf 828761849185206420) (lf 9297996777246626889772) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14430134467) (lf 981901274516242516) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 6125039685380314759180) (lf 958515) (lf 958515)))) (node (node (node (lf 1630343) (lf 925761) (lf 999877188910809102) (lf 1630343)) (node (lf 11476983971) (lf 116553870213125) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705567) (lf 981883680853590068) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241869909) (lf 1022413881966198798) (lf 6241869909) (lf 6241869909))) (node (node (lf 113811198828687) (lf 3326247) (lf 7305658333195195957270) (lf 113811198828687)) (node (lf 11745452171) (lf 126452763508836) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 1035930176393625658) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 729121) (lf 1022421579755667488) (lf 729121) (lf 729121))) (node (node (lf 10256777027746147745798) (lf 3490133) (lf 8560081971703559094304) (lf 10256777027746147745798)) (node (lf 62125695672361) (lf 8043708244528061857822) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695823) (lf 954875277900152908) (lf 1695823) (lf 1695823)) (node (lf 1958091) (lf 103360737542204) (lf 1958091) (lf 1958091))) (node (node (lf 103364428988556) (lf 86870478815262) (lf 7674701315354766327856) (lf 103364428988556)) (node (lf 104465954029718) (lf 9371864818334892130348) (lf 104465954029718) (lf 104465954029718)) (node (lf 119311307415701) (lf 9372062998708729348180) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121131093) (lf 936825694481678348) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1384581) (lf 3178765) (lf 720657310414012436) (lf 1384581)) (node (lf 810742502202318980) (lf 138546787123205) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 35738356228145) (lf 9298086853637220974644) (lf 35738356228145) (lf 35738356228145)) (node (lf 8523604055) (lf 1022408384810631188) (lf 8523604055) (lf 8523604055))) (node (node (lf 5436219409) (lf 3522869) (lf 855766398747000854) (lf 5436219409)) (node (lf 95119232770189) (lf 139646903238768) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416069) (lf 963883575726948416) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076771388835266596) (lf 1022431475628900388) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5972893717) (lf 3514795) (lf 882793494069411872) (lf 5972893717)) (node (lf 97318323159184) (lf 1035914782559731742) (lf 97318323159184) (lf 97318323159184)) (node (lf 122609439662223) (lf 1117004865827799116) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389501005) (lf 1044959921273897028) (lf 8389501005) (lf 8389501005))) (node (node (lf 34636696870927) (lf 94566926385196) (lf 8560289146082511536176) (lf 34636696870927)) (node (lf 94905178124558541550665770) (lf 1144008871808729132) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038389123694614) (lf 1035947768579670106) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66527500640313) (lf 7231799294908138962958) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 1335429) (lf 139105000063164) (lf 8191075022739054264334) (lf 1335429)) (node (lf 122606218076311) (lf 1144009971924451374) (lf 972880879779774524) (lf 122606218076311)) (node (lf 68723839311931) (lf 9371864819434403758126) (lf 68723839311931) (lf 68723839311931)) (node (lf 8120901717) (lf 1144052852273938544) (lf 8120901717) (lf 8120901717))) (node (node (lf 7453250302387237781643) (lf 3227927) (lf 7674701299961603538964) (lf 7453250302387237781643)) (node (lf 3288670245) (lf 1035941173053407310) (lf 3288670245) (lf 3288670245)) (node (lf 97322144410151951708749891) (lf 918836583665762362) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202699612319) (lf 1022420479572934678) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 12013707411) (lf 3359043) (lf 7674638252865355120666) (lf 12013707411)) (node (lf 26941189316623) (lf 7527082316872943042590) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197963) (lf 119853479051328) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243913) (lf 1022424879364341808) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10671579275) (lf 3285391) (lf 7674692301558441803812) (lf 10671579275)) (node (lf 103916265447603) (lf 6862999537914772619308) (lf 103916265447603) (lf 103916265447603)) (node (lf 14027423888) (lf 1117005965339426894) (lf 14027423888) (lf 14027423888)) (node (lf 16040911023) (lf 6789041407241773760524) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1155205) (lf 1040497) (lf 7305766415188206534670) (lf 1155205)) (node (lf 4362346527) (lf 102263641604154) (lf 999907975236386886) (lf 4362346527)) (node (lf 16980091061) (lf 1135002771931398190) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961290) (lf 1022425976460066828) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 43433863667727) (lf 3424547) (lf 8559982887014198624278) (lf 43433863667727)) (node (lf 8560118009301034123428) (lf 1135024762902249558) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926681115943859833552900) (lf 927843785336537146) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6376071201) (lf 1022425977399590938) (lf 6376071201) (lf 6376071201))) (node (node (lf 10268876947) (lf 3457357) (lf 7674584212968361459744) (lf 10268876947)) (node (lf 105015105872015) (lf 1035914782559436830) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724082829) (lf 139646433361984) (lf 114912724082829) (lf 114912724082829)) (node (lf 893003) (lf 1022439173552586808) (lf 893003) (lf 893003))) (node (node (lf 12684894363) (lf 3441021) (lf 855775194840023078) (lf 12684894363)) (node (lf 12416606375) (lf 963864884029161516) (lf 12416606375) (lf 12416606375)) (node (lf 8043744303020015894674) (lf 1035944469373681748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811091) (lf 720652912367501324) (lf 811091) (lf 811091)))) (node (node (node (lf 204817) (lf 3260675) (lf 5903633724897170210836) (lf 204817)) (node (lf 1351717) (lf 117656804573248) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 1116991671687970868) (lf 12819325087) (lf 12819325087)) (node (lf 68725718605909) (lf 1022421578547707918) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 7600842271574581174406) (lf 3522861) (lf 7010555464011580047382) (lf 7600842271574581174406)) (node (lf 1417261) (lf 136348368306276) (lf 1417261) (lf 1417261)) (node (lf 127007486173379) (lf 9372062984415078187066) (lf 127007486173379) (lf 127007486173379)) (node (lf 843875) (lf 1022435873407041568) (lf 843875) (lf 843875))) (node (node (lf 10671546515) (lf 3490135) (lf 828750298540867616) (lf 10671546515)) (node (lf 62126769446929) (lf 9371873817837565493278) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232104501263) (lf 9298113888429124780108) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056395) (lf 1044938474623098940) (lf 2056395) (lf 2056395))) (node (node (lf 18144022454287) (lf 1035914784774340638) (lf 7674728336952530599984) (lf 18144022454287)) (node (lf 11511056563710483300376) (lf 9371873825534146887724) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 117112082825364) (lf 1035945568885309526) (lf 117112082825364) (lf 117112082825364)) (node (lf 8389566517) (lf 999876089399181324) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 756688309946728580) (lf 3293453) (lf 7231862348601457147924) (lf 756688309946728580)) (node (lf 88859811084653856798556166) (lf 139646903238720) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592305) (lf 9298113875234985246772) (lf 4362592305) (lf 4362592305)) (node (lf 8523603999) (lf 1022420479438716948) (lf 8523603999) (lf 8523603999))) (node (node (lf 14026940559) (lf 3277113) (lf 882787996511272982) (lf 14026940559)) (node (lf 130304007577765) (lf 1144050653720461432) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047094345) (lf 1117005965339246656) (lf 7047094345) (lf 7047094345)) (node (lf 65427989127239) (lf 1044959919126413348) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10268893333) (lf 3506533) (lf 936836689597956128) (lf 10268893333)) (node (lf 12550840499) (lf 1144001175227236382) (lf 12550840499) (lf 12550840499)) (node (lf 8781587041621250719886) (lf 9150621000632472748108) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484269) (lf 1022439174492110918) (lf 16980484269) (lf 16980484269))) (node (node (lf 52231030431767) (lf 1144008871808172039) (lf 855785090444673080) (lf 52231030431767)) (node (lf 94905178124557991190806554) (lf 837765192497971246) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610110881991) (lf 9298276025712291807322) (lf 122610110881991) (lf 122610110881991)) (node (lf 16711876792) (lf 675618015605342222) (lf 16711876792) (lf 16711876792))))) (node (node (node (node (lf 1597575) (lf 69826975227999) (lf 7674593210272011567118) (lf 1597575)) (node (lf 105014031999119) (lf 98965106720820) (lf 936853182272372798) (lf 105014031999119)) (node (lf 35738221977645) (lf 9371873826633658515502) (lf 35738221977645) (lf 35738221977645)) (node (lf 136903762026649) (lf 1022398488668962828) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 81000834017446539126980612) (lf 3162395) (lf 936830092528189460) (lf 81000834017446539126980612)) (node (lf 7046832169) (lf 1144027564110495822) (lf 7046832169) (lf 7046832169)) (node (lf 13624729795) (lf 981886979388473402) (lf 13624729795) (lf 13624729795)) (node (lf 140202699514015) (lf 1022435872735952918) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 14161207443) (lf 3260741) (lf 8560081968405024210970) (lf 14161207443)) (node (lf 91277957943850287122169894) (lf 9371756724247253647390) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 1144034160575987776) (lf 1679437) (lf 1679437)) (node (lf 66527500738633) (lf 1130517867491098672) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14698111123) (lf 3359091) (lf 882795693092667428) (lf 14698111123)) (node (lf 103915996995733) (lf 7822230229749414133804) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107619411) (lf 1144027563506401358) (lf 6107619411) (lf 6107619411)) (node (lf 62129856913457) (lf 6493920523659648335884) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1105927) (lf 1024121) (lf 7674728318260832927758) (lf 1105927)) (node (lf 10805829777) (lf 1116994971229945914) (lf 1044949469739319376) (lf 10805829777)) (node (lf 35738356244527) (lf 7822257255745224917044) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825607806998102042) (lf 1022439170599796748) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 81605370723245044590043142) (lf 3260709) (lf 7231844335302459260950) (lf 81605370723245044590043142)) (node (lf 3959775267) (lf 1035947770123173978) (lf 3959775267) (lf 3959775267)) (node (lf 116561454579844) (lf 9371900854828492554298) (lf 116561454579844) (lf 116561454579844)) (node (lf 6241853521) (lf 1022439171539320858) (lf 6241853521) (lf 6241853521))) (node (node (lf 12147957909) (lf 3457359) (lf 7674593220167616217120) (lf 12147957909)) (node (lf 8781442908838841073806) (lf 1144001175226941470) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 7896134317226884448332) (lf 130306155323533) (lf 130306155323533)) (node (lf 614443) (lf 882808887701962812) (lf 614443) (lf 614443))) (node (node (lf 10805747853) (lf 3359103) (lf 7231952435987167510576) (lf 10805747853)) (node (lf 12416508055) (lf 1116987273641459756) (lf 12416508055) (lf 12416508055)) (node (lf 48933972254741) (lf 1144030862041186388) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 7674638245168773726220) (lf 2056419) (lf 2056419)))) (node (node (node (lf 598041) (lf 3547567) (lf 5903651739295679725588) (lf 598041)) (node (lf 88253503491431971867082756) (lf 8926298176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551866527) (lf 8043699249423435006004) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389369933) (lf 1022431474152505358) (lf 8389369933) (lf 8389369933))) (node (node (lf 2214731791) (lf 3522863) (lf 792716003963699222) (lf 2214731791)) (node (lf 33538393350157) (lf 1135033558256893957) (lf 33538393350157) (lf 33538393350157)) (node (lf 1035941177349128326) (lf 963882476215304256) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859779) (lf 1022408385884373028) (lf 1859779) (lf 1859779))) (node (node (lf 7895918115861830975622) (lf 3359067) (lf 846764697050382368) (lf 7895918115861830975622)) (node (lf 91882494649641645356941328) (lf 8043744273325080887326) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 100949364644899552838074382) (lf 981896875664425036) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 1022435875420307518) (lf 1941613) (lf 1941613))) (node (node (lf 34636831121431) (lf 1144001175831429150) (lf 891809489417191472) (lf 34636831121431)) (node (lf 12416622745) (lf 9371900847131911159852) (lf 12416622745) (lf 12416622745)) (node (lf 52232775721031) (lf 1117010363386036310) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 6493920524759159963662) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 2885787659) (lf 3244303) (lf 6936768486617095995412) (lf 2885787659)) (node (lf 11745435815) (lf 963882479503720524) (lf 11745435815) (lf 11745435815)) (node (lf 4362575929) (lf 9298122882434240004148) (lf 4362575929) (lf 4362575929)) (node (lf 69825364451407) (lf 1022435872601735188) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 11879587985) (lf 3391803) (lf 8191291199919214952470) (lf 11879587985)) (node (lf 103915460010125) (lf 6641602572536254922782) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 981901273039798336) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563297027211302) (lf 1022420480646676518) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805780629) (lf 3424615) (lf 8191327234213792120864) (lf 10805780629)) (node (lf 1466531) (lf 1144001175227334686) (lf 1466531) (lf 1466531)) (node (lf 1712209) (lf 9372062994310682837068) (lf 1712209) (lf 1712209)) (node (lf 7584211047) (lf 124808529150032) (lf 7584211047) (lf 7584211047))) (node (node (lf 88521357615255) (lf 837765197262700590) (lf 882806688208945208) (lf 88521357615255)) (node (lf 103916399648923) (lf 9371783754641110941742) (lf 103916399648923) (lf 103916399648923)) (node (lf 122609976631447) (lf 1135033558256894052) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007707) (lf 7010456380421731205134) (lf 1007707) (lf 1007707)))))))
set_option maxRecDepth 524288 in
private def p37805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e8627086df09421f2a9cfc7cb024a4e6a9cec5af0b6200b29cdc7550ea6025c9695151a73645442449142a737122c24691bca73307440e580870165024604880d2a72f1db412e82e2a72b0df422b92e4a7271e2c3f08822a7231b843aa826b06154e3e27f85810ab5456630f87f687cb0f948ac538582aa4e129c6c61b0fed4e2e163842f036a0c329c4c5170196025a9c3c17d02f61fda9c2c61d0c154e0e2d387caa2b30f8c03b51399a5e13246895071a27241c41c69158a21b01a400e826aa01f403c85f81e92219444688890c503d240529c0c3e502a60f2a47ec16d2561218643088fca6ff17d43fb537d8daa25c447486eb07221c2c9bdc3d30fe94de63e987690daa1fec4b888e913661bbc1ca85c1101d4dde47688d5933a23529bac50724a5496e15e925aa6e70ba43ae537185424ac249fc99d127d4dbe2f987caa6d309749b4536d86e60e429b5c39112eb25d44ce88eca6d31f6c36a876d06920ae420f86eb05c64d9e4b989ad11a54d9646d8902a4ef49dc3de5363807200ec9b0c37507c20eba9afc25d1dcd3c3e1478f0ea6874d0c0314327864e0cbc207535d80c64d0c051448f871a0e3c247535ba57a14b24bfc97f135a24f29acc37d07914d5e30d8604a6ab26744ba48679356219c0314947928e018a9a9cb0b089a2c829a8c973135a26da9a7c17b00ed4d36194828aa69717dc2fd822c912726bc4495331830a4cc24d0c9b513421ef29a4d3471756106c5cc5347883a109461d5337a66e225a444c9b111114d16031809b268721c44325341853a4ac299fc109029936ce33286670cd2363a6c3c66f0ce6361a6abcdb30c9e19446ab4db39ace196c6d9533d86ba0f6c47a88e0a677012c02683d0a6731f6c4d1c9ad13461ef24adc9ab12b521ee4d7887aa66f26ac45853358fca17b496286fc90e326c44385333830e4cc607f8076a65f040403b532d83121fd255ec043112a053255dcabd157601da6c4c67b0cfe3622995c06304c222f4432494790ce26ac4a3532980920d12993c0f700ed4c960c480769033200c40c532387e6241c31f53218202165292bc199085e495a96fc8050f364b7a483c907122a25a298fc8050f2620a2408c80710214c764018810a63703fc1204953935a254a98cc5a70c894c5e3c185830e82263c2ac494192de250298ac10300ed4c4e48a890698af32444278c56930326744c05311a4da26ca987c59f0cca18da986c801031a19ac31d530b8206165a984c44124a14c1e969875ca58f1b5c963530581ea034a981c7530f8a192a980c4c90df94bfe25d802ca5fb491497dc2b107d14be62858542a5ef143c2d3864aa5af2024925840d249e0e0c1c292d6913f26bc44f52f5916621a64348062a49720243ad82d105a6492a979c8b111eb26ac47a498f931e26d449d48f992d623e2430c86111a1264e4c98740a5e30df496652ef819e15e2974c19925d14bae3bc92eaa5db0b1c21792eb81620c324afc9c112bd205e21988090eea205a974c80906fa115c204482d8b5216ac016436b901220b21b3c36b00e60d9a416c45f10594b9e4048826a5a320240d592d0a5cb05741e852e38a2e144c01646ff8dae1bfa970c6dd0f2a136c38452df88ba20a296ec4631051263636e86e10515259e430898d0e81217642e8966a5b702c418752d9936a258296bc51b0a3200b296ac5110a1a00b2969c6df0dc200b2968c5ad0d22193249bc99d126d4b3e2ce86550c6d4b360ae83ca91bf1f24306485f90be237a965c9ad12fd0c7e15e831ea5930ae41a5831ea4ab49543a052c789921bfa962c981133a2552961c0fb06d94b063a08965133a264a95fc59b0bd94af64af89c1126547be3d387a123dd4aee15e834d063d4ae64af89c11365236e4ce88daa56f1ff415e844d0646208c46d899d13894ad60898144a56711bc1eb52b187b6018c47b8869932e21a2957c3810f96047c1e547018932137a196c04d0e020cb414552ad80760a8c124826aa55716b432352a981ca08ea08bc119022e1f2a953c377080d4a961ba83caa54717c43e552a18246172432085b6a53f00e40c08076a53b09241d68266a53709241345299855e1cb224fc04f093e142c26e52978dbe12f28b5d16b09d2139c8b6516ba2e213bc8b543338ad6127c26e424f8666101412782d4a52b2024163875ca527062494752918f2a142c3ae528f809a0a9c03b528d853a11ec1eb528b85861de4287875c8bfb17f43e552898aca1652943c04f00ed45ee3d187a722f54a1617c836ea5071b74940c8050f9549fe0df81c3076122f64d888bca4fb06141204925935e249247fc8ff136a229a93dc7fb11fa2414430885d1366259c31c863b0f5a1cdc4075279889602dc0fd47338e661ce43de83ef24ef268c4d68900a4eb01c4311527392721d0442e8994a4e3166c30885eca4df1e742be526d938223f2935c15d045d496636a87db0eda4962409c8030eee10e44095269912e26ac43f5267900e143c3255265831a0fda931c8070b5a1a3428a8644a4bb497470652619386497e4da88fea4bb20ec695525b86e60fba92cc25d0ddd495e163840aa4ab26d44c752538ffe167432b8636a4a31ffc0c683f2937f27044df524f8c961f24206524d8cb6170a925c64b0b6616d401652498dba1e5c1448708a48f19b427f84c90ab14916038807506dd) (ReplayFast.packedGroup 6 0x506aa10c43d1055507e042802ca83b1dbc95c541b884a1fea1bbc3770811506641f88331c294ade3c892b6a82f0b4c2055415816e1e4419052f5a5ea08eaa09c0750c51504605b8791271d503e3ad830ca81b141c05b87910ab5502e93d83f0a813142c35154078e8620a2983c1af035a10149835405830e18a2a01c1430ba5500639f863ea7ff12ec2e853fd80e2165a9e5c3770759440e21793caa09b440c0ee904ca7f70c043ae53f980e218a29fbc50f27d54fd60c38626928f251c2c553f3811e0362953c2c7254d4fc626d8572a7df127426053ed8f26209a9f5c779016215229f4c70b0fe54b5e0d292d6a7cf093413353e581ee0d029f1c4c50e114f8624c84dca5ff050c1bc92ff0bad4f7e3b586110fb2166c32d93dd895e170c29689371299255e4ab8916a7b71e4c384870505521cc29ecc5a50ba1030e16780c306814f5e25e85d0a7ab12c44888062a7a7217448b5317895e4c5a9e8c08d01a14f3e0c48628a79b0ad439553cb858e10329e4c4331029260e283859f12fa260c96c894112ae18fc2af81e90bdd4f1e43288cd04e94f162f6895312c54f0e16684068c774ae431d53c18e561fca9dfc25d25094ef604680d8a7772194472835ca7731c3c987c76b261d4c5e32a931713154ae695c87faa49b12bc308859b0fb249329dbc85310f94ed60a793b39126216a9d8c08d01a54ebe328850313294eb63cd8826a757194431b53a98f3620ba9d3c37307ed4e9637493938b86253c4bb49ad8b0226b29c1c0f701ad4df649f8964a6bb1dd440c534d8bee189a9a3c77526394cfe2cf86590c6f140c31b533585661caa998c59d2647141c31b53178b86252c4b1435f90ca23941af530f895e1ba2980c7690ff54b7615e83f6a5b71e6441352cf927a254c2f652c981ea035a95bc2b9131115d63a78574a567126427052a190ba18da94ec1712561262e281898aa50b1f6c9be5265805e4d7292dc8012645493e27f9316a48f1b5c99a473580764a72399c7350e6527263f2930093830a7495949b58f1e4ada4d8c809249d26be4009264935b1e2492349ab8ffa4e4a4d4c423268d269e4039382934b201496e432790120c9a4cfc80124b52676021933e933701349a6499785624cc24cac7ff261d264e3c292c893231de496d498b8ffe4b3a4bdc5f1254125be07d928487e720041f946e98daa1ba2096c03102591bf636b86fc84c300cc13042638066098a12fc03304bd12de01a84b6896700d425944b1806a12c225ac0350969027e017809e814300bc050409b805e026a04ec02f0139028e01780a2829f010c0a7414d808605320a8c04302a1052e021814a826300c409840b9808202e205ec041017902ee02080ba8183010406040bf808202fa13bc04504ed09e6022827884eb011413a427d808a09f209ac031026912e601a84b884f7011413d4133806204ca097c031025d133602384cc899f011c26744cb808e132a269c04709a5134602384d0916f270445b44979382125a435c9c110d524ae4e0897a90af265c42b491f932e247a465c997119522fe4cb88be90eb265c43a48e3932e238a440c997110124a64cb892a90ab26ac42a491d93562472464c9ab1191225e4d58896911726ac4454915935624a2477c91511dd235e48a88d689f725bc27d495792de255a4a7c96f129d24e64b78938915725bc4554989933a264a123c99d048d25ce4ce899a90db26b443648eb935a23aa4a5c9ad1295248e4d6897292232444491496b9222262a497c911125d24c64b58988921f25ac487490d92d62432472c96b11c923364b588cc918325ac46048539362214a48dc9b1123521464d78850918b26bc46247bd93521ef248bc9a70f7922e64d287bc916f267c3de4741932a1d0245ac9910e8113ee49884fa892f245c24b42479172091a436c8b7048d21ae45a824680c721b4031486590d6018a431c86500c5216e43180628023216c008485790ae004242cc8590021215642a801090a7214c00849619392208a407c9c3136a258431f43ef90020fba1fbc80107ed0fc640083f087eb20041fa47fb8ff6203a411c7fd104518ee3ff863a8c7f1ffc31f46378ffe18da31cc7ff0c7118f63ff863c8dd71b5437546ed8daa1bb2377c6d50ddd02460248090a60b012498252ed8ef24bb292bc80924ad0cb6152832ca56b00e495a4701809e1c02955c80725554a9e40492a68667013c199529b85464a6a127c093049d0a2e026828a89c3013c27044e5809e139226fc04f09bd137602784dc89c7013c271482b900a20aa414c8051051209e4028826905f20144174269807609a2324c8070c91191e4038646881f2024207464d900e1932322c8070c89192e403864aa633201c98c48159006205212ac6e104a9129636f84a481ab012406a40d980920362384c6dd0e11057e025815e81af012406b40d180920342069c04901a502ce01b80b2828b00e40a247078dba1c1a382c6dd0e09099e01d826684df00ec137426b807609aa136c03b04d912f601e84bc898300f426044bf807a12fa261c03d0985101e404840688132024204440b9012102a206c80908194bde40392f6a21b00ec8865303900e4c0a4c6c04d13194a5e01e9296931f263c3a0485190a200429d1c7a30f4e46ea5c9d3a31726303c1a58bc097270d341a98b92a74734d461b834917d9)) (q (ReplayFast.packedGroup 6 0x1b84ae9c2af04d54e963b584af27495736ae68ed0aba315a4a6355cfa68e4a5aae6c6d11ecd572e3688f84ab931b44777539180d601cc07e81032721571e3658ed6ab8b1b749e693352b4d570e4988864ab831b7436f85f709c10d6e18b835aab7f1b3c3688f7c9c2b213c70a55a38072568aadec063122212e2addc0fd0a7a165aadcc6dd00d21caaadbced91e6a121c79155b59f0a1e9c79455b3831201dc15882ad061556c607e8590ab5f1f1c36e86e100ea062414583ccab5b0ab413555ab82d60a54a9855a99d923b0c1c68e6aab4f569c76484891d8d569e245848d1e2156967bb8f890bca3a8aad1c115010e4b4aad0c6dd2b3f01d4395559d80e603fc07c9390ab3725a498983f0ab33068c0cf802cab2f1e6434f882eab2b1d0c3a5834092bb13ac24885bf099e1864494895cab27126425f55918a2a15e295ac1772569563e12482668bdb167c2f64c138b12161c609558d8ef20c3a2a3c0fb0206151aac5c59f0c7d56262579572ab0f143c3225585855a09baac1c02704d510b62168818a83b16943e5533fa67e1964a0e49c98dae2722ac0c17902bd492e3e486412496103aabfc77d10511c5e14d8716a5a345248b2846f22a906ae96881ab0eb6103a948c6dd252155f60ae860aaaf70d4c171536d87aa4db2abcc37d080d55de4c488b8aaeb4d544b255738dd214b4ab8c93912ed55be157826eaadb16a425e556b927e1562923c4c9248d55a640294f4aacf0aec1f755658b4a189aab1c101048155861bd81390759557e188830d04ca0b24016555d8b4e500a952c3e12549556e0d292f6aab304740be815f2aaf17d4aaac3c30f95554e232815e97b3554c5ec865317b9554e327865d17cd55462c7859701ee15f2aa7c1e92999553602f806107b254f4098554b863609d2a43c38d04bd127e27084dd093e521a08ec11f023a1f2aaa4c50b0f3a50f2442c92f1109551e16582850f2e0cf2aa2c17d0bf6057aaa1c7090e5515362a687490a895506096953f87ae54f647c888ea657139c248812f265612c2a9dc6fb04ed54e644988c5029609d40e9953786260342a9ac02f01d2216aa99c53b097954c6072802f00860424a97d4df10c554b63a5875b0a9154ae0c280f3297154a61d381448af724bc44e45758aea15eaa93c793105d0d6e43288e506b51c5e0228033048a1c5c13b88c51176216c38d826090f312c44888878aa4b1cbca91c0750c4d54860388626aa3f03f42ca45378a6e165aa3ac07528e954760a5800f04e9546e2d3819b0c8d54662879318aa2f1e6ca8ac467105d544e3a1874f0a9150f63bc943ca65724444484ddd8e1a377238bc0330e2e1c34995551180e61652a87c7f10e5d54362768866aa17040c2ca550986ea0f2246fc15d11be4b92a83c79705121c1aa82c7490eb60c2229bc5370a7e1d72a81c04d02ee09fc03b550182de04242f2814ea9ff17243e554fb82c604240fa812f29f602eaa7ec56701a952d607894b4a9f7222c43f54f982421f2aa7bc109025d53d61ba87caa9e7093413554f180be016c030825f1182223c43b94ef825a53b6004809aa9d70ee43e554e9878a1f2aa73c24b04d15396085812ea9c7159430184dca9c3267444a94df911204baa6ec62f2995536e13194d984f2231445d54d79182223aa6ac24504f1533603d94cca9a704b4a44814ca9a30e0401654cf907e34f2a51d4a310fd533605d94c910f9532e0878193029a225c45054c990e20272a63c08501e2034aa62c7c70799530e155826aa983050ca5fc3ad076252f61568268a97703fc93e54b9807a01da621cc59178210646544ba7988610545d354b7883e104c5d754b5810a02caa59c65d0ca636b22f6c7df0c2a19942f654b1a4ee267aa57c10f029552b6148828f231552ae07080df229152a60c083a507d1529e04080baa94b03b40719008a947225c0a55077806200d40199076a9430a4413d549f9ee63c2437d8f8aa93b16f4097549ba73a181aa4cc1250059525e15e8320a693091412f4b9785ea09a24d4d3491352105c2108b96a92b112c15e927911fe0fcaa49c83b106634d2a29c80928a551ce1be9472a923517469b548f81e6035aa46c795050e1c22a3ed47d1a31522e096948991122252a43c7950eb952163c78822a01b07a4806548391d60e4aa40c5811ab551fe1be83ca9c2b20ec4268e14a8fb20ec6fa545f86fa1164a2f94608817102c3a88828a8f720ec66a542f8ed650baa3cc875111951de1b9841307e151d6038836ca8e71154166840ea8e3140c29944318eee10c440c546f85120f42a36c11b02bd51ae22282b9282951a61f09446a8cf0b1c2178406a8cb32dc2c08caea8c71e64a30c4591051517e3a8840ea8bb211c70b545b857a4942a2cc84719a5515e2278ca4a8ab1ddc40c545386fa1f2aa28c6cb0a594fa630793e8a89f1e5426d8704a89b09743ed86eaa8971cfc1fb47b58f6a208aa24c41b133d511e1ba83aca80f501c40c49a58f362692a22c37f0515510e22582bd135d51061f087f6a87f0dd41f083aaa87b0b0c3ae543b81ca028aa1cc18d07e950de3b88bbca86b09741c854338ed21dc45f454318b3a18e2a17c4af0ddd50b6630858118d50dde2158376a857050c1d6542985560db22afc5070f22157aa13c3ff0f9550964238c0ca847140c98653f18f2a4fc2a0dc7d70ee2) (q (ReplayFast.packedGroup 6 0xaac5cb54ab81c652aaa52c0ef294950ce3b19432933b058c4ce499b854a266a4bdc49d12f525be158896eae7703c4b9d4f8981e23e22acbc4652b2d4a6e01d929aaeab1e740678344aea7048c04a81b0aea31164abc570586f65c12ba7c90510ba18f29b6c7d126d95d360c59102a81b1a04a06423d847e08f403b574b82720ec2ba4c50f0c915d1e48383f4aa4f1a74a93532585624c92ba2c4bd004a02caba1c2ab05ea0dbaba0c2b30e615cfe27a80ef10b55cf62b284e2ae770214a63879d01a14e0e1109382ae73010c0b48866ae6f0a543739735848a0982b99c00d01795cc638184deae5f03dc2b4972d84364ec2b95c79d0aed5276085816f29395ca6150972782ea219a003c035123a219c00384b0ae4b03d49e857238ea21d6c2be5721871a04d2b8fc52b29995c76246823aae37147c2c85719a7b61ca2b8bc5690b295c560eb962cae271d0c3a88308ae23007c25e56e181fa5b82b87c2b326295c3604a80930eb917362e687caae170744b84c1010b2d5c1e30d8728ae0b0de4016570382020742b80c5692dff03dc2c856fd8ede140c32c852ca65f05e499756fb8f36119c41456f986f20dec9715295a2064a54b7bc1a1033a4b4aa51c4ff0a590d0eb2e810f29450cee1a1875106750c863c2832086ef115c1bb56f58c92192c2d686a88a8b564c2a253c386fa4f0ab79c6df097d5bc607993b0addf16b43478644addb02ac1648096add7192c1028644add309748c456e78d2e20aab0dc1092c355a5627784910aa25a52a7bc16329ed5b96301815e9b4b1b9c6d24c7d8fde0e3463e56e3a9fe188ab70c53d01655b7e4628274adbb24b4466827aad4b0f64b52814aadb71374b3684e0adb314a4b6bc07b2dad5b1e18d96c6adaf037404e56d5827618a2177c2ef0eb95abe2a896aeada7041c0a756d1848a09d2b67c03509de21a2b30c0812cc15b36294954eaba30884ae856cb8ace1372b64c56f041e531ab63c6fb04f553e62fd86268623223c47c83d8860f0c1c3a583108247048ca7c56c5829e5b0e2bd84ce826f04dc03b55e58b7e1244a8095e509695b060c39652ad7f062431155ef83121fc431254dfabde08ea4acc61929be2562b5ec49909815aee0c380f32d73083c12056b7830e188ab5ac0e90a4e0272b59c07d01395ac634c964cad5f13a426556ad856a01dab55c5a70c955aa60c380f30481472e36291caad4f061c12056a591f2226ab0dc1632c355a8e06e85270aaa5332b50c1ff28d95a7e03d80dd017553ee06e94faad3b074c120569b8ad25a6607b8594ad2f04740af561b825e221c449961aa5e708ec97983daad2b17a426556938226087c0af5691876a1f2ab47c2af250d5a362e594eaad17169c3235689856a0fa2a86c0472a195a1e00a801b00ed5a16009801900ed59a61cc87ca842f085cb3454ef90e253bab41d53d02695a06295809cacff0474b20567d82021642b3dc49b097925f64d0897d0dfd59e62b285f709b959de023849127a959d61cc826aace70ad4396439b828a0e6c3e5567183c2579ab37c49925661374b36c7950e0d59ae0b594e481170224045875cacd317e4b2b566782fa17e43115665863602e2ac7c2a32b1d598e458823aacc3154c05d565f83d20c5c05c565d83d2529aa97c0312a5d596e24886fb0999596610c93d0813f01ec293809eacaf05f4a3656558b4a1832b29c03701f201dab28c4e70922132c258964f9236249ab26c799105d592e209843f133d355e34c92da9a9b592c6ab865d0cbe3532b25c6531aad592608585c12655591e2f2814cac8b042c1c6812cac870a4c1eb564182fa17e40af563f848a01144318865117a233447c825f04ea0d241eb563d919a09e2b1dc5ff023e057ab1cc56f09b958de147824504c558d62b793b0ac67169430d85d4ac63058c08481ed29c158be01a84f110d158b604080b8ac5739bc37d8e7aac5317947524f2dac523c542438f2cac5311f42408f10ac4f0234969561f8eaa587ab12c3e12b59588e0248065068a0db2771cc3b046e2c4a73bc443089e2c52739ce771dc63cb41c78e72ac43037c72f561f861e58341864db78e2a36dab0ec1632c3704240a556098f8e083410383d09aef1c546904c898e1a35da643c6dd190a322438a8c86ac0b58147b784ef1f093c3eb048f0f1ded58661c79348ac2f2234097561581e202140685613807600dc187561181ca583e03e809aac1b1b84a614ddf81de038472f4ddd8dba377c6ee8ddaabe7083c1a24c8dabe63232b05c38f18e539deb058e77071239b2b05c38b071a3b9ab04c29b052a3b7ab03c03500663baab02c4f709e63d9ab00d60110c5580e07280ed1c7153be44494eeac03222409a55ff806200d473c55fd874e56b2afdc045008239327c4c08501a90d6e3d2835a9efb3e247be86b71f053e2636686bb1f1157e644c814cabef39ec2f28e68abeb262448183f4ab3b01cc03883e89b8701acace4dbb8c5e3a826a8cdbb0e1a370a6a7cd551aa21c3c6a74d2d8e1a34b2af9c70d192157c66258c51095e311aaf7c8ad1126052aad6c6e12b5957b693688e8abd7159c26f55e98dce3b42af3c1650299579648f8898abc706241f455e181d60d7aaefc04700863a6aaeecec90d863cd2aedc7c50dba1b7c30486070aca137aaecc5c118e5575e3e386dd0dc20a2c23183caabab) (ReplayFast.packedGroup 6 0xdcc15d825d07ea57b41ca584d889e559ac25d2ef0eb60d02c24d26d12e1611e232980ab08b10dc40a584388665182c1ec18d0cae4944482931310ba26f4c1e57cf8a0e5f3ac20c829105660fe3cc86a2b07b1fec39b978ea66f4cdc0a8583b8ea20c32c1cc283079160de0d1851b0c9960d614197888dff1e1c37f58338a1e5bbac18c761131160be9369438b05b072c0e8808703615db636b976cb05703cc069545b8896516ac14c68f2759609e12687caa9a30dfca68582583361a42c11c75b0a32146cb09802cb0436044c0283fd0e9e608234ac5150d2a1922348c69125555f0e46d97c2b04316b4347864cb03f5bbc3a79804b03b00ec01c83b0b0371a4cb265819a4da559abbcc1772ef1435e8a290d703ba4092a35c34928d549ae230926ab02f033c19d57bb88825eeac0ac85d13154ba621992e886ef06641bb41af854a0d920d6c1af035a4b4ac09c6972ff16046347882aa51720143cd928ab01f1a4c96d56e788ca5b9ac06c66325b5602e34e882ab013066435158078eea5d6ac02c68f104d5f762328828a5cf497c400841306e61104bee89a0a4970df497384592676492a1b5c69d06d5600e0cc9472b0031a5cbffc19b2e915ff64839430a2cf40ec87781dd22cd5fee283818d08821a0492d57f988ca20babfbc4650d3a20baa45c10902c6522a9e1c43327855d461639750afeb0b0c4c857f3af6218a2bf6c64f2fd90f7e1ba813f07be0eb2bf8c7930e0949ce93994a2957b214c0b18abcaa2b1e6ca8a574f85761054220974eaa2b1a74a8a57ef88be495abf6c66726614c5e2ce9316afd702b40e84b11887e2c42bf4c50f0a915f9e0ad85b102495f961be84572f0206a499d81a725a535a633086571ad15f8e3a987caafc31e5438257dfae0a1f2abeec73d0f720fbabedc5150c915f660a3827107a117862f089a2afaf1b9c25957d5806e00e40e4578f8cae5e3abe9c4f710cd5f464648278af9f1e444c457cd809a013c38457cb8eb60c2a465c27511962262be4c68126615f1e582834916195f165fa834917455eb62ce97acaf871114a0a57c184920a2aa45d48b02955efe01880350b8d5ef622c882aaf430634bd057af8dae5ebabbbc37f2eed5eee0c691fd120e51daa37c46128dd03160628104af7310d4058952d25d5245e2e1894f122d5ede48383f2af6b16b43e554718caa51c29b6c41326d95ecebb595069fab48e42938fd4af6301d43985747ae8e47f239dc73b1345471e21f91c6af5f1f944d157998f261c1a1fbc80112c625a44d193130e7a0fda8fec6552f3142460c6925a930713244c189c8a11747f48459090af5b141c31e5185a30a40640fa90c8af0b5e140d8574f8b3a063432a85032e9e4942bd5c1e520495ea63b287611ae12ff65fe8b29087e2c3abd3c02903615e9609181b097fb11042228bfcaf2b1954bca407180ea01c41b257a381f602ca953d14d221207b485c50c385620d92132c265061d404e86181f5202547f684885bd0b8247f2847d015218a07d48c0508ba11616ec847442988524a9abd0c59d0d02141c31f579f83ca3faa4c9c27113255e76701870f1c15150638c8e0e8a7314e42a0875caf2b1f6425797952f331674bcc579b816e409abccc5030c795e5e45b8970af2b55d4377515f8e861d3c2a150eb83a203ec9cc5035a06a457c0ee90eaa78711549e151ff83aa452a5cad1ff172a2fbabc9c18302895e4602784d900595ba620f96e8a59b0df49669395054e0a2a708c70d1c2148160be815ea3ff0d4c1a48c38850b1e5c14282552ade1c1a848d205212216fc8ff578f8b3a18f2bc6c04b009208b2bc5c10306dd128e25185b6972b0d345ca5789867a4c141a25787804a034abc2c0250b6d5e0e4c086feaf030df422b840ea5df1e74977577f859a116c207577d851256341e883c900525dee0bd815eaef3044c0af577785960a0c12a4647aee6566432386490b6a146c0165775850e0952bb9c5b30a321912bb8c50f01625dbe3bc854aaedb0af43c595f5900257d2bb5c2b50e615da620987612af62184ab35767883e0d2415c9396a8c351843a89750aaf7097415d957aaecb0b1cabc558d89ba4922a61c7792b1a530c186463b8a06196431d53e3927e236c3c280b7282a0c8c3d3827127c61572ab3c3730832559a6dbc7191b6d25f636b897c8a6f03f429b57638dba1f2a983c809260d5d4e3ab9752aec357043e5495982de2562b3bc4e72ced5a960b396a4873706041cd562380d2588aaa0c16d2a81260e3408982a743013c9d0524f8eca493ab94c4f92e515c7e06e971e868707a41a156c7852a5b1aaf2c4eb2bc95b3607196ccacbf0204b2f495d82de2572aa7c0dd2a9d54c60b29530aa1f0ad4a8755038072540a98bc7d9262d1cd61518734ae4305b4b90532f80964cbab22c16d2c8959860719660acb713ccb2d564782d2591a04fc0e3013d58661479618aebf05ac09754cd81ba5332a95c2b52a5554ee14a953aa90f0a64a435493906e524aa08c67528215d764219418892f1b6424b486d8db621b2123c6db048d21ae36d886aae8703ecba153838ad24e0abadc43710315bb628896ecaceb0ab4b3a569382ee5a4abacc2af0e614d2614793489b871d146e153918e8a4e42b0fc7452c3d58d610d9634ab5f05f4ad75529830254a2babc3e12a1127263c489c8972f)))) (q (q (ReplayFast.packedGroup 6 0x29da330c7e700d6430c37887050e161fc441c895d172650cc5068a51148e297c3ea8660941b0d241a98a0c92bb00e401e91e923be42144ae91d8907327ac4fa883913dd641e34d84db2aa24fc2169d39508ae4bc4153837d267605741bb81992b3a5dfc20792cd047a0b4c06a8224a7734ee43fd5905909e2fbac81c9ad12fe272291bd23d209e154c91b59018b5a5a32c7fca3b109e28dac68c7932f99619e270926ead1f00ecb4741318262003c13152cd82ba1a6c22b978105a20b4c966939d30e55f0e33786691ba55a36025804f0c194ede9db80baa9470dfc3e5533d9672211c5be4e158b5a201c3e598671c271b7c26f4e01ad1a4ad2699c5552999334641b884f1a75324632d94a2922f1f6432d8916986b0a7499e4beb97d638546994beb9c262fac9e48cd097d7384c4098beb1a6661146488e01186a2186b2588612ecd384ec688e12ae67018c433892f10fe5ccc266463f88821a04c718507057a0634bfd863f09025f0c4b258fd879208541e6564fac9e133aa0bc0d127a2505ac7dc5a7318963e61b987d726214b1e3f292c6afbf201c3a9851b2fbd5f8e40397e30c9963de2088814b1eb1f8441158f38c82209ac78d303100e192c28c851b29a21f2ac18c6d5306163be15e941526ca494229ac0a90a9514be29a87370a5d1cb636e872ca1ab1dac3e986590ff51d0636a880105761d021c1c2af04d10b461c182d1081d408e86a81dd20454b1e3c492c6b1db0aa41e758eb810e00b2bdac8072f6963a668f866719f5639e98f8e0ab1ab1b54c6a58e58e321c3c69558e1848a53649a4538f90024e3ac49c70f13915f3e0c694390f7618e2af0c59f031a18fa9c7c681031a141cbe7890312ca16162c294428467112c33a8233046e638a95bc6d50ed6624c9c742338896063428398e30466240c4b298e08b0b1eec31f4233846602dc3c8850708960af440086d511b624fcbe792b7282a0c8ca06876105221614af058e3831a141c93c88a725b2497cc70c63f0f764b72c6fc8491c2d4ade36a92b6835f03d419581aeade30804b784d938cea364ac6ec2e501ce0b8a95bc76d256d0b6639f82d8afb361cc26d93f1291a056c97145efafb217ba939c4af24e55f3e15e97cea6eb4dd432b92b8b1b70fdc31f58d5895e1dac32d98d4b1af166cc6b58d98b3a12bc32a85c6b1af18442e147b58ffa1e3427f8989120627143da83eeb1ab160493955c38a0619542ce876b095e1ff436a98c913164c5c4b2896326aa24dc4c4894b261e14cc29687870b8e0a6c27b80e902de570ac69c8bf11ed25560a3827112aa17ba5bcc70d16f14d6e3b0864f095e140c4c5858926b530d64d28c3493071f944c145938206164abaed75d1c311986330930f26a21feac68c8471a65633e257930f0f425bf237fc047008a1bfac66c5f90c414df62c397ed26fa50326e4c07126352c3e43488f707ad2c1e587834b160d307e3c18785183d370668d87191a2d36de6dc8dc90e1e37026a8cdb71aa1381e38a870d1c0d0b6616c8532b197160427f93dea8a3262c4b289370a0612bc3b59451262d570eae18724b193262caba942eb18f1e642b958c58a2a1a4c32258c3ad164c640dd988ab18315fc9fb58bf8eea4d742eb81c50a9562f630d86a2af4b5c34bd258bb81fe0dbac5cd47929ed333e04681b09947333c4278ca2b16f1604336854f0a3e16e4308865b248648f493a8590b0971194415575582ba1a6c3ce80cf08c249ac116984b2eaa0a0c13f98b72936181c04987c90682265c1e558b7830e01dabaac4610d36237c972975509aa0b3ca68584b819e1e7408080ff309562d62d2861b0c0d547644b88c92a3962ce03d80b8b16326941b658af807a012407a9324b15b17d43e558ab81f60dba9e9c7ff275e167c9e958a98856050c9e553238b3e19e499158a7894e049c2eb58a58cf24cfac51d56d0bb16286084952eb13f140c4c4589d900653d2bebc4f32fad597e070965ea85f1f64a1746ff8fc21bfabf2c7552fc94c3e3ec930eaf531d8cbd4577586fe5dd2a26c76d289954ae024952aaceb0934b3a49b188660694c4589b0ac7f00ccb1f536b8eda513412e936aa9471daca51589b8e86209ac4cc28d04ed268e41a8849109a34da39ec96312d2268c989873d07e9625e32e8ce8a94712bca51526f819e49ba939c4ff24e5528e2c094a2b12b24041fa589389fe263ac48cc5517e60d2c5cc54d38212534ac47c2bd07dd62363348d18b1171d2440c588988260e42c43c4990979512e92f92d9289557ce10895f297bb2f3432d8bdcb10b194c32f8bc8a897512c31f58838492574ac40c4bd0bad61fe3a7854ab0fb200415d87671311350e2c385891a8531762c48c5cb0f7129c2eb58798cd24eaac3bc5db299561d621b8c54b0e7136c30658718f1a19fc411586f85860cfa17bc2e705ee1d7248bc6d5095e245ac36c0a9032e0732c35c0a90a221522c34c0b70abd4c1e3219306b0cf1b74bda5865a4da267ac31c4fd11695e0e00d9782a6230fbc98887fab0c30b14ae9585f89325caac2ec5952a255e0e0338144a907135425254198096012411253b9a90626da4aad78312a91a560cd8694907b1f9c41e94188f9f1f3c9dc47418eda1d02c2dc44b133d616694d83ccb0af1d841a5944d30ab4d9c9cb585386e60e52c28c25d289a613e4ba8394abdb) (ReplayFast.packedGroup 6 0x5e043fa595d8e1e1c345f5595b8f462faacacd95903aa075c7225329809201341a2445b8dba4cd43fa41a7834e01343a6875508b64ca40d3c7c7034d656674581e91c91655e01c86e10dbe023408a802ca8170634335865328154c4615d9310b2ab49b49425953ac5a654643d88ad0475653e7478ea50df63a6ab15c6cf1ed14da6b158e84972b2e549b48d36b29b65247b85947b28e3b4aca5c4ed09d63e2aca4cf850df63c1aca3cec50df63b72ca2c4f309f23da2ca1ceeb2c6e3c0ac6fd2fd25695dfe7b286e71dd9524671a8e3b0b7e387a0d3c1a72efd1986a48866131bd5e2e158978a835357a476e41a7834e06a49695907b20e3c82c93c7550f8e649aca0c20d24f919864238660b0935134c249566b27f0ad4396593d85661cb222ac6e108a964ee7778e270a4e3baac9cce350a523d9ac9bcec705b63b32861c0fb05f206f421d9473218564d67188f410a4e3d22c99ce251d8e0b74761593184d20e8c186592f9d12391c0ee8ea6b25b0aa4145592b854a2632c94c06f00d60d92c93d6f7081964960bc933eb2473b9c78a82dd1c6164867918ef305ba38f2c8fc299053a3b82c8ed8490dd1646e7248e5108fa3952c8cc53d0979645e7ba86c71ee1645636e86df0bf6138276fcedf0dce3c0ac89c5cf2de564464238a7ab21f1f1c36e86e10796266ca6255e9abd23b0a708c1bf03664e6a704ce111c1158fe073963e8a6b1d4c3a28534b21b0abcb479542a7731b8436f93b8b2170884b20590986e6106c1c859079ce216fc78b538b8e8a070c40c5295948627d4518841506a62bb2215c42b109e4a542158d29271663a4668884307c2589469e8c5b1dee204c12e8bc2b1d31b749e6529588561f1c94a95a128ba5e041e483cd267e5714c2b98df908634f2c2bc74526395f96154898caf3b1f143e387bf0412080c9cf545d8dba5d72709c6dd1c254a5694a842aa7735664981538b8dba34a43868d30a6d330441a58bc2a6bf199468f52fd837604ec0e2939aa52b1fd46684f2d8f8e0cbc19583c899a32124668496f9e5a3b34764847b1d8d210637082f308ab0aac134442d878e0d02215c42d08561b744c892fc885710b422a8c9512de33543e3842b075510b622a8c9512de33543a283e1085a210222acaef12de3354579874d0ea61f1c3a2838708aa56b494a8d371c0a2fbc20f825d1dce10cca2e445592de335469b8e050f8e1d1436e92fd0e165e041e48455266a571461c936917de4e2c881496f9a6e1b743e3896f25fa5684bc083c9079a1cacae28073267f082412052fd9a6e1fd49784991855e1caa4b7cd372f3a381436e8e0d12de2644bf28c949323381469b979d07a64cfc1a38aed17de204c70b838712de587cad68af315de1d5437086df1322029c6be802d1ea219646fa819f260525be99f834707a634dcbce8e0525fa0f8464a8aed17de204c4b74aed86e61f6c15d825d272e4ddc1c8496f9c0a1b74706935f0e221c4c64a896f1a6e5e741f58af315de385c21d899715d92bc677986e71ed52bb616b8e050ed20dcc3ed83d315da2bcc5788aef0dc21b7c9dc818b037656646fa86531c7a1fec7408ed901ca26cc0b5926d10ce0fd443982c101354ee670287690fb61d4c3e281c90c96049c6fa865327714d7e64a83d326be34daa4cc0092ebd4d7e70287db06e65e749b58bef1026517297ec841102610dc97e533f9c0a1b74706935f267e1ca45f5870f30ad4cfe9af83d31a6e5e747028af315de1d343e287550f8e1b8436f83e12c4a32543ed8373267e2fbc43082bb04ba30e4770839111d249b4ab383f5087a110423a818b067a0d045bf8ec3077e03240e09498a67f381464a87db1a6e5e745798aef0ea61f143aa87c70e8a1b8436f88130616385c05881bd014e07143258d7d005a37d409297e702ae378c5bf867d267d615e70287530f8a1d543a298572b5a325477b825d17de204c1858e17016206f47c7864b1afa19646fa585787c210dc420cbeb1a6e210470b535f9a6e5e7470286dd1c1a4d7cbf2c3e117d61c3c3948f58af3b105420b979ca6bf38143aa87452b5a3254184841326be2fbabcecbef1026385ab13c11b2c4d5e0636e976585521caabaec0730e5509fe13f833eaa4f0e2c1c69198a99f4fe42ca5433a5e22ef29cac2b930ad386670c86d10d9e48e2707d39517d6210c7038e0ea72b20fc424979ca5e321344278bea9c3345f43659176907b341c4228dcc85a703940b5823a83575d7441e98de802f06ac00b82d29a7734ec41d884d108e386269dd2f11a7220cc69d52f1906a533a966c5030a0e336a8efc0ff218506ae97481aa94a330241a58bb890730ae438698568357524c0d5837710724ba469e495d909e381241cc1ab06ee4ba4330c84f1c2d06ae1bb884703551026015828709bd0dde22b980a8357005cbf2822f08ae341c1be81ab06ee63a422b837d002e4cec330437788ae602c423815d254a316c1bb801706fa06ac68f933b081233ec330d75503324b32204c7d726ea1dc492b8bc286ef1044212976517850b1e0cc9780802f066400b422f8b4a514a00bc06d00d600e401b8013002e00f49ca845725e20a9c1be81ab02ba176cbbf8409081e0a2c208874b0ea21d6c1639527218610cc1bb83e90a9658cc6a6990701aa165411786610bee20e44ae8a0d23d21b2c8f1495da926)) (q (ReplayFast.packedGroup 6 0x180e0188ed102d603ac75a803708ee049c3e287c70dc21b7c0248085005a0494ae88f6d03b6123497a4477ab9a180c78b8429117a11dc78195011ece21c49498e352716070c7a08f6b09061e9c4068d34a52702648ef97610145477e37082d705ba52f47754603885222f423b8f032a0221c49498e5923be38d403d86031da2026c16b84552c4a3baa301d2931cb2477c71a807b085222f423b8f032a0201143018f6710e200c40b5996f1dd65b5c147886710fe65a40f1943b1eb565a62c080baa87765dc1de8e98a3bf4a4c72c82b1085222f423b8f032a02011430180310dc22e5c07d8eeb051e477c17c81bd06ca3ad4189808103863b440b581d710ce21fc05c51df8dc22e5c775929308ee3c0c21488bd11121d343aa8f41071e586416b943b010e3ad4085812d02d6058c7688e9923be0ef41a2543b8ea61d142a197a2a52710a445e84771e06540444480492c6a3bac9498ed102d650ec01b808525a6041cba08f4132730e3c09657418ea61d1417c9972a87711dc7818429117a5404b1a860325263b440b588711c6a5d0416b943b2ec364e47b557419dd60a3c07a82b106ca0c4c9e3563580920ac421488710dc200ecad68269172e0e1c16b8e3529de583c0b18eb52c4e3a62949c429117a11dc7818eeb252638d4b12d6251e820b84b0c56259c6a10a445e84771e06540443881b71d6a3dacc9c96b2a527070ccba92931e8154067b386e101de038c07480ed1e2e396471a8ed103862e5ccba8f411dd64a4e16b961888ef180c7b382a7131a11dc07780e31e2e0cac72c4477a5260efc74c8163054e263418983bb1eb611ac018886710d2238444c974108ee3c5a949c2a7131a0c4c1dd8f5b077e3a6494988991102540478b832b1cb207cc05f854f0aa6384c7b255018dba0a5c14f8eeb1ede5894394529387763d6c1df8e99054e26343a687552e82587478b834103ee077c0f582971eda3b4475a8eeb01e658d401d8f65252654047b44429824e00c43a687c50eaa225421482a7077e0eecba0846b131a3a64b6f8f5b1e2e58741a08163021207dc0ef81eb029e3db47688eb50bb603ccb9796351ece3d942eb80ef2a02218c7b4829f2bde3dbab6fce990dba1b7c30195372a963dbc2768f6509be13842b285670bb63db472c81f51339552e15a87f10e5954de3e387bf0dba3da427595db32d9180e36e8f6709ea5814a878f6888ef03bc23b87a706b9131e103824088533c0c3a684c7077a3d6c214996889cb084c9e84429877a3d6c46387c50f8e1efc36e842900ba05ac0b78ed11ed25d8410596411eca0084272950f1edd1396b6386fb1cb209ec079953688530ef47ad88c700621b84b6f997f33063dbc9a496072a960914775803b2b5a0ab413483a308523d042728e5901c20374cc044e580961b7436f96271d6a0fb465186fb1eca15bc30184e4aa97552c13c82751cb21bec189822101ae15bc7b25983adbe0ef47ad817b0096231c15a99831dd60914aa582751cb20c4c110968501a1660e15a803b00ed660671a8b971e2d65fe14a9943b1d23dbab6fc6dd2dbe0a549e68f6eadbf036c1de8f5b008a231c36e886326923dbcb3996250fe23bac7b4824509ea552c7b380f71cb1131e7818045118e225401887c70f7e1b7474c83d102c60424b0e814f0bb665dc78b829132fa3db4cbf96df01b6650c9d088631cb23d9418b84c729415b7e0e996df048239640ee8ed0b2ff058c084814f0bb61f1c3df86dd03124e847b495011ec9650e3e387bf0dba036c07b93a13286218ab6fc1d304823b4407581d510c63ad4b978f672c6a5b7acbec5db0dba1b7c2f484e11ec965de0e999771cb203d419796591d6a0754cbdd27d1da165de0e981dd29763b42ba0c2b1077626341df832b1eb63a6472c81f32c39581e022829510c511ae02280431e060efc74c435181fe0f4c13887c706a20f2499f83cc86a30f4c0bc94c480030a4c02286e106a200e4cbb97412c0e65ec76880ff02fe11ac1ec88f111ee231413a8001048a21a477582ab172e38d406e8e59009201dacbdc3512c0e5d04cbb8293008a1b8424583db11e223dc4628275000209144348eeb01ca2e5c71a560782c205c40b38ed11d32044c025997b1c214f1e0228eeb2c0e09149e3597786a20f4c13894c50072012c0bb93491ede64f4b8799770fed0d461e9871f06a165dec8a99439ece5b7e2748f64abff5d041ee5349b28a13b46e4d9151ec91c7e3e38841075a58321a8ce7902da57fc1498271008a3bac122838d04ea231c46288bd11e2650c1eb83d906a2372442d871f1edd11ae1c3960d1dd60e342354dc98fce64f21a8c29332ee3bac12284891e2e5b7c2458ed106a2396406e8e3508fe65e21a8c48b1da222eccbb8eeb048a0d4416b9349290e11ae1c48e7903823d021a8c48b1da222ec1a888f132ee3bac02b82931b923d6c23583d91e820e340e08e789b9308341978dc886a365dc1a8597b840e4c6acbbd9771e2e03ac073847b1da238d4cbcc1c31e8165de420847f1e810d461ea8eeb26920d44ba08f16b2eb1d4c3a299738a8652d2ba0c7e72e821fb47b7597187a609c40a394c4b2df115416b809ab2db4e847b2596b832e4b4acb4cf6d32cf20bccb2c81d0855658e68b825d177110b63a68755085a5f92cb0c0df01d6393a708c0391c21637e01c98deb2bf) (q (ReplayFast.packedGroup 6 0x104431887106b63bac1c69645025a3ad408388b311c71b8436f803731d50d6e0008f6706a200c40f381af1e5e05b412f8e590082218c4388603111a012c37086df00760d6c1c3812d020e042c0168eb5010e22ce71a97612dad0d6e0d781270e3e3c5c0208f2f02da00c437092ad2baa09b47818f6f05ae0d6a12fc0011ece0d44301888d03ce012c0d78f2f02da00c437088b31e2e097c775803b2c4e3ad4085812d070e0e2c95695d504da3d047818f6f05ae0bfcb038e3510e2207212fc603111a22cc78b80011ece0d440f3804b035e3cbc0b68031071a59140968eb5000a003cb138863006e22f471a82dd04bd22ce0d78f2f024e1c7c77596451d6a084c796972486a306bc79780db01de038c07480ed1e2e396471a8ed106a202141038f0306560342301c0011ece22fc30180ef01c6540478b8e591e0622c6152832b1319180e01880011ece079c0d78f2f02da21a40208e59008e3d9436e86df09be64542b78f690d663db20f3c4f509d237247b44001835e049c3e38603075e1c7c78b8f2f0912000475a810b035e3cbc301838703ce5502301c0011d6a042c0d78f2f03ce180c4588ed111663c5c2439540916722c476881af1e5e122c0d780011d6a042c797816d0c0604b444788f903ce57fa458c0011d6a042c0d78f2f02da180c0968887113e1d343a986dd0dc21b7c08088b106a23c0c152990f051605e479682411cb2074c105815d2ff202040c98f6d30ce36ca458c8b11dd6000475a810b035e3cbc0b68603025a223443a8f17116638d4470c2dd103922ce78b80011d6a042c0d78f2f02da180c096888f11f206bc797816d03864a347a048b180023ad408581af1e5e05b4301812d111e23e4446887503ce049c370871f2baa09b478b8f6f05ae207471a82ff1e8211ec3f683dc903b01f4073809a8c07000475a81af1e5e079c0b6812700621f143e387bf0dba1b8436f838d07163bac7a0803b0e3e5754886826d255a0bfc78b8f6f05ae3c0c71a80e7008a583c43988672a1a4d247b295eb273d00060d78f2f00023b44301838b036e3d02301c1af024e1d4c3e287c70e8a1b8436f86031c6a22c477583af103a3d04b0f82e113ce278cacc8f6b0bae152c5d08b9f0caa2e6a458c0011da2180c0d781270eaa1d14370871f116209b40db830c916306bc3e38127075a2076000881c8c0700040da8ed0800306bc797816d024e000407580e501be3c5c71a8e590e3e00dc0de80492e5e589c7398f6d1d3265f40f094d2800306bc797848b035e3cbc0f386e100020e1c1c6838b1dd63d0401d910d04da4ab417f82d71e0638d4301809b00f24b4c08d99711d31180e439887711ca477a0f3c6dd051a0a843958f6e800306bc797816d0c0608ec0f38f5b03a61b7437088b110e6242447088b311c6266c781800106265c9472c81e503ba3db474c82172c55238e0d781270f8e0ebc7758f2f02da1f1478b88e313ca38d40de8f6b0bae3d0416d84270cba2e7a4f2c03105ba026ca7789e5001653c443148e38eaa1d1418581bd061122ce0d781270dc21c7c78b88b304da4ab416b93911e060d64189831727a23962459c1af024e3cbc0b680310f8e1b841d683d72a8223dc0028009021221a40de8e99269238d47b7809b05ae0e0a458c1af1e5e05b447a83d68c0706bc797816d024e1b7445888b311ea238c3018eeb0e3e3c5c14e91df070e0f743f387ed25323dba8efc1af1e5e049c38f8f17053a05b401886dd0dc21b7caea826d255a3dbc16b8f032a1a0d647b2831709be159c72c4603916223d423bc16d05320e341eb41e783ce078c7b6972f1cb106be0d7846b9da21b247b544298a9e132a0d7c1af1e2e11ac23b842910e2049c3a987c50e8a06dc0da8f411c6a152c7b585d710320b7c073809b00f63964b9786451a9906be235842911121b840d78e35006e021c5cb81bd1dd63d041c781b51da205ac096810702124b4c0258e98835f11ac2148871287606bc72c807b01360b5c22a8eeb05c2180a0d7d43b23be63a47b7846b085222240249635011a3bac14d92931da205aca77812d05ae041c08492d31d3264a49a481af06264f1c781543b88d6039406e8ed11cb24a4e0c282012635477e23583872b5a3bac1c786039e82180c072881d836e3b42301c477020611ac21488710e9a180c04d807b1cb25cbc7b68827085620747ad90c3865e5962301d0c308ed11ae21488711d6a11ac71a91df0c063c5a8efc0e723be583a301c6031da211dc08081851d6a11ac71a842910e20ac494980dd1cb20db4195960926354a4eb0790c385ae5e2a301ceb508d638d423b842910e2584416b91df2f163c5a235ceb5021611ac214888921863b440b5812d070e56b477592930c060a6cca1529388ee1b7436f805b2526552c7b7934909da3a64b6f8f651132137c440854f0ace597472c529381fa00dc7b499452a6e13ac7b7817b1eca0ad494350c3a1863c5c9499979021610a4444812d070e0e3cad68eeaa527061423b80fd006e10a445e81631d324a3c9978f03055a3bac0e18f4105b65862861c477006e042c21488890562430c0968163265e3a62861c6e1172e3bac1c799788c073ad4085842911123b440b5812d070e56b4775838f1e82180c78b98572185180e768816b1d6a00c4075886710fe180c72c9715062e0c6478183bb1eb5) (ReplayFast.packedGroup 6 0x54bc0b68e2d251e0ab47148e27062e091405e953b13af2334441487d9cb23904b7985b9016a00f443e8e2301023d6c4eb8057017621fc44588971df23884025939b132e044c716816d1c3d275e72c8e3d020200f47b28313325638a437d831b1c6664947118f5b010202d43e287c70f7e1b747108d871c7e08444eb931b02fe4e7a6c3c62f0bd2532a43ece59098a1d343a987c510fa5bac0ff8205040615f471f882f1b0d3d96b7985b91cb202d401e8e231eb60204060887f1116225c77c8e2100964e6c0838113025e387a7adc10103de07a471999251c4121f6b7981011ecd02fe26280bf01ba03847ad8e591e8238aa05fc6df097a147c25f84c510fa21cc43f96d71eb6040472c8f411c563d9405e80bf0102074c7118f678f8a09040d981870ba53d9618983172fca38a27adc6df097a02d47b3487d8dbe12f428f84c5008202d43a6875310fa074ca668f5b1ec93be6a7b810f1c3e591c7b5487d91161b7c25f85b9098a02d43e287550e8a1b847a0887d001201ec0408f691cb2388c0d981b70ba6387c186954b02660e0c739487d816a131477c86df097a147c02080bd10fa21c404e8f691eb7396444586df097e16e436e872b279a0a341578e2d1c4e00ccb908f5b1c3e3daec898e3a9ed31b7c25e8f678e9a1d4c7b2c5771c721d4c3aa87c70dc24fac0da938b038606fc1c1840d07623d2473e8b9d1ddd3be636f84bd06265f9477c8f07062e3c6c15987530e8a152407c93eb06c93be618997e51cb23d0477c802f1c520c5c7154f418dba4cd277ccf4102020c4cbf280411df23d9477d829d1eb65a9c7844f65820249f27a0c88b062e3d027adc4eb2e4d3d0636f84bf0b721b743958729279a4cd41578f111dc25c8473899130fed3cbe36e86df1daa3964b7984bd1c4a147c017807b01ba0274439886f10f602f41898f2f2fca3b1418b93351d8d3cbe44585b900823b742768f171dae644c73594f71d163cbc764816d0542219a797c3bf1d8a0c6c1de8ece9e2f13b446480410f8a183cb9485d31d9257f4761829b2e723a2c1de83bf1d9e5b1c7624c3d8d8a3b643628c3d00013c0e7c385e51d413bae20e87fa987b1d4c262874d016a15fc2bb8ed10ea61d543e386e1036a4e2c0e181bf081a3d44740929727d652fc370826d1de62e761c78c3d18de10745ce4ed18ea61d1436f854909793ad64068ecc9d3317e435145558f8a18247ba85551f0d39e636e87289cb31b7cc8c4e359f1a3dd42f48ea09b6711342154d8788561f1436e87010c1a36cc6c34ddd9f06154c7bb4d67ab4a359c2ef85e31d35359e7b985e91d3d238e0bc96a08f4b012c08d88e28aab3e3c75087eb0bca3772235c5550aae3dc21afcd67196206345a4400180023d9a12fc7c50096013c304400188d60d7c0268f0300d21e9412f8f6b2b823d940008e790ea61f143a286dd0366070432588191742477c30d86fb0e5a3dba6e4d88517992e863a987451eb50d7e3d2825f0bf23a646e480011cf200e471a835f028604ec96985351cb22e821afc7450f4a097c2fc8e991c6a20647a08dc91ed6000473c818300721d4c37086df1a9a150c29a854b005a06fc07e80b10c52041c09c8ed100ee09b43f383e506be0a347758f2f07125a9271acf6b0f4a176c0008e79038206ec0e28ed11d6a38d40b2835f01ca043c03e814b2996225432894c897433d047b587550f8e1d1479783cd321e4ab478b83091dd60b6c1c48b9b0ca22e826e2d4b31b8a193c6f84e598f4a186c36e950f1ede383e3a2931d13cf1b7470747a5800239e47b381830f4a3db431147a584be3d9cae08f6513ce3c0c0008e790f4a5de4a6286dd2a1e3dbc37d8e99009201944eb8e5903ba65ea7b3c0011cf23dac7b48f67260606cc3618ed0a3bf2afc3298ae09edb04ec0008e791ed6097c3648ed12d7638424f3c0011cf21e9412f804d1b923d9c0c189e69ecf000473c8f6b0ea61f143a285d12c563b447adc1bf0382152c40c8d4c9b93000473c80392771279ebbc874d0d4a279c5cfc3bb1051279eaeb82a913c71fd431347a593c61e9475a49e384be000473c80390f8e04540cb821d26764b4a3d2c7a504be000473c80390ea61d543e38745031611ac0df81c1041e08447b5854b1e82103440c8f5b1a9a0fb409d98ff273522ce024941e8f4b066c98146038306189a1afc0011cf207540ee8eb503ce39621adc11325a50d46089990a85ff1f1435386a10442182212fcf6d1ed6000473c874505fe097c40c42ff8ea61d141a8854b1c6a3db47b582ff1d6a18bc3e28645000239e43708d4d02860d6c1368eeb0d623b440e08f4105c262145f3435b800239e40a18f6b06a23db4b0f825f8382097a1a8cf6d1ed6000473c81bf04bd0bfe0008e791ed63db40d9825f8d623b420f3c04932ad06be36e86df09c1000600081af1e5e049c14e82991e2e1c7c775400180023d9c0d78f2f02da079c74c810906a238d417f812d04be03bcc878f1685ff06bc79786e1070e0e341c58eeb1e820bfc136435183ce3a64084804300023d9c0d78f2f02da049c01886e101d2097c0968387071a3bac38f95d504da3c5c7b7960505ae1e94244835e84bf04240218f67035e3cbc0b680310dba1b7c443888d112621a42748f6509c2176c0a741e780023d9c0d78f2f02da00c402581e70c0622341a8825f1cb2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1c76485558fea1e8c2aa4bd38c32256c76e8e590f8e3b0c60c9913183a64ccc578ec90fea56a41d787ed17a53076c898e6b0dbe12f428f96f30b72389401e8c1d111a21d445f80a30142039c0058ec7290e62bc7644c1d9cd60124a7b8e8b2c4e072260ccbd11db1256e76c895b17a31b0476b4b9d856a4a7a54bc3a92ba9256e72c8f4112b6389476380e70dbe12f428f96f30b72644caa58e6b1d9205b40518873111604d41c395d52b51256e37082d7070664ca30cced50d8a3b622aac7ed17d5131e3d095b488d74e2496940bf800200f43a987c50eaa1f1c3a286dd0dc21b7c2aa99132de6061cae784c7017e040472c846b0c361fd4959859504825bac54b80772b66256c1f381cf271210ec016840f0c325e72235c0bf0202131c0c393f50482573c23587c50dba083c103860d13cb159c38040bf898e573cc899297007a1d4c3a28549017e03e43a687530f8a1f1c37086df27ea11ac0248085005a279406981b5024a64542fc857293cb1f143e382070402049230cc0490f8a1f1c120895b040e049205fc745252e1d4c2a480f9030e5bcc3a686dd0c36279405f44c7a52e061cb79874d0ea61d1436e84c71cf218642a4861b01f2279695985772d7215ca263c6dd0e52552cc898f411cb20404b7985b9030e00f43aa87c70e8a1b743f3861b2b721caccaf93b9051a0abc1d7830b13ca5aec2638b9d1d461abc7504b9d973a2f4479a86af1e6d2f463a6882708562f4441b97c297a3059c7418e3f1e4e3bd41c681092a9a58fa5cecf0b0d5e3c322aac0010aaa2f44a958b9c97a31b743fb87288aab15545e84bd38dba32346434bd18e8a4c743f989e71f0a1b147c745558002573c08087f30f8a165423585690ace181436e8001256604042ca96f30f8a174cae786df097a1fcc3a687530afa54645e885551ace2f4c6ea86531bc92f4e3a68827106a10aa5e8c2072ef12e7673086c11cc527967218e1d1ca2393c725816d2e420e34073947913c92a5e36e8049009a396c7338e631c9a1bec8ef446b93ce399a05fc745252e1d4c2a487f5017e061c07c803d251e1d343aa98af08d518663a292970ea615243a687550dba4cd4bc080bf08d7531c7c4820d067902fe72f86c51cc502f600080bd017e0004b798001173a2a5c3e285d30dba153c380846b1bba00f43a987450dbe12f42a481b50f8a1f1c2a787530c96186409287450a9203e437086df30d600b4b5387c704224cea5cec54f2641265e0b194d292b7162c12049479c6e155c71f461984163a62216c211105102fe36e854f0e023b4c2a985571daa3b6c36f84bd0a3e396471296d710e6222cb7985b90f8a02fc73585d3039253dc10b8e8a817f256c72c8e2501ba00bcb7985b9007a1b84c8981431dae13ac05f8e8b0bca5ce40b4828d0c3209ac3f38ec30e5a0a6c76e40bf8286232471280dd005e02d4370804b25fa587c1368f171d863b747a0842d1d8e3b1414b83172da102f600086dd0dbe02f405f8ed30e0212f428f89471cb2159476c8e251db653340fa8e8b322a1aac76b49478dba1c0405a874d0ea63b542bc95c12b8d25163a987450a9102fe00086df017e3964b7984bd0a3e251471b94cd03a616e408089471d3605e41204947adae21cc445954f29ee3adc0d98e7a928b5bcc72c80b5007a1f1436e8701256615944a381b3128a5c1c2e94947809e1f143e387bf273604ec2e99915273d25162dc87c50e8a06dc0d988190ba6645430d894500f6279c720494593ce3e447208e8529f63a922c5c19532d502fe05a80010e9a1d4c3e286dd0dbe12fc2c580bf0e01162e000858b016a1d4c3a685770dbe12f43aa87c70dc22a5c9f58ed11cf60e0c0da81c327163bb493f8f45081a2e722c5ca97132e02d43a687530f8a1d543e386dd183215dc7bc8e7b1da24a5c28f81b50162070c9c5864b1d6e3d1420687130b16366c651841d17a51c4e6cc8bd1083a32d22c5c03109ee038c020870d0e26162c4a3894502c605bc43d8e9b1ee6529c0e981f11d323dda60cc74d0ea61f1436e87012b2615e4ae085d2932f02d43a687530f8a1b747b887012b2602fe2bc95c1152e174a05ec001187a3cbc05f80bd132e2a5e0df8ed0932f02fc05e8f8509da1d4c262874d016a15dc3aa86dd132e3d7454b8185183203fc60e994d1e0e0d1418d8c1a983b00f49474c199eba3e1405a874d0eaa1b7478d83410632306460d870d18392a5e7ae8e7d00623e142768753098a1d3405a857700821d5479882a102da2a5c78d83411bbe0c64237973327761c3460c4a979e6239f47c2803d0f8e1b7438f8eef075e0e346348c671442652438782a518da4ccc3fc49979cfa1d4c3a680b50aee1f1c36e86e11df2266cca689971e621c7c77783af071a31a24cbc6dd152e00f44cb4ef99f0a010405a8f1b1bbe0a7c77c81850ea61d1436f96f3097a16e42a48d8701f24cfc74e4ef99f0a3cc43d1848919e902f63e286df02025bcc25e851f017a53340e98ef91ecb5a9c2e94ef9817a1b7c25e851f299a074c43ec10102fe090205ece5900823904276887d1c56038414f80bd1df205e40ff95629df35bcc2dc8e591c4206cc70f8d8782c6628205ec0e12de616e472c803d1c4602f471081e92cba21fc44588971df102f67118081053e03842768101008202d4025932f02f24e6c08381131c3e) (ReplayFast.packedGroup 6 0x36664578c8d80025bcc2dc8239017a2224b3592970a3e3234a7b8d991cb237743d28e9d0d8e3a826eec0bd1d721b1c75e4d99818602f471e8e231c421ac410b8e3e991b21c44449499013931b6146800101865bcc14e82911e723beca2e872d009a187ca5c49e5828202f407680eb1e35256e06180010dba30f44f2895b1d6d30f672d95c11cc9256e36e89e52e5e3dda0a0c14100024a5c28f96f30b7202f411c8a271c7a03946368f75187a256c75e4c6d8002030c0a08e3d0e8a4a5c3a985490a3e1b7438089e52b8264542a78e631f1a3a840fa94cc987b02f40008141144e38f407292971e823e3c11c816b0062147cb7985b909da30f473196d710e621c4445950d2c0e53dc1508f0b1d420efc79a4c3d800205047a08a271f1e38f411c96f30b7202f401e80491162589c78595ab1d41289e36480bc944303944add66b28f25aca11cc0010186644c05e86c91d01050600080c3322602f472c8c3d12b606f40008e5901865bcc2dc80bd0472366436386bb1cc63af47c6966b2b82221cc8b887b028108e605e816b12b606f407d80011cb2030cb7985b9322600f43e287c70092021445892d3020e04940be991500ee31b4c8b828d056608e4a9784e909da3e1211cc0bd02d6000406196f30b72012401e808525a6041c097888f11f262bc3708b971cb203b411c8eef071a3cc24adc0fb0dc22e5c0008e59018600f4646895b315e4c943a9874d009e15dc026803f009602f45e8816b0002030cc8987c707621b74c8b8ddd1dde3d2472f8e9d071e0774a698a27099228826eec0012de616e405e86c709d23bcc7508f0b051e361a4adc0bd191a05ac00080c332261b845cb895b2de616e47398135111a223c47c82391b321b1c35d8ef31e6a3e3414c95c11eea011c27488689b3302f40008e590d923dfa6b3c4ed10d108e60008e59017a0164076823907ae3cc265acf3108fa3d22646c0010186644c72c80bd187b3a043638e7c983b1d543a286e11dc264c4ad64bd381ea430a4c6c10b2a5d21de15a94b886b71d343aa86dd0dc20a9c145928f0776040c9f243599c4e57f471642ff80960d6a15bc7db30a105060eb9660818702f400080c31cb256fa061c0c3017a3d040a08f210d863c8a0a0c141017a030c00086df097a3d046cd87c5097e174c09d851f007a1b8417f82b7009600b403c809d10e623d4c748c1d06b208c436e87290fce21dc24395dc90ef08c41ed95dc86b31b74c748f33090e0f6c3f38728856f000406186df097a1f1425f94032baa1d143a9854905fe050405e8f411b36147c36e95db191a4acc15b8e9f1de20b74051887710e2239445798e91e66121c954835903ba07540ef831328ba398475d96591ebd0bfe36e828d0e550ade15b82dd0d863bca15bd5df24ca13ac74941419ace02f2061c0bd000200f43e287c70dba30f472c96f30ba605046cc804b01860adc06d80eb01ca01dc70e8e2b13ca22c415883c91e5a5a4c9c18604856f000401e8c3d1cb21f14b7985d30276366406186df0dc2012c0168079097a147c05e86dd056e01740b98c1d1cc238ecafe83bf13ca02747788f09293e21cc12297d0856f000401e8c3d0f8a5bcc2e9814102763664061804b2772500c05e82b71bba1b7c3708001007a012c0168079097a147c3e296f30ba6396405e874d0eaa1f1c36e939b01ee279403b8cb5051a0bfcbbc86052706540c1e482b106790bfe110898d255a2f4c17f80471ee63a4e3618f74931b1f1c1e495fd17a631b417fc86310e2027471d86b71c7d0ade02580012de604ec72c80bd046200f43e286dd077a0f1c15b939b13ca5a4c30285692706118c17f42b783ce06ec7338e611c3a3944c8d95fb09f200bc3f793708187000461e96f30f8a174c09d86df0dc200f46cc804b005a01e425e851f0282500c72c80bd04621d1436e80b531be2064b0f986d04da5de4061898d196a1c04a71858d00ee3a4c1de83c70ff20adc1b393ad1a753a4eb588de5a92610aa4c6cbd301be01046b396d710e621bc433887b02e630741de83bf1ebe3c240f196648187012c3a6828d1e1e263403b83c70206030a6ccc001187a5bcc3e285d302760504a0186df097a396401e87550dc2366405a8de504da443497e94c29bcb02f436e80012bb64acc65a8c8d2bbe39646b380011cb22f4c05e80df0dbe12f428f803d0e9a1b8403d96d710e621bc433887b051a3c3c4c6804d062600b403b80b90206030c0ee991f07763a4a6ccc001187a5bcc3e285d3027605046cc4ddd83ce321a6ead61f04d9366605e80011cb21b74aed92b3196a359c64380bd01ca00bc36e80012bb64accaef86df097a147c72c803d0dc2012407b802d00ee01e41468d989b3703ac0728e2a9b3332344318871013a359e71d86c31c7932d6ca58f7309f23de2646c17302ca3a7a643ce610d86398a636c047008a3c12634cf031ee9319e3e384112e9626a261ed5bf017930760b981711e652f4e019802f1c4d2636146898d1e1d2f46076962092b700c40198e6c8fdb1d343a98f8901a2088c2b946199f1658a47bc40bf9d8622c47628245020e02140788e6b0f8a1f1c7458125037a54e47668887327102f605e8001017e392402486191cb203dc76c895b17a62f4460e8edd007a1d543a299132b663b243fa871f0fda656c7634c1d9dba1b841348455055a)) (q (ReplayFast.packedGroup 6 0x58dc45e88f307ad050637080bd172e037c00086dd1e8205047338e4b0dce0a6c72d818102b23984487804d1336395c4f287a5077e391c3fc8e51097207643f78d9716e613240ae8dda93cb395c7308e5b046200043e28e450c121794af281df1c862d84ad18224921f037c0a081591cc20a6c72d8001017a3d0473386e1172e392c37386dd1c9a1bec48787f31bf9243e7a087eb1ccd12e67308e670dba1fe472887ef1bf9056606f81410536396c00080bd1e82399c3708b971c961b9c01b80db0dba12e41938e4d0df62b440ac44b98302000406f81410536396c24880bd1e82399c3708b971c9600dc06d804b02fa01dc1528e4d0df6114c490971b2fad114e12280592c79060600080df02820a6c72d8491017a3d0473386e1172e392c373803700b6036c3a687530a9e15f40c0804b08a6599c0be85b900ee12d415289191c9a2494b2d445381be050464341818a9e037c72d80df1c8a000424880bd1e82399c373805b01b61b742298e612bb617942658dd7155a249c37d891b1c9a12d415285bf321e01dc0c08e4288a7037c00080bd00b2036c1938e4d2cb61bec49688cd29a90c9e02681588187015c02d80c2853702f406d804f035e384c2b2829b01be050470985651cca645435b8e60853700dc3e2860702b34c94c8741418282052e2b38e1282831d1405e814b037a206400084a70092568c3e285d70ea65cbc32287a5031600dc04292d3020e22c47a086e1172e037c02b86dd0c1a05642a7829b02820c9c7348e831cda39bc73d86e70df617a46eb41419d423e340f08140864f015c02d80010b8204bc443888d124a247c1938dab1b7a196425c43278002129cbbf965b1dbd0a6e7528ef71d263a147ac8f7903c217a4114c38f29a5056605e8049006e021496981952609052e0248037010a4b4c05e88b11e821b845cb805101b61f1c0a58229260a0354189832f064e0a6c70984532ba20564a8b8ef532ca3ba2229c10700021d4c3e286dd1d123a347478e9b329e0914248953b1946192c22988c682b3000414d86e7010a036c11480d5017a4c14024803725a622c43e287c70dba0bfcae881592fc6545c0d7842b121e3a0c7378a211cf5243e042930501b60354a8b842b0f8e1f14bf180010dce0c4c0e98049006e4b4c08388b10dba243c1c789e51eaa3bfc7a28a219b121bec6f349e580021b9c0248037010a4b4c08388b100ae016c06d82f90166147c4f2892112222334448812f0b823c2c7ba82452a75279600084b9096617042488f74921f015c02c812d110e223444f88bf2c6e098c7558f0d001636240c9429b817a021406d822901aa0cbc982814b1e823a947b195d12a2e65947c842298296012401b808525a6041c05e8f410dc22e5c06d874d0a9e15a42b3829b04523a944ad882f32ca3d8a114c6e1017a2e5c7a08085009200dc96981070296153c2b485670536036c48781db0451243e45880010e9a1d543e386dd1d563aa47448eb72cb609144ad86fb125a20bc2078eb319462334215844d2a7508a637080bd172e3d040428049006e4b4c083814b0a9e15a42b3829b0f8e1f14bf188b100b2036c00084a70e9a243c4ad882f045210ac068831313ca3b7cbbf965b0df65b724f2c66916cd256e10f832f01a1243e00086dd1d1a653c3738dbb1bcd08a60428049006e4b4c2b4823102ae08a2229c001006a1b7412286e710a606446f3429b8f8e1f14bf180bd1162014406d8001006a1d5436e8f0d1dea3afc7518f771f22091414d84910dce1becb2d8b6f1bce249c10f8853081e0644664429b83a60764068832f1ec1052e0a581d303aa0784a6385691d7d052e05e8085009200dc96986e1172e041c14d88b100ae016c06d800108a603542a785690ace052c7868f05092217a4061c0c30299052e0838057029602f402d88991252243c3588f76921f000424884cb2cb617a47a08f909197124426544538dc202f45cb8085009200dc96987c50f8e051c09288b100b20c4c465889b08a6233475596d11d51232e08380570295114e05e832f0626071445886e1172e0164229889a896300342584453921e233446584531dd25b4478048cb9dfe5b44773445388da0fb4229429b817a22c402b805901b63bcc7858ebd048a07540a080d5062608e6465814a8283051c02b805b0002153c2b485671c6a3dd40a684910187226449484ca817b03ac79180eb32c203b478d80bd0ad21ac479340bd81d603b478d80db0b29000600080bd0282030c6cd8e5913c9030e05e823902d605046cc8a271e465c745138001018602f4b7985b9252e147c11c8ddd1c7a288475e803d05363a8402582172c4e3e340f28e62853700045138c1d1f1e0a6c6ee8e3d04725bcc2dc80bd2a620784276895a983b289c00080c3017a5bcc2dc92970a3e08e46ee8e3d14423af43a287530a9236640b581410462552cadb92a90d7a3e34b9782171cc60774750429b818605045138f231bba0a6c636954b1f1d0a6e146829f05420a6c60e8f1092b7377411c800101864a5c28f96f30b7202f44ad8a211c7e570471b495b817a00046ee8c8d112a1d1494b87530a9208e428f96f30b721b744ad8e99021253dc0ee888d2bce21d42ed96d7256638da74cc0c31d323ddcc8a8ea29d33570474d82171d6d3a4e7608e672e5e3e426eec0011cb202f451386d11efd) (q (ReplayFast.packedGroup 6 0x61c3e2854f0ad2183479386230bd216e4b28852b1e45050606180bd01ba036c36e86df1e82050402781af2b82137c0a58e651cce643c0c380db00021d341589325048200ec9318e4b0dce2aec33497f7085505060c38001029e643c158824103a6050402688b1253e3914721961b0b82398a0a0cf410282399c72d86fb1c99053e7a0814f02b2643a0a7c0010dba22c41938e670076053a0acc18704820ac43a687530eaa16541b695f324dd053e56786e71c9505060c396090481030e05e80e701ba004406d8001094e1b747248ec70092052c7a088b1328e643c992803b03522b3a060c52b0b76352a05ec0bd1c6e004471280c3018257041078e1d01c638e409bd5db035d030606181d3017a38dc0278e210022389406d80010dba1b8436f81af0bb604dc70f84df133a153c44d8899118222040a78e1d01c238ac7a08e4102825e74101899b00de00ec7118e291c4e0204b9b80c105ae0c4c1b241419c7e1d340a0414f9c7e0044712874d041a0506cb38e32826f00447128001094e1f143e3813703665f8c5d08e3c826f1b7405e8e370dbe137c0088e250186013c01c8755036604ec23540c3817a38dc0278e210022389402b8001094e1d4c3e286dd0dbe030c01c81b31c7a192c7118ba10ba204ecae092d31c7e138403c862f03da61da061c0bd1c6e06bc3e28001094e02f471b80c31c7e57042ea94911c3e38842ed81090022389402b8001094e1d4c3e3874529ee221c449814d026e388c0db854b1c7a20646a692631c2904de06d81eb03d238cc70e814b0ade38e406b80ef065e38aa061c0bd1c6e004471280db0f8a198c0d796a70c0d02f671080010f8a131424880bd1c3e042409b86630bd218340a08159029e38740fa85570185053e2f480010922015c02d80db2762153c265892f113a053a0acc1410bd2198c00084910f8a1f1c71197e303da030c3338b5e828317a43318001092213140088e250e9a074c06189471c3a08344178673085504de0088e251c7e04dc70e820f028238e40778e2b02b20614c8741598022389406d8240828338fc09b8e1d01b65c5a09bc0bd1c3e00042488e210022389402d80db094e1d4c3e2874501c6038471c8e2b1e82390409b81410bae152c71e81590dce389c22a8841102609046a6819b039d056600085c1096a244444894f682833d047208e1f0f8e06140c395db0e3e38b41d787f91c7631f471341378022389400084a70f8a176c2f28e3b030e175c31140bd9c42036c00084a70ea61d1405e85e91c7e04dc70e80e31c72152c2cb4137802238940bf80db2d7102f605e8e390d8a38f205ec0111c4a00042488e2100ae016c05e8e1d01c238ac7a08e410366388c0878f5b029a225448d990f07a60d6437397d7096a196c71e40bd8022389400084911c42036c0f38e23021e02f4061854f0002129c3a987450a9659f205ec17f2d39004602d80db0002039406f80bd026e580c70e8f4111623904714814b1c6e124437d80111c420504711810f03aa0564267857b2bcd05660a58e370bd25c5c71f41418002052c71b849103ce5cbc70f8e3f03c217a4b61899c8023039409b80bd2c063d0472080df1c3a22c4714814b1c6e1bec0a080492c4e00420a0c0010dba00ec0ac8ace802304dc07280bd01be38744588e292c063d04720814b1c6e1bec02480010eaa1f1c36e8e23002200e40bb81411c62103465183ed1c660cbc10f93831c7e4c9c0ed82ab16de05663738e268283004401c82ff026e039405e80df1c3a22c471496031e8239040a58e370df6000436e88411c4e1b9c0a0821f16de08d469041419c461d343aa87c70dba38cc20781d919462dbc11080c9105e36cc618401181ca04dc71180bd01be38744588e292c063d04720814b1c6e1bec02480db00021b740a088411c4e1b9c0088acf12b64b4c71981d902ae2dba008c13701ca02f406f8e1d116238a471382450002580c7a08e410dce387c085814b1c6e1bec248805100b600d436e807902b238cc0ec801110ae2dbc49788a30442596c26781930cf238fa0acc0011e82390471386e71c3e1f1c197821f27060ef471f8e2d075e076c1c68b18828308c40e34137817a03b402b80db0002129c3aa87c70dba1b8401b8b9702822f44ba08eef009202144588f4925a63c1c08381590dce3e1414d84b91d72103409b82ff12b606041d88e7d1eba223c1c7846d07da076447c8b132c860884798950f1ef912e63708b971dde000425387530e8a568c73e961905ae150c059413781da050405e80010dc22e5c77781590dce3e141598bd1009200dc04292d301b61f143e381370249101e1598085006e1f1436e86df065e03443f6822309c24a1c0c18606853703b40a080010dc202f45cb8eef17a222c47838245009200dc04292d3020e129cba0805700b2036c45d88bf111a0604a9c8e9c83033d2401b84b882b303b437080bd172e05047778bd111623c1c1228049006e021496981070002129cba08f4900ae1d543e38159080e060445d88bf111a0a6c74e84b985fe64e473e429b80ae016406d95388303091402c80db2c6e098416b8425083202cc9ae8ccc82b302f40ac82b102822f440248037010a4b4c06d87c50f8e0cbc4ad9659253e04920acc14101da02f45e888b11e0e000425397411e921b845cb8eef00ae01647988cb50712) (ReplayFast.packedGroup 6 0x1f644b2896326aa252c98793e90b8528e664892bd2fd928d641d8a3488d71db42354a35906e2992513c50725825fb250cc58923150fa629491d687ab01bc03683e9007200f451e8a3514320f5451c4a238cae1f543b792b9131528862ab94cc93cb188c3fb49d58fb2570a110c221106e088441d8a649337541c92482890fe20f341e484612a89256e0218d8692b31dd401b803d0a1e152a4a3c4af04ba467a487c043276922fe0368039007a1764ab285d69177169c01c803d0bad17562ea854a91671b5499c48b1a61a1cfcbe7463b8ede18ea420c1f103d2431a3f6d01703da3f9a3d2c5272dad1c7e3e485d68cff442c80690bc84432694110457b831a0d96acd8638844319fc2bd822113ea0d949e48a4286cb0fac56c8a3105ae2bbc53b836508e65da233fcaf910862bba303c779061515ee9b1857a8bab142c2ca457b934a155657b884d14ed0f561ea908a89bf3f5491744b989924afa236c771262111ae36a896711a24e5a22ac7d9274910a626f860c880f541c14487f1079d0d9656c8aef252a29da1accaef0e1a2b8a193d44d0832615214dc3752f6908d62579258846310dc114422188720882114c3753039088616187772c2506be02680490eb61d3c1a241a7834e1a0c3458a94834f274433f89d483030aa4381872a82ff521ca6b964482b307bcb16414f828230442208bfe8283113c2248bf6827307240e58305016504de0ea816529bd030695a85cb0f9502f63b59588801f004400084a70f8a1f1c370800f017a3a2c0df81b503863a8473485d7024a3a5c2e080c31c8a03840608e911d4a2e5c746927f0dce582a060c0bd01c23d0474840bd801e004406d8001094e1d4c3aa87c70e8a1b8405e81bf037207147538ed910323b3420680c1172e04dc76a854301c614947248eb5196235c41f681a9080e3b3a09bc011001e02f40df86e101822e5c0dc8ea7038a3b343a288191db200042538f41035204dc7249959010204e44068ea732b21b743708b751bfe08944cd99468273004402b81af1c2615942ed94dd1db504de3708b970002129c0df8f4103521f1c0dc8755038a1034766874510321b7445880c30296651c09c8ca3190a106c6ff40c1801e02f40dc8011037e07143e287530c963b1c0708e49018604ec09c80c12bfa575476485551db903063a288191db21d541848ec3326e2f6205ec00f006e004402b805b0002129c3e280bd036a06f47358ed90bae04242e0812f110e24940608ec701c203bc7248ed50092052cb97858b1da63b6ca6384910bd210a2060c0111d9a39ac0078001094e1f1c3708b971d860ec409b40bd801e00443e287c7024a030c05e8ea732b2004473580011db202fe2e0961a817b1f143e38125017a003c01b805701b6000425387530dc2061c0e1938b0bae192c05f80e10c46176c0608b971e820c9c93f81411d023af47a88ef303d208a20a0c001094e1f142eb86dd1b8a353428f853525a6013c9b4804f000204242e0932b14463d141c78eec818300047568f231ce2043c0f485c129c102fe3e287530c96000425385d72716061c06180571c86398c72381090b823534311851f0bb64cacb188c3c817b003c01b8001094e1d4c3e287550f8e1b8436f85d5017a2e5c05f8141024a053c0e1938b24fe192c20680c11cc2390c7318e551c9616fc1c78a23187e31c463b802d083a196405380a9178d03063e3800f017a02fc0a0814f03861f143708b9724fe4e2c00084a70baa038c0ac8f4101823e2c73f8ef11e9a3e1c373838f2bb105663e287530c96000425387450a8635347bf40c18dc2003c5cb87c50002129c2ea95db035e3d040608e811cda57dc74285bb1b49030600084a70b7e03047bc8f451dda5dfcb0540c182121794060414f8022015c0008ed71cd6392475385bf0212038ccac812f1daa221caed81af1126591c76941418dc22e5c3e28001094e175400887c7036a06f476b8e6b1d863b341d885bf026f0e3c6398f41035102fe370800f172e004402b80590f8a1f1c0618125036a02fa05ec7c50002129c2ea800f00221f1c3a280bd1d8e3b5c73580e101de04247248ed50296030caed8ed3024a17940de8819018102f600787530f8a1f1c0da938b0c96049406180bd028239842f281368283176c0708f21035e179478c40bd828204dc07180e11e36576c05e41379c9e396c09b8dde82831f1400084a70baa131430480bd01c2390c08480c11cc1030e01b86e10dbe22ca060c05b000216fc4ac883f1b5102f63e28001094e1754c838f231b52194c6d1400f8002129c3e280bd01ce030c0a095db035e003c78c8e911e4217942e88001094e1d4c3a2854b01823c8a007d90f018602f406e801101b6000425387530f8a1d543a2800f009a64ac4588e491c8a398493e85d103a6053c72180392bfa070470881a71c960c3c72a854b1cc6206463382e117b9053e2df961a801f643c0a08f410186576c0d7801100ae016c02c80db0002053c0ac8ed71d8a651c76984910bca133cb62892d001e58f20accf410f8e1d140c2927d0fe64bec1e8975b08ca34ea0a7d90f017a037400880db0f8e3a2c0a78e448187030c0a0c0bd01d2039c78d80dd1cbe22c40088ed501b61f1c0a0814fb2820f420a0c0bd01d2039cc878f1a8187036c2ca8001028202f407380dd1c9e052c78c8e910186)))) (q (q (ReplayFast.packedGroup 6 0x5c52543c5af290529de3c08c1e94e30374c594a5b87025f9a529c68f320128be3ea983c850b0b2c1424a2d86e66222514c7db26d528763ed95ec93e31d24c1149dd8ea65d4a110c0352ced04b60269622801b004c1599332800f042409640038a4e001c439809d0006003411049b18e064e82265c1f502c604242f484cb2bf126ae1e883c9023e5dea0d6d2591a45069e00981ad2605007e024804f034e15d433189df14b6007c35285150aee5cac3a88795150e2774507925d08a226ac4e1925f10662bac40c89b12eb610e451d8a2d2ace27c24eec83714b5007e52d8049009e069c4ef801f10664c744ee401f94e2069c52d8049009e277c00f8a1d24c6012402789df145e2a3c5144a2fa4c6006c00c81b124c628bc514c833158d007e5388a77003e19443278a7c803f29c453b81a724c6296c024804f13be006c00c801f036228a4517c06700ca006cbad8819048205144fc81c8803f069c5388a7714b6012402789df00ce01945478a2f0482007a517c8331515007e00f84c10092013c4ef8065003228bc059842f103228a2517ca2f0092013c4ef85750cc6294c8bb85271f6d294e033801b046e294c0e881452eb628a64198a2894a710442198a53144629ca547c433103128762d28a1d151d2a4e0eb8ff6951f20cc41a931d15e929c65388a7794ee296a543c83713b129de2d28a1d106e20d45f54a71834e013c024850b13be150c00f84be94cb2994329864f15492996551865d158d297e2d2861b0ba5296e5798a170092013c0d389df2639285e4218afc93f3019400c84390165277e3a187490aed069e032806914b6277c54f81a71526160452f8afd15e64c743bb836f009a01243a1874b0eee0cfc4fc8a1706965e6a52fca5b3221069e52d81a70a1e5bd452f991115f9297e3ba935d037a5fa252dc837148f20ec5344a438cb612bc9154a3d83c607cc8604a2f8092012c8b7904103ba43da514c83715d52876027804b0c3618224e8d04503ba43f235fc04f009245e480b855322e515c635f9178834f019c03282410d4e28a40d38a1d0ae2274250ec0490096287491e86d1211d28a65658a9f0cce15c62b88a1d8d921b148bc4571809e012491b4301931655d4987424585da0c042b6417f848a05fa2b6c5710ada1d7250cd59d048128460bd963b29d5283600994d125c9282e1ba941c94130b7c40e49298ce6199c5b6488180265ab20a6c1d50299132e4408929017600342654a078922139c25a4a05855a0e9cac195289403159c06949fd87c60f224bfc5a526ad17b626485ec8dfb1bf44bf855887970f3ca2283ca93f700c40178f9a93df0c6418b91b693d740a481083152075276e3b382b906960b8a4e9cdbf06e6274c4e68d0693a710646df825d0eda1c2c68389d311da2354abd8dcc93a7341c1b98dbf0fb64db41c8937b1b9d11ce23983da939b1f6c20c82bb064e4dac237984892b303dca7e40ab8ef20b24055830a917f05a40a640cd859e033404b48bb860e0c34125826a907f004c03b932505661fd23e6c01302065c3c99287f48aab07040dd822487ab004c025934e86d31f5432b92b92f1d0d660128511046312fc2a542298026050c1d695610f924bfa110c0350a4e13bc9ea406f8e861d44187403da0120c6c89d4013807a2994421801280db210c41f8bea80d7078c0f990b88027004c538803d908e004c4278ae680770e34899403988b24d6201bc43d263d0056ab3825d32a9004e0098231002a2872009c06b002620643ba8597044201bc3bb8369002a00ec5008a5f14ca27ac523825d0696286200ac22100d601bc1b68013044200ec00a8a0d00725ba411480368073213c5694037909e28a200ac013006e00ec183884f13dd004e21b88bb117e10cc45d8411007a01b40358039002a004c31483d50aaa0d6498e87430eea5fdc12081b102710d6698e803d0e861dd441488270f9a10f4232866306b11556400803d12b25b9cc07931d0e861ddc41385550cc6273451e92f1109229924e6c22114b628421acc359145e276c5598ac3150e1eb61b9818d0b3e19441b2435994860d644268a4686b30af42818651139a623c1ac89050f5a4a824e6c7bb06e6496c0c689cc86b3623c48393ab0f6e140c1ac8651261a274a3e6c221141628444fd89fd140e282450286d50f9a0dcc1ac4a5b909a2802521c84d14b528f656b8a9b13b62a1c3c880b7256d28c68ad848d238922ee219803d1176279623289f4917700f4401806d00d60054009824114621b743c9931f263a5f543a481b131e65bbc45d969113c928d61e09282946301b40358241002a004c51881b12fa928c601e806d00de22ecc0f86232781285639587f493eb20a44f0c743263926563ed94348aab088415e82bb13c10d663ef93d2807b28d42aa8a35007a6114518403d946a29dc51a8359155222ec5649347151e00f401c963315724ebc4b4931312ca235456c8221142a592cbb38a43086227d21acca3515b2088450a803b06b22b244ac8a8f0cb64d8c5188a77132a290c21889f5325209741a4918c932b28d456c93631462088450a8a7710c2204c4fa4359946a0d649a38a8e86b3167451a864f15b21f643b584af0a0628f49d583590e164e94359957286b328d4327850315b228f44ca8ab914722a742ce87d9289e1fcc3078359274928f6257859d0c9e) (q (ReplayFast.packedGroup 6 0x213c6c14e938b3e4f149914e91831a257c936940124a13a3e36e94f4910306140808880899703742654e8d83124a8cb7143418ea61d342bb41578042055c0684093811a024c1a0413182da0e340984e8b81e6083cb1c856f2f0d3a26124832d009a4a6c17b8b192cf53a0e08d977a9cfb0424b384e7b823a5602420c1d7108139c67fe910903ba42b26edc6d506e620043f297971bb539be12e939726ce50ba736d19b23ee0e3484c4e698dae1f94308859b1ccf13244d08951257d39960a3911103aa07748024e61a02244fc18b9148931b436c87c90f320b603ac02384e7131935ce6be8c17179e31949ca8d72902320443a496aa9cbf03d403b4e5b9cb63e8c07390829cb703a40778f9e9cb3187cb4b4e5784ba12bc8ce4e518cd60634bfe94389c9f013415480769b6717d41e6424d849a09b200ac3730832005260dcc91095e36ca3bfc7850f061dfc60d4c8b8fb21f746454e4d8fb21baa4bac99512ea4962725c2e11c931b9c5dd4e47a8ca32b62c485871959391672287a70f4644ba722d1170f42447a721c7a323c9390663c8bdf13a632fa71dc74b0e864ca271bc035006600bc7dd4e359c6a484c35e915c9c6b1ae436891609c671db49df4e29853223f2711c6750ce2363a5a6c6770ce619bc5a64b4f8ce619a433b8b4e9c4301d43114407879e101cbb24e1f8a32146c0164e1d84a61d7270acb9707612fa62cf863e97772eec5f44e1387c21fd2708c1b710292eee4278bba9bfb062cb554de386e6104c1f74ddf8f96174425380009bbb0dcc4e64ddb8e1a51326ebcbef0b122f3a6e7c59d0a0612bca1798c91b9e25dc35989390a59373e2579393285d285698f8a149b8b0abc15a83ae9b7f0dcc459479585121e526dec23d2fd601da6d2c2db08f60e245cc449d893a12fa6ccc2b1055a0c1a664c6d70992493a43cd6b50a4e21e25a8cb89178a02dc5814aed95da0d4c1a58c0095db33941a48c1494bb2974334981495bf0c049f4931684730dd41d540b9806205ac075885a80170a44a8e887f017200240058238952b060c2e7862294eb082cbbc4a6f84224c6a3cac7950e12135c0678461068a0b3c1658c87005a055ca374a6b889a521252ed493107620dc482931d102a1ddc5de8a5d2ace61d252ec4331949296641d8d0294ab31045d6944d19951eee3dd83f0949f20dc6524a4b8f0e63d2522d7b72f5928ce0a18a5e91af198c46b93ed0cc6235c333866b25b6612c5a848d78cd2235c69888d70cd2213c7064a2585465f0246bc8d70cd2199c67d884f1b3d235e33486650cc6235c4f44a1ba4d25a7a4f6c08b016527a668a89cb909e378a46bc7952f9a4b8426d944f050e0aa446b8bd10a2e4fc42be80f700ee4e1439848d7a89e4b84154828709b61e54be68cc90c0a61cc0ad817d16be36642be46ed952a275c13a45318ffe627a297c04901e22e720cfc9ed14d6067c52a852f139627b401a80010a6229bc329865f0cba29645228a4f0b5a269c287861b2d5617440d184bb190d14c652e8a63005e00cc01a87610dda25dc4bc893911ae4c7440a87770eea10444f48a4505ca162439f8530833f2974297819f0dda298a0cfca4b148a272c01a800112f223bc9a38a6f0fa6194c32e8a59149e4bdc2d3955b033e068c5198a2514362e5c4d34a4b8ca2196c52c8a4f0b4e298c3869903149620dcc628a748a5f297456f8a4514c61bb4ab8852e95bf2b7c9a38a6e8a5f00bc01a852e95bf210c5314adb8ed2369457646ed8ec21bb2566c1172f25239e4b588e6944b00cc018841b30a51bb601980350e1a1bb2297c5890a5d27b656d8adf102a2b6c56f89ed086e28924f6c9ed0fb62b324f6c41115b62b7c019803113da0e541b98433194527b64769355159a2b6c56f803524b210e44f64dbbb09e49626d9d57124b136a61ca937705c936969a88da495b7210c56d4da5806600d43e986ee9b4703ac23a8136903b039c148934310390d6e3f284c90f1219e4283859f259e1562009c01306b5366e00992fc8b17004c2c542ff80260bfa6ccc013264d365e00996f69b13004cc934d8780264ee26b8c0132fbd08f6009823c9a97004cc784d3b80264b5a664c0132fb132d60099754991b004c9834c8780265342642c013249531f6009979098db004c87546478026191a633c013265d30fe00996f8987b004cb824c3180264c9260fc0132b313076009970e9823004cad94bff8026557a5eec01329352f46009939c972f004c97f4b6d80264e625b3c013273d2d86009939a87cb004c1f24b5f80264b8a58cc01325a920b6009882c95fb004c9694af980264a3a57bc013250d00b6009802c80ef004c03b43e995ee0fa48f1852723b10fa629583e895ef3f0c7df85251f792bd603382408a3b0a4414e91b2812b025428e4aef8f8a61ec0004aed8fa64c02573c79b0f260a2a571c013262914f629e84c29433061450c4137821e04da56cc41b31f12b5e22598ee95a7112cc7142d98e720b62567c5db316d2b2e327945088a31f549ba42b78eda0ada0a0c45102810c9e15d8326959310645764ac38fae6422263c57f098d1dc63b88eea9577012cc6f4ab981e66502559c6e129452aa614798e0953f1f64c6c49838f12260a50ec41914392a763b59794953755b49f7400782c6001a500c0f71401232e27388ca819b145c0664a9581be) (ReplayFast.packedGroup 6 0x7740f190f0803b051c1a3814303b2061408098451d52073c00e8af90b2e49f41018205032e065441885a511be01a41568e1491bf2bdc46f4831820216540e783470b2e49f410182052c9a061457c981704024fd41f38af72e464bac418401d82863aa40e78101030a5574a0185d90f9216ac2d2859707622be42ca853b055a59bcb4280770092007413492ed061a06c4102972290632e4c4188b9494db298438a8a6c9d5304040a18ea90b2e56ec05885d70f920ec4a6082ad003a5b02754c1431d513b5eb4296e083b3051c0a181d101fa3b5c0c481d90b2e1f2405883b129820ab400e80769daf050c0e88ea9a80617642d499189d0f1b843e38269075d359e0238d669d0b03840738f969463050c57788050246169c4d381a3318a163c2ca8065172d278e279895a915f03dc2cb43d7b00e204cba24229a8561f24a0181870286175c08095bb0482165c0e78205032e08a4b4689e2843f0dec0a185d715de14ecb868b96828f1e8c0a341d982860744add85d6828f0d1c0a381d922b603ac51885b90286424c0b58387026a2224457823b043e439c0f081d503ba482c89090312e5e48243639202843f074c79d8f39043e44840ed920b2cfe1b3c903421f9e763ce49048a0b0d86595c90341d9891207640b3829d028e050c1c385b9043e3aa4839421f853a3b2436490a683b3122414e83870b723b5c0a38143070e3a14743905d20e603ac0b883d720f63ba483181d92136087c505811d02be05f436790a483b305c40ec96429dd3050c77443d78286051c839817101d6417414e83871dd6418c1e383d72136076647a81d92cc53bbe07e85969dd7050c839905d1dd3429c36186b1214a085c854421f81d6074c10f8fe3062e654a76fc3752855051e0a3814306ea0ebca158249054610d41344ed18f4e3f4a767d6c128050f2608081430f923d920a3c3c9028e0dd41e64ea99d9e53da1e4c1431d5241747438e8506ea3b441e44edb8f4e428276bc16d026a3b3e44788f910920f72754c3471d520e1c2dc8ecf1dae12247644ed79e723cec8fc90e71da308245058e7a9d9f10f4a844ec982da54fc09a4b9f973e21ca762c0430062256c42d85b91126188c2ed899c9d832674a4494f69d6f201440186611006524a6c9c66b1b2524a64948b56910b154cb30888511953ad61d087ca9d67011402090069d533aa4759829f052246d2759cea923560a548e24ea985260a8414e91b09c233ebc1498fb29a8f01ec43c4bc78eba190cbd241ab906e06aa5cfc2a12fa52a6e5f585890b0e351a420c50321212076857910b03ba3ffa0f7c81d03de07640f58fe6903b19fc0eb81d51fd9002e18b800a8fdb5d743fa45fd8bfa21043f645fd9ff642ac0fa911289bf4d1c05140b5841a523a051c5fd0fee3adc75a80b50146200c98e87430e8a20a455c8bc7076a1f2c54d89a509be1b1481445fd9c222e7c40e80a30afe200c98e88150e861d143a4874b104e10b40e18ebb00ca03cc4ef80971d4a17f205ac0a30afe200c05a8eb3103a384498e87430e8a1d244ef8827105210b475d8ea52d6e4a8c75480731d7f1fd475cc3c12a853ace40187f7263a1d143f9874310520ef4216874b0e923ae475b8eb51d7e02d40518e111d76025c03283b52eba1f2c54d89a507765dd47598bd1094213742a784df0d96437488c8fc12d9a47a226fc57f15da1b1436584de9d7f02d45e3881d014615fc98e881313be3ab67568bd50b022f2a5e3c7f313ea028c3fb98e90e16200cb48859910262eec5e38ead1796196c36584549d7749f412081870fed3ab6427858917612f1e05187f70fe663a4401931d0e8620a41da87cb15364c743bb8ead0bb22f1c2c48bda9d4b5aacc5e4e8b99ca160467a4e37b172026a57fc16d2a5d17f6b5b92a30be2129464340a38bfa20740c38803263a20543a187450e921ddc4138829085a59fc53782411c2201cc08080f31d5a61144ef826f173e028c95196b72d561a8a051c187048203cc08080db03861f241da85d72d6e176c71b80a3211a427c83c909d21063e8c24482dd0a562ec2051ce8b0146478c8d18fcf22564114900838d05ba07a457f4e8ba3f6475c893903f233a12240f4838d1629028e2e094f7110e22344498875133a3a2c88a8fad222e0b7429580a29d1707a4813901b11c23e6271bd0f921ca416c8798fa9216643f40b6852b2c912e7e98e8743104e20a43a288031d4a0ed4746481db10e013c0c3931d102a1d0c3a4874b0eee209c21685f70386384412096b71d16025c0398ead308a175c2d4882d04de5dd427045fd90061fdc3f98185056a3ad475b8b9f15ee036c08080f331d23ae40c093cd310e4fb498f83bd076a1f2c2fe84a109ba153c7088ead103a43ec36090fc903b3aec0b1881d1d7e44aa40ec0431c6e0d0c81f9027203e406c7cc904305ba13c440e4ebf8d8244a275dd09f213a3e8c7f090610a56553a75cd31d102a1ddc1d1956e9d6f070c40a4b9f9d661fdc98e8743173d3ad63fb87f3056a03fc98e877706dd3ace3fb87f3056a4c743a195429d5b070440a4eab83d2586a265c557099510b621688269d5349d4753c3b525453a963fb81871c224c743a187490eea621c261882710525aac9c6821104821a8c08080f313bd39463278e509d471944a114e9f897600b274ec789248d3a6e3cd88289d33))) (q (ReplayFast.packedGroup 6 0xd9c61f8f970f920dec0db95110b2e03345cb490b9d9e05641bc814315de00742dc8f65039e2e3c3e187c91216500c78685d69f2f0aac15883b29e1b1f240e7828d00ea01cc03483870482074c1028197187a1264306862707ce0ecc1558f0d1f2e288684190850a5228827cbcf931ace522c7f54d67911a00bc06e8f851acd3e4ea7b813502da434a7c2c887111a21ec43a969f0b065b5a7c1c3e70ff13c367868f9e9efb409c3d0902c9acf436c0b18d669ee71e84b6c91ec9e773f1c3d08fbe9e1b3e547e38fbf1f4e038c79d4ea99d5208a2767c15901f2070c0a183d71ee6601c78680b3076200643e48ece9ee705641eb80f906f23dac7b6c7f303553dae0c382410baa08f21ebc15901f2070c1bc8143171e1f242eb83d71ebd3c8679080e501da3efa790cfb101d245225c4cb89201203747d84159828605640e884371ec63c827b4cf691eda3daa7b7c5890b0e2d0279bcf3720213db607480e31f253dae7da80dd20213da607280ed01be3e627b3d1c108e2473a7b2c4371ec70de47af415986f23c840ac8f61886e3d7e0d583e70fe93d7686087a121913d6e80887a120310566039806902862e3c0ac8b6c9acf479c6b391dc9e23213c7884f219e42050c0e88f4d886e06ac1bc8e129e7713dc4ad4f39a18207d48bc4b9f808200c47d290c9218a42ecb6c816d173d3cde51e91649e675b6427b804302ce0a849a14f3183ba07848154f2fa0da1e848394f2da08a1ac48234f2782e2059482c4f21803a3964c2298ab1e02062479080fd0cc13c862ea8077015e3c66421884f19d216248f18f078d924522780c379308a1fd40d54eff9dfe47ac35d91e29dff1b1c35891e49dbf012407880769daf52aca5290269d0b45243d0914e9cb742243d090829cb30de46b8c7f30f2d30fe15582b1075d2e3e0a18f0128552e2e80490b903ea45325c4c0e501be3e52510d0871f3e3f7c510908086f3050c3cb8379086a51a21bcc79707c20de2576c51f2dad0de60a1837906ea3712518ccf919d2344cc818d2e93db1f4cc52437986f210dc3cb89ed1c2a0dd45184a51909e32a2518ca15100a187c0a18a5f15de1f2c1d785ab2536554c1e64a09934a38524f6c7f70f2d0de60a183b328560de41c14797b08a06aa045d8d10f26022c01641ab9086213c783401d83560f8400e449b94a20d4c1a68b8e879303f476b401d803a5dac0d5d845003a050c0d587c9075e50ac6e2843514120f2460183471e423aec0798e150f364a6ca73833e879306ac3e4942b086a61146018eff1412187c0d587c9285610d400e81431b8a0ebc2d385ab315261141a38f2d093607241e4866180ee17564278660893706c401183828793019405280f1105a092c124833f0f2e5d7210fc5d50b2d022e045970d039106aec228edf086a300c77f81ab271a050c76f821f0bae2bbc0db81c3308a385440296fb275a1f2c75d83c900ca03cc24d80cd187e617c61e449b9d4a1a8c24d8d708a3b1d1c3ab8548843f3b7c21a9845043e300a1cec353069a2e2a1abcaed17120d345d8421f83563cc49d6879b1dbe050c00e8eff0c3e61147978f27073a1f1c7968435068e175c10f877b06ae0724add89ed296a126424d972b1d490d5e77f879b10524eb42dc8387028661143f38f2f271a396421a98a9037a2f1cbd2824f066a28c43d3851d1cb60d4c1ab84891e2d396e3d38f111cb62f141ee91931f920b7478b4bc5a0da416c0ee8fe0859f16242c38bc4843f0dec0a18f191d0a072400c82cf011a087c19f81051c9d3cc6c228e149e5f201470a41ab86ea0074c22814303553cb6c228f209e4f3714bb1872a83573714397928303553a167428b969e435bec70a49ed93da022c0328c3c9e330564742c0691e121caa72dc34700b2396c1ee8e849e2f42347e4902f11be4392788c84316793c263cb97cc9e0f212469c4eff8fee2822601c843172528260a1801d2eb20dd41d743dd82da5a0c1ee498d9fb6417c0ee9054921b0384808490992b64304859816b1319109e2138bb10b062eca213c34b15da160c601415986f61f240548b96828f1cbcc688076803b0d1c0a185b9028e00744848e4502b21e8c1c38ed11db6039c0858133111a21d4b078a0905ba3bfc1d187a7242905663d18f070386007448483471c8a051c0a183870b723b6c0858133110e223c43d890d02b21e9c91f9215220220342418f09084d05663d383870b72050c00e8edb12120d1c722810b0266223c4868f07038648fc90a880d0906109c1aa81589e1b601c40980b3004609a2784c0f9030a0b6c8d282ad15f2594c8dd80492cbe41220acc04b003a3c1c0e19215070e16e40a190a1121244bc0858133110e21ec0a3818506960b6c8d282ad077a3b3c91185ab0b4a05640af820720912426783801d028606dc0da87a31211242e50588e292130e1c2dc8ed11db61e9c0739215247e203424182df084e2424485888b10ea53b40994f07803a45ec3d187a70d9248fa741ce831d6e282a782d0031e0707748594f01855a0ec277fc7a723493bee10d8cce8cc3210c539401d803a10dc21a94930cc2210c4d28b929df301047f84e4985ba392277bc0e101ce3e4a12ac25510593bc69f084dd1dd712842eb40d5aa2e0352774cbbb06a60d2c6054e15a926198246fc07b1c6d20c60f281dd220d02eeca880ba83b3) (q (ReplayFast.packedGroup 6 0x323c641835b18fd3eb66008c0f181243546054fab82e24bca7d3d193211a0e3c8f84fa1808e0114020901c9ec7008c7b14f95806200d40178fa09d5309aca798ea89f273e547c94fa59e023e8e0ef81dd20713e7e8aa8299226d3be60238ef89713036cb8b8b889e4317dca90928886f30de482b816720d135de6bb916b22e245b48bb8fb522aa4304248852b053a059c9ea40039e4245048998fb12172451c8b58299000535de023804321f131762c38c5c83b3076482840758e625c6403a934c9a5b34b46bb8d249f3b49143134f9b8d3a1a3c0d8488d8b965a4243ac87511192e5e8e4918b172e470222ec80508ba0d9c21781cd2c3e3ca27cbd4f72e42432a7cac0eb1e413e4e79080ef01ce3ed27c2c031006600bc7ce4f83804a5e9a7bec34d084d34ce1f491491f62453469990089edb10cc40c81d1039a1d142e58f2988061f2a585cb0b06962c0251aca352f313c5678a81d503b6441a78ad0b703c244c2770c001060e38ac78a8f291c963b825bcc5870b12336a5b9d0191eda43225b7cb7916e61c545b74f73a202077c9114f6d83e645a27b5c1d920913d96836916d22ee443c8b883792c9107beb0a869f1f11007600e81ee96f31c645bc4f63804e06c27b0cf391e5a07747afc1e521fd3ce679c90109ebb01cc1374f5b8b56169cc164f4da12e586c8764b6b8ca2197c5b540bb810202ea092c12515f901c603886269a5b1c6469640d581e2021406a94c69daf3b5c0ea81db21fd28860218a209e6740040ee90b0890344fc8aa910f02fe44da23ec47d23e212048e04f2f84a200b223dd14b0d5a4532152d14922aa11ec8ae4089b1560d9cbd182a50f3602241a24ed7a25a07848594b0f80862c3a33fc0eb1dad07be33f81ef1ff607cc8554f2793522e9c62c490d921a3b5a78fd0ad03b64382786c16b1e4d3c060b2933704753b3e860961b20d92436077890c9d073e9c86f90d92e3e3faa0acce8302b1278e83391472172278c8a74eb3849a09b4754c6e10f953a0e27784f723b5397e2c48b449c230b6c5dd43dd85320e341ee447d88fa121c8e4498d900a5d0c15582e1131a172c0e882f3039136f623183ce9ae331443868c52973f0bac07d895b0f360d8476f846306892e5e23e8389135231625c7c0330dce13ccade449fb10e126424f4b81900a1d7419283ce961f011c02290ce944301140208fe893f722f4131498dac1a0aacc13826a92b701341528076911b223483789fb1fba415c7cd90691e6641ca446c0e301da3f72179c2ab05e6099c1b3843b2b1e0b2c3cd83fd068921d62bf8f6912b653dc4468875131a2e5c8ab8fb32db2402a4c6d18320325b647dc495b8afe3da45cf8fe6923f452488b81d521b5222e36791e0903b621caa1412d825a26323cbc95b0f2e01047f3479780625802258c7f703550fb6046821903610f5e0f490e28733447c8e683ed23a908a64218398826b3da44fd8eb3026a415c836906920d641940b384ef05262c3a09ac379026a22341eb8229227e45541498ec887af42fc8a9913d02120a4caa04229923e21d427796cf045238421bcc16d02d6058c85d42f589de12d2173c88b2105000e0b38002826704cc7978f5b00f638dc7ae42e18092397a114c52709625ad20acd1e709e6475a099cfb50f423ee2096c12d03ae07547ec412da0ae07a47ee401d83de20740f181df1fc9001e1bc8133086a28840038159045236643cb4007944204cc21a8143000e500c2ec8d710f9216a45c783b12856061400e97b9097900760a18435039e4c6c17382031b7a04b4a8984bc800f28840c38379026610d40a18aef003a0bd472d83d7039e3cec170824101b603cc7808e83000d0b8600e837905ea0f5c79d8143026610d40e78e5b14422bbc10081ff1ace0b821ebcb81144204cc40980f91ed50bd65c08a21030e04cc21a8813028603fc1b6931b05ea073c10295171c290bd621a814301620bd41eb4e59abe6545a510c133086a050c0e88a211ae302c40a198a328052e0609988131ec52886099843502860744056837910263d7c78081890cc10f5e1d883b30f9206242eb971100ed05660e18ea882670de46b88159026603cc024818700ee0f5c0ac8187026603cc1bc8143048208047b081ce9117522c86d439990922e02099c15902660e643cbc79702020de42cb98071ed91e5e08081870b2e01dcc0385d4873339640ac81431d9e3d340e7839911c6297c3cb4399803a056409998bb02860de47678f4d039e3cec6b3818715de0e1c2dc839903a608fc1028af71442001c4454d6781ba03a4813488b9f26222c4438feb11265872445cf931f0a359c8f382a123810e660a1801d06f20564767813331763d3479d818715de090406d8e5b05c33c04003cf7d070e16e403d888b21b647240038e37111a0b8443a918b2dae0e641f48f1f29fd222e7b98873111653dc61fc7a121c52e5e27b82a112b5242e0f490da82673b3c0ac814300d201cc03a890b0266073c5c787c906f609042cb8197172d04ce0ac81b7086e3b3c4858c3f00e60de400e81430b72165ca88851f02663e0c0d541338a9e01d4039824103a60e1c78694cd1ffa3f7c814810b00fa04cc443889f032618bc815869f1c293c360e983871f563e547cf8fc3021602040998887113e064c3178fc504161a6c10892a50c4d30fe03980690286) (ReplayFast.packedGroup 6 0x3f8c0f781c8859f304c6568c5d1a863df456482ce9fc73f4c0518465044a3f660be86229fa7028cb5b4fbf8f4247b2121d1e30f4648fa051c24301463c1e4d283669ce32dac6e187a71e09370e0eb81d50f4e3fca5b5c7a70af52d0e73884818902075c0ea8fea8ad72dac5a486531685120680481e92171028e2408243014652d405dd6a90391028e240856b301e610412188051b864074c0798410a9e028c0e48eef1e0e2a4c7df87a7213e45dc8959045109e05ac33f80ba9f7f478c368914a9e0f603c78389a506af126c32883569e0f072477786c51e0d028e00388050146070cb53843b02024b7c1fc94ff1f7e300c7e0cfc321be446c81483e92a9d3efe36290511f7e242c1f494cd204d3ef607a883e9f770974c9d4ea5a1be47fc88d4dc38f8e1f1480385971dde517403287f5077a2d9a618c3e120dd2c2e4278b0a908b01946a5457ba18240440f4910e85f30fe421d42438902187c12182f92636072228bc517200e116c02480f51861144e0ea910085e3167c2bd4243890215ac1218799087210bc003861f100a2bbc7dd81c9203a029c18282f10eba144c2ea827587ca321c3fa8e4f0799090ec0798410f3210e4217800705ae16e440281c32d4e370c03280db020203cc80e88451d4a3f8c75587cb1f7a16a42d587f1077639149d196db052215dc5af824306be0d3413a88c710e2583c3d18fd286bf210c7f3835e908b4074c0798410f32201475294ff1f7a1fc48308e450f4e0fa4422835e9f7b1fd41e692ad1fbe06042bb4ea580e61c7c1da83c1103a1fd22b5c4810d46169c2eb967b1d49145e174875d0a26145c2b58fb38f965a441e08c870fea01a4aa14f9f8b122cb27c4d0b906864422732cf111527410c7328a932221381e0f48f108903119424042e79c0e0b9a736cbf7002a2fca484d16b20da3e7c48444fb8d92478a240c481000e20a43a1931d28be10ea240c6971f7a11942404493982632b415e849289035becacb861f10521d0c3a8848100923e247364481ab2e4c7c27188290ea21d0c21c97ef05ae001c2c796fb03a6187c3f384110c1e3f64a0c8077107e0a341f187f50e16393c1578fa113fa5ea43e485d7094e424c7b38481033e342c4f6867f1f821f6c374897709f6210c7d95093af52304c6568c5d1a863f6c21f90619086323a7ecc4390c3e070c2ea8e6c9f7b10e4bf78007047e3eea78dd4191fb1131eada84c70f463c6a736c077107e304418582af0fe91486b3a83d08927304c6568c5d1a86623c400876112063f6cc1884ef0a42124c9ea49efa2d624347de906c93d7304c62e89ef13d641847364e85a2f63a12848c9dd0aed4236ac889dd0af1405686281f32029422e89581d521f9422632e864f1a3941465c9865309353fe62a6850b097e12642b94831906241447fc5087a1fa48048dc90450017059c0055081a0523f0c8ec96a323d541ee10a9656a0f34214a4590dea0e7021c059506fa6c20dd4c2c506bade641a2831c54d004a12fa800c1a530113d9e96890011ecd14462888096a0bb2ebc7f64427a0c6417421391d08123024432650698e8a1d4c2a150658e8a1d4c2a54fc796323a7c7e3500d95de4032831c36718263df44f59061863646ba092c7c70f8a049282fcfed071e0e2c8c3505d9826391c4f7843f23a1416682c989719b9416632d865f1a09415e033862287670eb41d987c705dd41560e881cf20a7061c10282409df3010c77c505183c2414a821ce65216941061248ae69e3f3c7c0f081d5223940fe17d9372a03b05f480e42e185660b8281cc849167527be4f789eaa00f57041a04b378a165dba265c3150632401a23ecb370e1a2cd2152c47d05490deea8885950b1e547c0328779060e4064186854b049653fc25d826b06f62ffa0acc15923ca420c8138fbf23ba132c86d5031804609aa817c7450eaa0c3a815c5a72ee65464c405021a8d253cc95683cca03f1d143aa830ca03b2014b4b501baff2057a80cc749281d3c363a1983a9ad71c6438a8d6a86f33c341bc501785da4fea806d4ff0a99402ea3a8626a003121c23a91f49fff1de42a449ed98a227b46234ffd857657d2666c2510f952dbe8f3890b16dd318eb43968503612e6e2c484239ffa311c5cd842318c52ebe4d48ff1199a2ebcb748ca89ffb3ff4647841f17993ff6210842517613fee3cd833e860743a4819920d03e60c0a7f8c9a9082610645e04feda31246f41c6907e9fd316246314fe78cbe3f963288d1c98bf318c3298c5e9fc7411484f8fcf225643f40408e369fc31164a3f490ba22e242c8134b8586a60d345c24303a12a586c87442ef86060bba755d083222e409c75590da9fbf1d24be549ed98b2312462689ed189d3f762c38c488ec71d8c3b08d269fb71f6c374986512e107c6892922103e240e27ecc097190d342e6908d0b19e60d6c68b4fd5a3ae478c8ee902723ca3efc2ab971e9f9305f40ae86269f8f00b441684a49f8b0d3420991c69f834a7497a816b21193ef647e9154972f2e5c8a44c7f935231fa7ddc1c9039602b421d4fb3a27233e27d3cfb31f4e42541c691969f73072417c81ca9f6f05747c14faf9f5e41b201dd067007645027d9cfa707160e2483c4e07a10647041c6918a8a83381c2a08dfe9f5f45541c69136991f16246744c838a96150c0578594890312048364c7f98de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e5a422c84319511c5e77c90db21e643e482d90e51fe6432c27380e11c5115ee8f18c3f01c241120ebc57b0e2e075c7814717a00607547f9452fa1da434482d8ff321960c6c0b580df0e2d0f5e7b787a10f4e0f5c816451392123afa044d32d0c45000e04489cd01125adc00181ca84475a443fa40898112000c051c8150355022604480a326064074b55851b0d26187c001881504460734a6385131b4a2e7cbd145138b1e3afa111c0a30112169c42296a68147022430f8003102a144c11181cd03965de4777852f01463c42111c51301121a8c2a782230c3e000c53788152d525a9c039810101f23f9c0e7901d0b9e2f9c89590fd1c0e41125f3c7a71f81144e044861f000620545f381cd0396144c297c9a51b49144ebbc8eef0ad6370c289852f1e360a944218e009e3741848a887a7090a11fc8a04be780060224111861f14de3c6a563ca8b0ca22b1a5e6cbcd0ca22f9a78dc8150ad65aa4b53807302023f9c80e86c51e36242c40684831c033f94674408988ca02226d2c0fb2586109e034883e8113565c2c796fb0c3e001c0018815100a4c7c205882909c61d3c3a68f3b1f1207340e5941903de173c2e58225094a1f2c70083c5190e1fd405380a52d0a0abc0448427234648448f18da524013e262c7823f0416175441f807704860f8c1e74f3b90521d343a79597263e138c001840b0b1e5bec34b861f000e20544028f89039a072ca0c81ef0b9e172c11284a50f96380464387f5014e0294b4282af01120d5c79d8b969f13187c40a820b047e175411e83e31efb1fd41e7ce4f079d3cee6568c1318ba3f148304f1ba1d240cc0f491229e333b6c3d3912b21fa07a48224edba052437c0f4911a9da30cbc9644c3fa10e478a48fc0fb107d144e7428e4503aa144c3d38c3e8a273a1448f87a30a253b1ea638ebf9b863c42583cf3b0f463b42001c0030c062c1a72fc9a50795396e0338626964726948054b0780062c1c9fa80719f7226940384b179d8e45da583c0030a2e4fd42aac0750489145e9fe8626844720a4c20874f2d55009672d87a31db5000e01281830c460094001822308bb4c743bb8f0686a3311c6718c9730922ec2199c84f1ec9088e2e5880504465aac981874f0a3614641998fb31051088e0e281c102864c2c2e58a95100a088c35198410f32117421d82fb0a2d088e0e281c10286172c402959708ca20a498f82230ea21d3c3a684e306a203042528f1a844707040c194191f7a1552001c223004a000cb80858f0aca163cc0798410306188c2e587990b2e019403988051b361f2c1da8ebe9607210c5834a359efe1f2a001c003004a27360c186228adf0e943fa424584861b247424003804a088cbbc85b90b9e000c12296ab066607040e28f931aee1b242404245800600942e785b904465de43518799038207147c98481048a4c74409874b0d923a146bb90250ade060419f4481a2ee478c87e912b091a04da122c0250382071411186a30006173c2dc97790ad6247c51a856f0d9235da001c0250b96173c2dc82232ef2201478c8143038207147998481048a4c7440984330e8a3acc3e583710d8e3a1438587f1139a40442b78002939b2c5c7cf8e5f1606273459144818da23b1a122c0250b9e3c64c0781c50382050c2e585b904465de42b590110d8e120440282450f953cce3d383e8848b61041fc88051d0a1fc42b7843b048a000e3d380029e3300942e582232ef21a8c7b781c1202201246a54223804a060c11186229b473534121cfbf0485279621b8acc8447279401285cb027607140e085b91e32119440295970b1e088c3e58a9510524c7c3a8874f09c6129478d83511aee1b248f190fd2256368c90f4d779f263a148a48fb50fe200bc6bb42238e9a131cadc8b61044620a278cc0250382565c2c78f058f4e3c62763c7a722953a9679187a71efd39968078f3303ae07547f749f981f627e441f4dc39686404451a44899d0a45243f8848922a92dae3d0848b16d6170472d87f120f92dae8ed87f1237d28d65b58dc31e0912063d38ec681473a943d3908b22ed00960518e2124ea62c40124343a04e420c88b90db02d60d0a09cd1490af62c2a012c0a31c4249d42cb8f7d0902603cc2087990a9e399426f931d0872072448487490e9604e4a5a8577004a008457b84e10b6e05840c48a350e060cfc7c490250cfe13ec1ab8a93210d40968a4835722ed3e2636894a50f4e3e248044e6581461204c078d4d1c4249d42cb8fe71efa610440296a70392409440295591cc93efe3d38fbea04b52d4b0a8305058615b2289c5131c8939c68218e711e213f9e36e872b098d2426b20817d2d0d120605192751c425adc2408fb906dd12060518f7d0d465adc981858f1c42120498e901d0e861d243af8777098620a4325843d0b6613747f381c9086e10cca63826f204a1fc448484fb091a3d94364908a9ecb2c5459a8b01002a2c82484d177121a3d9432d8908a04b3a1436482429fcf163c7b781c9298e2d0c54986c716d512060518f7d0d465adc981858f09021fc480e81c9298e40947f39043091a41647325043923e3c42812cf6f20231e9c5a14fe7a29245dc8aa848920b112060518f7d2d6e163c7428e450392531c2408fe303ae3c427f1d0270f464122240d4c70d464c0c2c78f6f203a370c2404fd38f4e40927becfd32df6) (ReplayFast.packedGroup 6 0xe2c0e8813300062014577812307f6102c0038825087a187c2dc81f30fe21c2c3f382170d460fb42118f832f4a06c4393875f13be008c25e8c6304d6060408282fb066612145e2884f07ba14bc36481348a5f1b247d743dda4020f748d14485909e11fe2c4835088170ff40e8438b87f607cc402838b0a2640347ff952d0006100c099861f14de137c41285b90fe21f9cb54905300e606dc00383c129e60cfc601905d1e4e0c4683f91bd1fda462414c972102da0c421c5c9a50266102c393800307f62bbc412838b0c82269c2eb83c110390e2e00181b70266187c205872731a201dc07980db07f62bbc53784df104a07cc3f88217100a0e2cbd29021060e1dea1c5c00715de16e43f88805080653fc1c582d7090a3c5c297847f0a9241147e790fd11be427a2a4c80d1c0114be7e5909521d2237c81944858d8a1e9c84290df1f86237c814442388461a8a205c1330816000a211cf832f4a13844ef438b884612141c58c0323c50e2e1ab83e92382420c1c58c5e893f15ac61f4485a4220d5c8e444239e66108c3d391ca88175d7482943fb82660f2e3f880030607085c179d31f31da397a0f9c003043a4c7cb7d81330fe2085c0f98e21079507ce001821d10521d0c98e81330ea2081410d87f1042e4c7cb7d861f033207cc15983ca83e70414003905508761984185413385e63884181813303e602c4c55824485e71fd4001813305e607cc4028aef07f606f422c8f5b2d210fee001880515de048c18193470266021c17998411052102c32087430ea2127c2ea94a31f8d0c0e181808887c71904111430380060bcc09981bd03e62014577830308b23d6c111430380060bcc09981bd102a1fd40f982173082190434990010baa0f8c003861f10521e6c6d2973b15de4c7c3fa8805294601dc5738e85102a0f4c2dc80ad0a423c4416783031ed6300c24241338006201409983fb0a5e1534835897b044514be00182f302660fec28981f3100a4d1c8068fff0fea100c0e88397087504ce2a4852f0266000c4c6864120ae20146c38222931b04cc00183fd0a5e49d4710882505e6201435187f513ba062457b857717a60fb426381228a5f14bc2a4c1f303a1143640281230f96100c286452f8fea04cc1798003100a0ff457781230a1a1904b48450d8fea209435183ed13ba3e0c2bb83bb2db504ce0f981d1026602221ffc4a52946307a099c7f500060bccc2086410bae129c414874d134e187c2dc81f30d261e6c9de8f690e864c743a8821708220ffc1cb843b05ae04cc2ea8c11020a26341db97a91e2214347b58fa30a5d14366098cad1a8631743d0844b1fb50bce17996fb03e614340588367048914361798003043a0fea179c00305e6087441487432df61a5c0f985491c424b0c2864549adf6187c6d2824485e7000c10e88290e865bec34b82f31c4249d41b6850da63a368a179c7f50c3e000c10e88290ea21d0c10d86970d3e074c0f9931d0332001c0e884110b723da498f8003042e183c21d82d70266143417986d11e9a11e44f68d0b0d92468c91f90fd213e096c38d81651d89143608285d5182107ce00181b503e60fec28696b687f7544c41441f3800607cc1fd850d800608140db818714de131c41288050fea5aa411185a90c8251841dd96db21221a8a0f9c00303e60fee93a905283e7000c10298410d265bc4414879b0ea21d0c26f82170b721fd41e994bb200206dc00381b5061a3c441678fe3060626a45c991cf03e6436a01dc03b0f4e3eba105c48b091104b62a687750a92143425f40038006082c710927507f6599c2ca86232d6e565cc07856903062ebc29f931d2b7602c41b78f11025a2d0c5498e6517b217041a98e299a0a194c67f4baf8416188c0c196b70391144e287940887f726941fd4401900a116c1b7954925161a8a1fdc20b24ea38841b684012d4e000c9a383fb03de144a1fdc401041649d4b5383fb000514462a685b3097d12162428baf1ae1100610584651c424c7c311817d0312397a1fdc54d152a0722105c0030416093217cd05f20fa0e2483a420b8416000c97b984105f202bc05880a9000e1a8c3cc9347100a3aec288856907f6072c2e597791c0e320c29b87cb04a610044d282d49c0f4d1c78843fb838a10ec57783fb0a6d144617c8511134a07ba288c00325ee082c35182f9015e3aec30f850b0f324d1c8038577203a013c41f8ebe85f30be430193f503910be6003800325ee082c351850b0f324d1c402984105f2173c2e5854d0a9641942b285690e9612942888fb285f3142c0e481cf2d4e16349f582f920192d9e3e387c516cd320ecac992e97132e240758ef697cf427c3d390848417000c9a3820b03552e7e70381ca8817457c41443998ef20c32126d3470355082e34f8003000e2e7c5f385950416173c8af97dc84171a7c0018007173e2f9c2ca96fb0c3e4d1c2dc88050396073c577842d0416083c10880b11b4a1d0c3a7840b190653fc12683990fe2213c6018eab20ba3f721ccc595109e300c4228eab0f420e625f3c0af047e07325cfc69f173e16545f385cf038a15325f3d34715de2f9c108845f1c0f0724058843a97cf201441487430e9e544c2a1986b038653fc25d9419190d2e7e057823f0392173c48697dc972f1de4162830a921b1d0cc3f467f8cfe2432330c2af0cc12426601905d1fba)) (q (ReplayFast.packedGroup 6 0x1cac747843a826720a41fe82ee811704cc04580ad0006201409a81ef104a07cc32086930bae163c2ca951115de3bc429d80652a8632341278bc683e7269405681350d4615842b28003026607bc412843d0e16022c3318805054a137c9a3859700e65174aa1824f0eba1d7c1798007102a0f0420887cb0b320ccc0f982fd109e0d447369395057230ec4208c4e85fb07cc42783511816345c65082b9108107ce42781f285e720147b642a5826a1a8c056808b054a001c21d82efae064152152c08b000602b4099813503de209440283fd080a1584577875d0ef6163482a42559fe231620f7d31f30821a4cbae8594826b04cc3f880ad026a000a099c003015a04ccb8581ef0b1a414c0e841efa6420742099c1ef087a04cc05687f501165e2c2dc80032e5e15fc10b818b0cc6201420883fd036e2e24003843b15de4d1c98e858f0ebe0ed4349856504463a34bf88599134a0ccc42781f304aa0aec1f98903120a235446d897310ba0bbc1a582a513b50bbe6038c09275e3002152c785063e1ea414a8d7113c60dcccb186c906c909566518bf7187620e465041f3970e2ec45d581f3177107be09980ad00062014c2088290c821a4c3a687cb0b1e1654486837f00ca12ec60f4133815a1fd400188050d3e08742c78595263e20a4032973d0e9a048c099837f032e3f1a099c74d1d1a2432045c1330fe202b4001813501164c2c08182b308020db2045c003015a04cc3f8880503de190434986430bae163ca88932115de14ec25d8123142a0dec3958825202e2e5c04541ef800602b409987f1026a2014c2081ef060e407c1578459024606c4003903083df02b400181330fe204d435187993082198c402841107fa3e0c57788132f4a1de4a9985d71e2216644d29841087a213c42288431a3a303c0f98ce8826b1a7c10e9511142904ce5778003015a1fd410b8133026a20140f7822312f619043518b372e1507be00180ad0fea085c0998135100a0f8c05680030fea085c099813507fa10444028825087a062c33186a31f065e942b2800710261d7c3bc97f1097a175c2cc89a5109e3c4442281ef17e6311c62781f3857a21020f7c84506e60fc498989bd1f5a210c6978d1d19d2140cbb64135900a610441486410d261d0c3a8874d0f96542cb3a830a82671fd434f821d0b1e542ca8888290ef21d4418590410a4102b609a80ad24ea000c0f79073268e06f40f98133100a188cad096b71c421fc410b924505e609543208693034a1f2c4d28375109e4f9c48441ef83e604d40018133100a02b431195a12d6e38843f88217031607bc41281bd0162095432086930c8606943e594c705de0ecc1b883c1054a51d417e8b80854b61bc5109455087a0de4385830320ee567c37883dd054a3e9c82c95f124550f76bd4867f1ede32b462e8d4308fe304c3ed84ef0f0a4b74481935511b61bac12c825b10b6231413c92bb08150c0eb5e8709090a32b462e83dd0826454212ac8050246021c22c81b083df1fc450a40ad900a000c099813503e60fec0de8825015a06d40438aef024607bc0d88f5b0d26269c1e085d71de21c2412a84bb1f650956bae80b283df04cc001880515de04d40f983fb037a205441280ad0c3e06d404387f125be100c20293cb03de36944d387cb0d460c0c28980af0aee55bc727804f04a90c0e1f69025180613ea175c7f1060502b60018133026a07cc21188250c3e201457780ad1b4a0bf417592df178d02b60998003100a2bbc09a81f3084606f4a2a8825087a06d43f8870b031602b432086930c86269c2eb94c71de20ecc1778403094e0f0438480b1090a61bc1b897a908fd12161528fa718a631346239903189111fe6098cad18ba350c96e87db323902b60998003100a2bbc091813503e6108c0de9455104a187c04386a3036202b496f840327a211fc9d0872715ed11fe2bb86612a09108e30f87f110521e6c6d281bd2e260abc50a41f382661fc40018217043a0bca0c0c6412f0904d60998003100a04d431195a10fe2085c71081810c82190c3e582f3104a07cc2a28eb887db1b143688b1683e704d4b5b81d1000604cc40281350c4656840c086410f96085c3f881f31c4249d4b5b82f308061a4c9d886430e16130c1f6924508464c743a5843707170f047fd884f087a11fc1a8838b07d23ba41a58a431809108e788884f0817416458b86d113a10fb64128805202e204c21a89a506da213c82c8f0517ce48ac90091a3071a57c21eec8431461060600181352d6e07ccc2081810a9a102c105cf83097d06060f99841087a1a8c3cc81330006201409a86232b42048cb5b8e210fe21c2c10b86630c1e102c7c189dd2f4a0fb40d8982d097e15dc3a5875f00460604105924504d20cfc6188485204a122c21e87e71eca0d445e283e906ae126c774931707b90e2e5dd8bb514860d42105cf6910260bec6a68b171e0a274424f413587160fec0f98003000e102c09a8513268e3ffc21d81d0826b000c09983fb0716102c00387f1042e0de4412843d0b7207cc3858aef03a2104409a8693134e3bc41b883c10e122c3caa1975d266a269414682af27a23e4c3bf8f850926082c21d931d0ebe108c244848b891a122c8e044238fce0d447b28bc507ba14bc6248c5332063132105cf9306f21f9c16b88131e2e3c445e28f97111e23e410583da826b) (q (ReplayFast.packedGroup 6 0x1d4bbc93ed09c616e42e7890d0b1e3e4c05a81811dae35da05ac58f0ad63dbc240409780e206ccb5b8003104e1d3c9d6882b016a1d4404b880500e21d349f684e30b9e172c3e584a5023a1cac0348c86823b01c42e58003104e1d3441588050445028e65c841318dd01c6038817d0006201441588272aa61d3408e407180064b6c18f834300064fb4038872900ea094c17e9347060501c603883430146094c18f807500064b6c00193ed05fa164ca9281a7037a2054181407180ea0d0c0518071037a20541144071863e094c03883438006028c9d6825328ea3692129c0a300064b6ca8f800325b6028c06a831f0686094c3d38f608687000c03a88270e864c74788431f80ea028c07c96a685e71e64c2e40a3814609341794303908608a42a083028623094c3d183039062461217eced127524b22179c2f301462c8a179c0a30a2e000c9f682f30146549412242f381464fd2177c0e71acd028e0519469000620ac413874d05de0bca17cc59d06c90bbe402817d05dd0bce05183e1014610d483742ef823a554a175c219277904e660182528147000c96d80a3051604e2129c253171504e600188272a2604e2145d2750b2904e60018139275a028c12a42678a060da212ad4750c45094e798979f21c107ce2c78f6f16063f5209cc1390006209c12981f310561d443a193ed263a07441fe843b13220c2a129c0a30111093e2c78da28273028c00193ad20ae49d409c9475107d04e60f9800325b6163c051927527da138c9d6862302fa612c06b8dc31ede370c7c981c71ce210e409c8b0b23ca47741a18557204d07ce05196b6834f17f40eb87a11e2902b69b294968147000c9f6882b25b6209c0518805015a61741da87ec815b1d34a7f890c8147001c0518003104e1d0c056882b20f601d498e93ad25b61d3440281230e9e07442c793bd1ed216e41fe843b263206c416b80791e220a9479c8bc505163cb471b8f5e8147000c413874f015a20ac83d8075263206dc3a1931d275a4b6c9de858f0c3e16e43a893ed09c61f9c30796a7263601cc18681a71f063d8c1338c0301460f4c3f884bd059e0562051c31101462e6c63f41a780065ef20c0cf6f0f4e045678f92a6815b187c001882b015a175c2d595530e3e209c3a1931d2d164b6c2c793ed00ea0724b5396a901fe04543f687f104863914427835e822b209c3a1931d25b6163c9d691031e22300c48586c51db502b60038003104e1d3440294ff0b921d0c98e8751105601d40e481cf2d4e03fc1fc843b06160dfcae9822280eb612c001c00300ea06e403a860300ea060c3118805000601d417780ad022a060c10b85cf0b961534832890d0f965cbc0d981bb1052100c21e821d0a26152c3af8779034e1a4c0d88143003226943e68180834f02b403a85cf00062434414821d0a26152c3bc875f0e9610f440290650b961f2c20181bb0a9a06ccb9782ef042e542c0a183c1067e06064278f6504aa300c8119142815b01d4301800300ea06e405689cd00e902b60018075022a20142e580ad03ce1f2c0c087990d2620a42018efa8303000c056821b134a4ef2056c0750b96201400182ef015a06040f9821d104a1dec0d3869305e651742cb9006834f02b4402800300ea0bbc3bd81f3104a08740c087f10b96060c10b858f0d460bac32186dd31a21c9c941970d0eba01dc0d381b3049e094c0828b8105a90bbe0dd881485d701d42e7800303e6087435186430b96138c25281810e5601a441280ad100a1dec6c38c1f1c3a1f2a0d3c1a71e5109564d48255108907ce1e58181815a3c1c03a8003030602b43fa88050b9607cc0c08825043a06ec40a877b05d61a4c17782f30eaa3b840098ffb18050bce3e584032f490bbe3498003043a01d42e590070a190bae03a87f5100a163c263888c83e70e9cac24181800601d405688290f321e6c0d983670b1e0912056c0750306000c05687f1030220940f987450eaa517422d995f321a0c2a0f9c00300ea02b40c0821d0fe20b5c2e58183042e20143e581ef03762054183930b14de4cd437883c11e220a940f986c913a10a96427906083e744dc8aa913f22ba0e2455441ef87420abca79418185d602b62e588050fea06ec0568829111a57f481740ad9b321d3403787cb074e53ca051c2f91fd9022ec43967b0aed01d603a808b000606f40514075800601d410d808d011654844d280d080eb022c03a808b030207bc0018217100a02b49fa8f210c425484a91862703a25fc4577859503121e64349984107fa3d8c0f982a50e3e0f32152c53b2f4902b60c0800301164fd40e881ef0c42144c9a380071ffe02b41fe843a815b022c310818103de189c0c493470b72000c9fa8217263e210c11480ad0a821b447b9428b9f5207747cc41f3934a0a2a0f7c18101161a7ca90985d2fb902b643a80ad1d9d06060458517000654840c0881320a63e742aa4181811606aa09ad21f147a4112099cf8f0f423dfa056cb730f423cda01dc379162e00ec8b5914720ce17043cb408b80062014056808b2a3e565c3cc8693105204d40c4862315de04ca09ac003011602b4a8f95970d261e6441488050fea04cc36e8aef1c421caa099ceef0a7e14dc20297a481172694056808b24ea16543cc86932b2e165c3118003100a04ccad793470c46062471082ef0fea048cbd281810ef2) (ReplayFast.packedGroup 6 0x4d1c98e8437102610cc3a1874b067e0d5c1f496b310e621bc44b889f133a064c317835f0d3617e416790da842b5c249908159a68e0832052c03b279e05641e5803b03121fc42638243037a60941b2812d014a368c53280af00ee0f9c21d880907f20852052c12d10063a9c0524215b15a4a8c11341598076062431481c90796041433f803b03121fc457c8243004a3a140b5819b033205649a5833b042a29941f242159f421fc412183d306a24c749a384371026277c167958506ae46b48eb918b07d2479ca5685c1171d05660cc819b00761fc410e821502b2368c112854c82b300ec0c48af90fe20f4c1a8931d268e10dc40987430e921d2cbfb8579067e0b3c1f2804f02b10f2e1e7803b018e612c70a437987960de21e7c69d0076031c70a4379984a194c61042e78b1e08366ab8e14818f200cc2b931d268e1d0c3a4858f0d3615f42f99691269503160d5934708fd00ee01d861b0356143401dc0c7038600ec06380c50d22083434e95172b2e547c1e7951f06ca4144364847b2291083670a803b818e071401d80cf93c25fda01dccd1018e070c063934708fe031401d80a582ba089a01dc0c5018e4d1c777847f025a10f433f820d0fea1c2c98e83050e921d0c261861d30ae200c34881d30bb610442f885f70bf24a8c25283791df20dc41fc84371d66118453b8fb307820294b42828d019e0d5c173803a819f15ec3d380ce85cf41dc3f3835707e60b9c5b5849288ff10e4a5a40cfa38642148c6838d20f1031e063861b03561434063c0cf0382031a1eec47f1f01031e1ee80c50d2214a46a680c709160f3a294c0cf0a4f615c290c80313c90f7606380cf0a9a544c2e783dd03e75fdc70a40c7819e031406397090b2e163c03280f70d36089c0898b6104ea186c0d5869b044e17d440181f30f9509d695a84370a4d031e9a382f3019e4d1c0c18629076a149c29080492d32031c2b1869b0196089454382748a4f4ad42fa839f25023852290c0c5019e4d1c0e0822709171a7470a44898f960e7c56643dd900627941dad6f320c9033e067861b03561434067424f8c363342106c69b0aea17ec11340cf818a033ca0281c8819f083412780cf09161a6c1da8d57018a1a442618e1508224c743fa87770e1610dc1ee43cf962e1af419c424f841a1a6c6ab80c509120722106c24f018a0f3c0e4820d301633421e7c24f018a18743fa81c9041a081c07983ce849f14840d585210916031434881d30c3a149c1278d4d039208fc7278e150d3a602c10482250af61e9c84045278a42122c0629513039210b62168e148a4303140e481870c52031424581c9030e0d442a68411263a137c3fa87430e961ddc385823f086e393c19f833d073a0fa228bc3e90679122e062848b0392355c08084230b2d12260c384890c51122e99081c8873b20dc5ca434d8936161c327839d19d9089625f95930b5e1832096c2250bf208aa062c1bd033604b4109821b018a145c9a3834d2ca9031609682010432086c2088521018e145cc05848b0189148609682010432602c10d84112d32145c062c35119a2204cc22854d3016187498e87f50e861d2c38580c507bb0cf418183dd07d10cf641b8d72818b0314727833c8a2f04b410c8513b01638521a6c5a5310e06ec2eb412d825a0d34286d31d0e86186c27d882719a113ee30d869d19a10d3609682f38c3606aa096c1bd025a602c101959705e6533cbf9824485e704b434e88270e86602c10a8203303e565ca8b81d30c3a4c74179858f049e35340828e4f0af60d3435c91ea85e71a7441393ed0fda0bca096c19b0259127e2cb8775043d122e9a38596825b04b466844259f86437c8428425205104b6096869b09133854240c7f5263a4d1c3a187490af215f42cb84db2eb9109650d899c825b05740db81bd0902109433f861d03a6041470a87f5263a04b41a887771c9e1d0c3a5833f09121e9c1ab908689133bfc6994481884a187410e81bd09011216401931d0e8a1f2a240c1051ef911fe3d38f24884b163c211d3471c2910162ba840326dd05660ac83dd06ae48f2201c7530e9a15e2200c809284d0fee59b843a87e73c047d590d287c71de47ef854a87bb2e54334849a869b2de41a68c128797193c32e8c2e876b544c7fc43b3966e0dee9a3843a86cb204c0588d4c86c7489c3d191d086c320dc50b435fa3de390c9204351825a130a1a1c6a50d521454b554339a3d61e9c91e4303860648f47eb852724650cd68bc907118b90c7e223844317f1028e6b580a28623129c0008339066a14e2181c3031f9a14947e843038a5214ac91642558e861d2c19e4253869a0d4c5c6422986c60d8403b41f384560f0c11341a7884a106465841819c3e5aaa038c03111f9000e00192db00e104e65908b01162a612459a411d81ee4f4206ad1470a563ec205ac9a91885028e6448d6e80eb028c67c407180e201d4301409786223c4203ac00300e2025c03a93ad0306369203ac00300e201d404b80b52ef24eb412a88270e864c7417e85cf121a542c78882a51ec102d60c1931a812f01c4001809700ea5de44138743038a20640df80d52a3e3c440dc8dc2812f01c403a977900064fb42718097016a04744e68070823b209c3a8874303760c3441593ad05d64c742e7890d027207ca05ac071139a000c413874f0c92025c3a1931d00e2)))) (q (q (ReplayFast.packedGroup 6 0x1a9c357835e815f186c01d934709864c743bb875f0e921d0c293985710061fc430e80250bb61044ab1858f0b2e3bbc2a78d57289e036c07b80af0f96088c1cb959528a60ee405d80c521ae0d5c1b140bb818e213c23e40af8be217ccaa8403b8c3600ec293820b0196186c01d8527038202ec4028d57015e1f1c3e295a720d62de46a68a34815f186c01d81bb004a070429380bb100a02bc2448acd0be210d49d681048197186c01d852701961fd4a2e820d0b29032e30d803b0a4e03c430d80af0176355c2c780cb104e089448641059e22300c08a40cb8076186c40285f1091102ee30d803b0a4e3852057c61b04ea00ea052c6a7085100ee05d81bd020a009405d81c30196186c95580af0076353458b820d298e3c4419c81db03ca401201dc0af020a4aac01280bb0386032c30d880330ae4c743fa847f0e860c1424088270242370c2fa80a528a65564ab794e92b2a03140f8803b069a27aa090c105263a1d0c41380bb015e11fc240861b09860c143a587f5019600940e18437086655bc10d82cf08d209fc39540af820a009405d81c301964d1c05787c10f9217d42f98ec70a161014b9d8572815f041405d81c30196187430d968d268e41ac0a780af00ee04843e5945306ea2e7a0a7c243042a3a12082c0bb0be2041434781bd0c961d2498e8e14820b02ec0de8025019602ec2f885f70bf204140e1814f1aae3b1a0a7c1051c29048640487c31b8a2e7a082c1c3268e4c74242847f0e861d7c18289df1b861a9c414843d07f210dc19940bb8176041410541198d1e3852082c0bb24c616b440380cb0c3a186c01285db0232607cc2b931d0fea0d44242801f024610043a187490c8a17dc2fc84a5024206dc0824121ae5a0234039802d04a2550a082d31d0e961d0c00f87e7020a01dc727828d055e0cfc2348f931f2a0fb477c8f67029e27ba08cc0bb0b5a192c06ac749263902ee05d820d0196046430d80bb1a9a0f74012812101aa06dc58b8f111c2a0ce441393ad105607940f0874d277a55647fb40d58c3635341ee8da30c3a07cc0e4824128ba556406a41218232032c30d80bb1a9a00942f885f903e606dc2ea81211b2e1002090cd4d1e220f74427840b16f23bec0908a3483e70724b548f191e2102ee06580251006615c98e87430e9207cc05d84810ae65aa412ac5f30392048c2008cce817707cc98e98571006032c2f885f713be02ec11fc12308023bea05dc025263a07cc06585f70176277a0f9c7f50e164c743bb874b0e86032c30d98571006046430e8025047e209c1688123086e10cc0db956f0362023408282551c9e0cfc23480c503e60cd4368922085a34c743a188270e161ddc30d83510c3a009421b843303920904b54975d04aa0b3caca80c503e23ccc7e98c5d195a350cc248b50859f1d2c3a18469067e296c1e0899a84ab10cc21b931d0eee1d7c1a88411066610f4aca8b0b0a2d08fe3fa870b263a1ddc3a587430196186c1a898571006046401286a72546137c41483f90392048c21b8efb0715086e7b78f67162a2cb45808b351cae2cc20f9c1f3169e364a0f9cb4f1251053e7d287168233032c08c97e9306607ca08cc0cb2a264d1c08c85f9104e385208cc0cb004a04640db93472d52186c788814f1e3107ce3ba8e148233009430d80cb20d6544c831851d268e072409181b107fa07ca065c0cb01e2032c17380cb041a032c08c820bb03e38520f9c8291c290466012861d2ac6032c08c81418c360ed40e4840107fa17c406a41198c360ed4012861d2ac607240c580cb082204644028141121a20a4413843d25460dc4788884f108a0fc4421890519f23474682885d2f41053e4278843211234120a0c0250c3a558c0e4861b041504660658e1481e30834a8f40d590563852065c0250c3a558c30d85db0822200cc2b9347263a1fd42618eef0b2e163c3a1875f0eee1c2cbae80db01ee153c6ab848109b61c242fc92a306fa10dc1e08407018e03141ce90d6818f2c2c2128e83067a0ccc06a84791e0103160a7814108961114655403b8076474a052c5f5313900eebd59144804b0294012803b038a0e940c494a92d1256749e78069002e16942e780c5098e031cb4880ca818f200c3a38759182210ea062d5110b2e127c1fd40a5804a00ec0e281bb0d220e943f8861b014a131c1218acd0a4214746a640a5804a00ec1d2861b2f26046495a80a52d321a6c2b3860c814b009401d83a50c364ad40e081bb044e031c2454025807602940628ab9004a032ec05824e804b00ec0c48629018a00ec05280f304021a4410782071572070c024818903a6176c3f88af900ee602c1f380cb1c8a090c0128b0706be042c03e862f0326228444b899d1c2a4d1c98e88130d5a09540f940cb841e081c10080492e125a642b380cb0c1a2f4424e82d10765031601d80f10c36029400395e31f920a9c10d80c50391086e2d28049032e086c10c860d141a0f4424c871e82b3355c12740f180764f3c052803b0fe260940ac82431d0a08fc04280f106ca02cc9a3848b042908fe74282430392086c10ac6b106bd07ce1ab90da82b30294b4c80f702b2165a052c0a509f6612c12740a580760624314803b014a070c0c487f1042a090c01281b7304a08fc7228af9059e3534a8981f2859f00ec3f88b0700fa042cc1282ef04860f4c0e985db06a2) (q (ReplayFast.packedGroup 6 0x236c49f8439268e51aca088bc884a31044327825104aa1e6c414843d04162d4cbf68437087225a458d8b052626559a12ac255088210fc58642558c9e082c5a98b0d2fda241cc4742519672082c21e844b10521e6c6064229994a33145928cb70c9e4cc411b895f12da1b4c9a38e468393186c00e8229039208b2114d81f003d0726114801f003a104412288470391093e23192a48393104400e88050c362df46698df30cd61104327820b06e2355c95193ad039109166528b39211234d468c818d0cd61f542ce863924f62174a2d89bb181a1fec3cd8739105210f4517422d9b96211c6814229b08e007a111c443088e2c2210ecd61095e379a106c43f311d007e00f84331c29007e211861b1c2a200c10685ad304a498c98e858f0e92130c00f82550c9617dc1ff420d886e186c00e820d043a296441d8ca51a322ce4672844f14b9087669b8dcd19aa37d45bf8d7d2f763252106c439086e186c00e8411041a2964208801d0c3610dc21c820d003a20ec68c988d19ca2b7c691420d9a6e373466a8df51afa32545f78373041a08749368e331c090876579821c841b083456f8e04843b592c65a8c38841b19a43338d9e83e7288c5a08b450ed211420f8cb4914722dd20e4cdcb186e2df46698d9d1be60af4225864f031a29120cbd26114d500563b6801482671e343b982bb2ace1ed498987b112c104b69aa925882332bcc4198aea815f193c6f940258ca636ba00ec02502321174057801c823306ac012801d048a1d4c3a28001094e150c70a86dd266a186c3a6980501ab35340994095b1364c7200ec095003a009421c8367134a093a04bcb1f1cee2c4a00ec025012a10e4167880306ce49142198245268e27e408c8135012e1e746ab80d5032e17c42fc85f70d1a277cbd2812d003a05620cbc79d026a15d4202908d009e13540668c8681ab1a6c06a92ee826b01247de4097804a025421c82cf012e046692280ff084e62ea04bc025012a10e41679245268e27e440189e506ce091404b81190be217dc951931d06a207243a187490e9612940968e3b068a20a41288c1f0d4d04b621c8367100609fc99a82228233009404a9347087249141b38803048a4eb410d8159263a007c3a1883f00e63d842fa85fb29d2550c0f94097804a025421c82cf248a4d1c4fc880306ce091404b85f10bee4a8c08c8197032a087498e83511c761d0c3a4874b068a1294797411988c204b204bc095304a009421c880306ce10cc9358197032a4c743a1874b08c208b4bc683450bea3edc666802c812b083417980950232025412a874f300a385204ac229004a09d412280970bf21a9c4028d4d05a23c4409a879b25be20a4197832515263e0c04a903f0ef61d7209acf110d4e20141b392c9085e2a4c7c18095207e20941528134812f09d401282d10452353470a82fd10563c440f88096845308a4c198e14845309d411442d1830e4c6a114c2d1048a00940d585d51c2a18749d692df0452201498d843b123e4a8c831839f187a3e0c0e442d1848a0094a3a836726360bec9f58435085e1d5c3a797a5159a3ee2167d2450c510a8e2c485871a9109d613a851284ff0cc4194870884eb119470a42558b5a1912126c44b28150916012930b268e091204bd08f012e44140ee904e848b0094106950a848701945b3423fa4d229c2112c49109ce133a10dc84f16f1085649284ce8417063417c41f3a9d61fd20acc84f106e2cfa0a0c10f0281009601286dd0002615c2538159098e41a4adc87290c363a94045cd871a9900ee00084a72a3e41942c74025807606ac01d80250bf205f431488032aae20ac1274025807606ac01d80250416501400396a72b3a01cc2d281b703825aa40f9815908724c7440887310e86175c1218e450116621c12783d7250220a49ed8b6f078236f41ab420b807606ac0ac803b048a1cc439497f305524c743a187090bee4fb412741f3807609320acc03b035607cc9a381590b1d07cea678d5719a107c6402955683b702a41ac41d98f9226aa0a7c6771c4505363409868828305940a64121851e535208ac68115a50416803840281e30a3cb9a40cb85464102063c7890df902ee33588b0815f20dc21540a58b1e547c1da406ba1ae01ac7f581df2011025e0f081e51fed00ee052820d014a082c01d87f1012e029401280af0386531c0de814f0bf23afa057c09700761fc430d80a51b46131ca89851d020a009401d87f1012e02ec1214097814a03c4052820b014a186c04b83b505cd025e012861d2ac600ec30d80cb100a355c2c79699015e009401d8805018e02943f881150242088c2f8809682433c441b181210f4601ac814412183b22dca08ac0250076201406380a50fe2050404b8805018e1fc430d85f1044626941bc8f11022a435c222844b108904563d186c916e5032e0528e14818f0ee4c5640af874a2b32052c03b0fe24d1c98e8749014a16b4931864b0b1e06dc12240a58c3600ec9a384c3263a1d243a1985710061fc401280af018e070c23f814f142217c42fb84a50e0a277c06580a4818f00ec3f880af04864c743a198571006009406380bb020b209c065cea71051031e057931d0e921d0c01280c72d52277c2fb8578818f4c743a487430c36149cc2b8803004a031c2b982550af1031e30d8527263a615c40185f10bee277c11f81c88177) (ReplayFast.packedGroup 6 0x71400084a70e8a0384081821e81c31d1498e808b011215ec0c1801f0e9a175c3fa856f03764c0c09a81051576320c052856b01c25f7435045d78af6007c3a2931d011602240e2818305c2188c05282ef0376366c9818ac70ca62a022e9c00109ce13bc7b84089811615ec00f8aef1e820222252ce2106dd04962ca96ff00ca366a045c57b0bae007c00084a701161fd4b5f8aef074622bc2aa8d9a81170004253808b024a0e8e0e29064824b022c54b8745263a0e8c3aa81c5061604941cb86c9326504960dd9302811715ec00f8aef20ae188c0be808b0002129c83281bd0a6a0492045c57b003e2bbc82b8745263a022c1d1cf230dba1b7c2bd801f09c23dd476c85d70002129c2e985dd1f1e1fd43d1818900260e8c7858af10949177600086dd0dbe13847ba84e7008e00443f380350fe23cd40b893408baf029436486c51da9174e76c848d1e45174636e89908b2700042538833106e35ec5f68c931f76380a0d4c001094e06a4ae486e72b9515ee2bd87f68abf40bc2af800087471f143df82ad07463aa22c6c2d1070515f60008e311dce39247ac435798321b241ab457b8dba4f343f945798b76170473f45778dc252f22b9c00114fe2a842578aac816b02d44d494b7174d15c600084a70dba3b647669947035220346ff45639f1a3dfc35d8ed88ac30abc1d5455f9d863b347128e4b1db9155603285968a931bec557454580d21cb218fc31f182e10fc659454396165f1c59c4541905a174a29fd2f120722ce229dc84d198d14e69a393d68a6f0a7414b9190803b0074001452f860e61841864409803e1fda1b0c4090a4d04661b081188a531824c4385d08a4f1c0cc9645218c16013c5ee451d85ba098228bc34917c5144e1628bd08a1b2e14be244fb98ba50b226dc779117512e66b185811b21129637d8dfa893f17742f0449384ba1db4172448b909a37e2244c84f192912163f284b887e71f242cc84c90fca254c96583f28903120469f85891b1512062c3948088ff163c909447da68e33aa23dc58f0651114628393231d262594365956a888b2e9441a8ba88873126c68c442986922f82213cc2b109630b2212c49b1855108e36b878b0a6107cebf0966d09ae07ca1a5c34b180d102e2578ca0880f1b5493942818e4e0a02202cf090f29100e18d855e880320041b987dd29610ffe26483f887f70a24bab43f98fca5d5c4aa92a487e717bc96343f18fae18ea115c5a927fd06be28d8519035e00b2063c4c9018d089e1b987d110021cf20cbc44d032e267a070c22b077a089a005c0e100150a06140966c87db13849598eea87d3393c3fa403b835600ea1f3c29d01c22bfa057cb791d150096012865d015d0f969fe956287bb628c2e943d79a5a348cc728bea87a31f1c3e28dde879f019457a4025804a372a1cfcd13193a106c6264333873e0ccc20b842116250f2e57c96da876b0214b0a828300590ece1d98aa50766196c54543b38cba197c53e436b86d6489219dc33b1a2a19b467d43a58da247821cfcb15167a106c5904243848640548b3439d82ca08ea1cbd88517990e2e3bc901925d6152c16482c51d3d0de6c4596aa85e7169c2e942a385460bca1b5d04b03c645f21b2c7d50fa61f5c63943639dde07421acc2d11a990d5e3678f8686631b5440083732f2e4962197c32f06610d46337935e869b20046df4345906e346219fc83718a90cf6bae8596866b0dd41f09859287d09fe668827e86672ca42098b1c86530ccc70c4305860a0ca2198c331066a1adc35d9238866345f48c086b322ed0cbe198832e86530ca435a86bd22f90cee339866f19dd0ce6162802c866b48f4366924286671b1436486c122e90c163578304865f0cbc2b8917e86631aac35886ad22e90cbe36186c724750ca692186cf23010c96283880f30e10c1636086c922fd0bf617e865d0cbe354a17ecd7b0cb6372a17dc001171e088477642f9906a346a179cd7d0b02367a177c0010a56149471c42e785ce36c43288d5485cf193c32d8d6485a3000425380b120c90b3e48088eb12064d5412e82a5a4b2629c1ca427f93462faa13ace010ca6197c6704255a11238a2122cc930ca63202121c24303be077481d4243a1de078c7fb422d8306173c3144229800213cc2738f7880774bc40368d34803f00ecc2b801e814b3dfc3688ed88077029400f803b3042379201dc0a5003e186c00e8de50e9a0dac21796f30ea61d1496f8d5706ce08a401d85431a9a3c8c5c9884704aa340a052c01f014a1d34c028de483e308dc5ad40a58c36007cb7987530f7e1d1400e841104ea08b470a824504fe198c2fc8699014a150c6a681f1046e3b64b5381c303825aa40db824283e307c45b4427f9c2a007c3a6882684eb007c3a697f71bc90946024804f0ae907ce143802c839329646e6401f839210cc00f41f183e607c45aa401f8392007c30d801d304208b40e4801f003a355c96f837704524cf412a8251108e367461b97ed12ca236c217946b17d909562088d351a3233d4228842f286d09464238df2845308a433586751b2108a65b4866716a507260e4801f0c360074681981f0c36355c6c18cbd082236bc333984716b608dc0c69495134a308a0e4c01f303e007c0e488051aae00743079847012a198c95183710452094468c8d9116d209544d28c2a84ab1104208988f1206))) (q (ReplayFast.packedGroup 6 0x4b288c5f034e3d14ae08f548147004404280d505de028a06ac6e10dbe004404280c315de04ec01681431b0e00043a281c5014e20646c483970d923b547668525034e317a061c6dd0352196c328825f1b0e0872042c011026e1b2476e401186ae004c0008035094e3b6400882db0b722bbc0c181371f1e13cc061851f20d2419430180fd2b46176c03b8ebd051a0214750804302ca4ecc0a040858bb600042fc991505fe3e347ba80852ca2155c73140c385b62bbc09b86e10dbe030c98580d50276050c0e2802d02be029c13640d581860b6c09b8f8f01aa04f40398596827b2bbc3a286e10dbe09ac134813d07522ffa06ac001094e2bc406a40c380020d5c16d8aef026e3e3c27985b9094e1d1437086df1efe04ec0a1802d00f2158cae08f75092221e471e81c50186029c40c8f511b120d04731826d0aa62bc438942db9db200441ab80130c424fe4a0985db00ee00041588f8f09e600d40b08183031205f47408f351d420424150890e8563004c39642758e1e37b210ecdab0e1e36b20d4c0010dba06a4327825f1b0e087212fc0131b0e0b9a122c25f00261514027804d00961b747c78f0b1eea31a42a44221809e012c00985450f7e0f4412f85730c32013436e8a89150606a4309949e8147004c36e80a31ada65746ba421d843a1c3c6af41a980261b746a7417f84be004c2a2804f009605fc4f388430c322ada0bfc25f00261514027804b0dba2ac456a8add32ba186209bc0131cf1038600986dd1aa20382044c9450026000425386dd326a02247ac80a31ad9038600986dd1b6d022e56386530cbe2a02009c08b0002129c09b874500ca087c2bd801301c21d1498e808b0092012c0df81b515de4c0cb5b8a650bb63d4475e8ea11cc63a040f48997070e0e3c8868ef2826f03843a2931d0116004c00084a720d205fc0d481b3260604dc2dc8221158e194c1778a808443022c02785d3009200047ba8e631efe38f42488d46826f4c0c2bd808b009e0124025801300025adc5328136835315ec045806500261f1457781cf2d6e414cb46417f8002129c834857b0116019402780190092012c00981bf036a02cc577930306b25adc09bcebd1eea3a847318f7f0bb607a44424119883a11b2045cd8701c2022c0098137030e046408080770e8a206400084a70f8e1f343fa82a9055e165410f83ab037e06d45778e732d6e355c215817f106e09120bfcf511e463cd47858ef31d023af416d817e826f1fdc045c013023204040454119802615ec08c800d0fea004c08c80ff011703843a28819011504666c380e11b12046409b4105820a3d5209bc001094e41a43a2881900261d543e3833d07560c2409b81bf03520bbc62f8dc9034e1b147a441a98eaa1d1418487c707563d4479a8ea51de664841c48ba2826f1d543a283090f8e0eac00084a720d22bbc7398d4d1ea23c8c7528ef305b62e8a08ccd8701c236242bd87f10002129c83487451032004c3aa81192bfa06fc184815f1dc209d4241857c82331d1440c8013023203e404541198eaa1d1418687c70fe215dc40c8ee1076202d42be410580023e4471f8e4b1de903862bd801f0026070457796b681ab1d543a2830b32422eea052c5790001022e3a6842d24f902260008ee70dce3d62009c08b08b6022c044857b000200d4253874503121fc41588819014a57f406a810300261f3457b83d51e1e00fc1148571001e03840b2886910b6226449281050286415c2ed8141023241940dc930314ca3af208cc5910a9e000482b85db0766232c7ba4105811215ec3f880a52bfa062406a80130e8a206404582b102062bdc2b887cd07aa03840b28f0f2f06041428f8220820b0354985808a81c31b2475040d581aa02940a187450002129c83480891032038442782fc81ab15ec3f88745014a57f4044881901aa186c0828119000606a409ac84715d504162bd818901161fc404487451032029406a8135020a186c3a68001094e41a4afe8d87123e40bc0e6858b0d46209c2c9842a81ab0004253906901c25e0c6c380d4814b0f843a2808b0002129c3a980a50a8e0b4409b40a5811602240528c6c826f0ac41b740a581160224b06902f011602243a2881905622824961408b81121f1c04580a5026e0eac3fa86e10b19088600780010dba1b7c2dc861b044213847bc95df05f504de04480a512de022c00084a720ca1d1440c87550f8e1fd4aea830906c606e42068535016a0bfc7668eb1001e04dc74b436395de39cc50f8c591b1226a46c382551ea102962bd87450e9a06240458001094e41a4832808910321b84a8f8e152b2e209c6ab80032b8215a4b5f8aef0a6a04ec0dc8fc7014a276219ec6dd13221fd20d4c1a91a45057e3aa8745061200042538f511e463e3c7798af11c2102960e9815f1905022e04487550e8a022c19e87f52bfa0c240528eef0abe3b842be86c900023e3c7798e4b1c7902963aa87450112022c19e87f52bfa0c2440c8363260602943648397326e3b0a1b1d5fd03720294364855e867b0d8c36e833c86c715ec044874510321fc4ad395b9014a361c13a42fda0b20292045c08906c6022a16fc2db05be389a045c0890e8a206404584c715de038617e80a481171d1404488190af6000425387c70fe257141d685d11ce657c462a963300063852044c001094e02241d1808b0112) (q (ReplayFast.packedGroup 6 0x4ff40cd946d06660f9405193ad0239100e03a8e151aae0b441f480751c2a63ec28a8693318e5af42128d0507fa100c6748003073e184491484af1a4d01d616883e907fa100c212858f1c2a01d43478003073e10ac68290590c2248e2215ca7305e604ec09282f3065206cc1bf818080eb3854168842500ea341498c874f104d01d62c782d100ea0fa41fe8403084a33a432d8acf247a0e7c33a98250665109616883e9109e0ff220bd7712a325dcc25f440da822112c49d925f25b9100e64784131fd10ff664984131a690fa61688a5119a50b4642382d108360fa465243fb8d2e546a1f4c2d108362112168cc591086324c1688c5485ff0af417f43d7909e32021e7c59d0a064f721e1d3f701625444a8584da843b241c75141e7a63a1dd41eb83c310060f3c10e938d04fd023e04781e687af0f0c30d827e87870f0c40a43d18396073c07c8240878707049e489f5268e0f0c30d85f7003a4f6c21b8beb087a213498e87771a4631546528bbd07ae61221e1c3c3079f169429443b58c36000a1d9c46307f5099e3b7826687430e84122814b0939084610883ce876313d40ba886487570e9cac742198bea08ba0cac165295d0236046856712b21c0450093e104320654aa38c7c875315949f043a3aef206261dc818887370ad457b4385885e5d444098e14833b0e140ce9102872f2a4c1fe9034871336d46838c79084218ea1b2c76f06ca1fea1c1c4bd2a3212fa1b7c22f06ea36ca1b1c1430c410d660c686810a0e1612052d38701490d5e08485c1025d08367098991287d07062d281c0815b10fc056820c869728949b042ff8fca0bfa1a0c2bd089649e447f93a6867b49b40c684410f763a4219cd45517750cc641d8321906e33920f9d7e1009e07ca05dc653017507f666f884f1ab5053634085070f2202dca2d82bd0896063456b81151206241492d80eb11b624fc45585a306460534a0681fd052213a40b2890e861b0dd4a2093810c450c2e2d280c286130aec1b984191ca10bfe26486d71002167c28389a112fa55dc49d84030e650bf625c85890b0e350217dc9d714e10bdec61902a85df1e0c4b342e785920ce201ec4cb00790b7e962848484d30294952425f84d2097a099c41902650b6e05b904685a3105c2108c40856302dc46d893f281a1e9c190429b831a1f541b9841b0ff60da44d9873f305d09d621c849b0a2e1092135c2bd28861ee429840c78fca031a134c6890d1633ba12fcd150d0e33ea129c0f7276100060009554848b000475a422f800253d2114c001202d08860008e7a843f0004744421d8002284210ac0011415079e000856c83cb000417b41c5800253aa0e0c0012501030600080c08353000414d41a7800208ba0c4c001315905fe00097a482bf0004aa4414b80021732091c001024505060009668827b00041cd4137800250f2098c0012ad1049600089a6822f000408b410580024aba070c00125450356000875c818700043e540a782b61482052c0012d2d028e051901303ca07847fa40a3a09a45fa045c25306962eda044d15907d1021602483b4807f1f6c19840118c9e0042009c7db1bb500463ec8dce801f0a6409840018e8a1d4c00084a70026003c01f8067010a18a45778011038206cc0df88192606152c0454085807e003c00084a70ea61efc3a283d1048a021440c938b038206dc2a580a5260608843288aa2810b05fc01fc03f30ae021201fc00f007e061c0098001094e1d14080821f0c5206fc57740859b0e0214008800f0002129c37090691a9a2bbc0a181c1037e587c6c482ef1b9209b462f81a701110216007803f030e004400980010dba5174c9e82b10c52189cb3982af15de050c0e081bf2c3e021429582ef1c5a389c7158e310b2a0b7c1c48d570889021600084a70ea61d14009803f001e061c3148aef037e152c0e08d891032050cb0f8d8705620abcc9e801118be37240d39922807f021401f87bf07a2004405280e10d823e2a042cd870f7e0f44008800f0002129c5d0403fb0ae00440528d870f7e0f4400780130002129c3e386e11a9a0d648328383327e070c93f8e7318ee194c6384011826e3e3c0098e0e801f004c00084a70dba1b840088069009a013c2a2800f1db2651c76e8ad12bd209a44098ae10cbe0b44541400f8d9200440098245001e176c72d400f8026151402782290096003c026803f000200d47508f0b1eea3e3c0b2829509221bec10a885a8023004c00084a70dc20d5c008808505a214d457e80a715de028ca0986291cd60ac413481890b823b7474395e92b5231ca053c1832da9028e3648010810b004437080850e16030c5778143014e03540518dd50abd028e0008011014e0354712852b00260d5c04280c315de028c30185db0b7204946cd854f0296594476940d5814e028c6c38011010a030c57780010e8a1ac406a852b027a38fc40c97011b35035600886b1014e028c04280c315de050c09d8d870e160d5c3a286e101aa20646c481cd2c3e0e5c62f858b03ce09b408281a72c8215ac72a81dd1d2d03560098aef0c06176c2dc8001024a366c2a78569029659447bb40a780260d5c008808501862bbc05186030bb61b8436f813b005a050c6c385b90e8a56c40e280a70a9e20646c48397027a317c06a81a70d623b3209ec0130dba197c3288df704ea37c206ac7451032) (ReplayFast.packedGroup 6 0x1b543ff8315048e22da18ac129003618ac4b889b3062a50bc22ac31f07df196420d8364862b356418a834d9026360218ac37308364de2123c01b06e604a405e926d048e204c6c0841b062a0fba123c0bd0daa1ffc31585030ed6259c379824700220c7e22a8dd0848f1dac3ff86d50a06259c3be801b12be0dcc05e870b0fb6196420d83650c7a2b6c4dc89b7031e06449aa88eb285e1bbc1ca83911556371c254816d025e1c1c4438271048e214218ac3eb063e1c2c133d507025735e43868d7c825302f400d87db0daa1ffc1338e410b3a11b45488a8d179e32cc3b6825d06e6106415d8509069a4e5cc6e82e5053e04a4270809d025621cc1ca8a1d119223b4474818f26aa49b445b86ef2ace12ac42a886b062a15021a6c41906e609742ce870b0fb6234c475834d07220f4c3f487f51afd04a615d841906e609743b6859d0fb6219c42d8873118a14a4094853505ca234c468892311d60d34936839107ea1fa40c8807110c21504377886d095621422a0c6f904f514d6270809c8a530aec20c837304ba1db43ed8a1d1b52064404e45098e3635f2270c41900fa1424270446d84ce390400d87db0a2e11b2133c267058d145e12e84798ed60042236c65117be0c0623686b915950b1e675884f1af9099e00d87db0c56099c5ef81c91a0e374412e8659283626e446a9767184e0b34a3982c7031611e41c442678ed6006c13383011785099e3b5801b0a2e099c0088655095e1dac281838f153e253449b8dd70a59099e28b801b017a27cc4fb826717e210cc32a84af0a4b130c90742678caa12bc3b585030fb610843fd8267137226dc9aa8937129650bc29996fd0a26096c03e84f701d24d1228bc76b00360c0612e8010817b02f428b8300863f0c7c6754517909e33aa28ac67d2bc102f6180801b0fb6140c28a86550b1202f228ac3010c5611544218dd086030c046e644558392204c72043019afa167400d87db0a06195418084550d6602f2289c59d0caa12bc54f816f0b85006e63c851318ca322c32a93170d72006a289c6b518f22b2c63244e985760dcc25782351cde25d44b8846f303113862ce82bb06e628741fa8903120a4d5442e92590b8218f2265c4a724b106b625381ac88bf0ed43fb41c988be610c0e4445f9026117c4278d0088bf20dc201884f1a0e2ed43b086d50ffe117c59892df180a1e1415c946319da161c283898f2819117e22f89f4898f213c66044b98972213ca2c44b9908a329224dc84f197912469a3847a890b2fec4278bf68907120c59d844f194d120e2248443164d115e1f580c51622115a23fc59b0dae1f94733408f811e5bb2111c0c50446115a132c2c504c911e63358b5d16962a745bb42db8cea0b6a236cacb0d6a006a08bc1170246071a0e6c1cd10fa073a233c54f0cce11fa22dc44928ad013e027822e88af03149a98b3e888b213462b42f985f2347a21cc33119d510b61988d7c885733744278d5288530574a3740ad89fe02dc3c882bd10020d243b9946b015a23643dc9254880736bc4278cfe87fb115c92b439f8832065a09bc04b026d006600c839e8147006405142e780320b9a1f4c01911010f3e00c8540871700641c54181803206021afc01910ed094600c8ae2801b0064006424180322e7211ec0190479084600c8d4a83af006469d41478032321a09ac01913e101de00c864680d30064b60406780323072032c0192971013e00c8bd0809b00645af404b80322c62024c019105900b600c802c807b006403b401b8ed60f3a00cc0190aaa4d1c2ea813514d1006600c801b109e20dc53d401b948e2bca00cc019003600f454c825113b100f601e884f149a1a7c4e7403d809e01242ba884f1499006e033806503a60904026804f00922a6453489df108e4c74575401987d26344027801b00320124025803d028e013456e8a690cea08dc42386bf15d64d1c542858103ae45c47cd84c9156101360e983e900ce0194024804b00d226941b68dc318c6294c0018328807b00f42ea814707d26344032804d009201a42c3884f146e29844e78801268e5bec524836d1406398415e86bd1992611c52b403d828e00f4032804d009201a44ec8a69108e2bac9a396fb150a283c1b685811cc2123423291ce828f00f4c68806700ca01a412084030baa0ff426f821108ce1cbc1b6814706bd100e534884725e2137c57543fdb1a2013c02480690baa137c39783fd08064bc45364403a07a154c91143fda4361e8490e43e988b20fa201ec03d087a0fa201ec9a507fa210c01e43fd87fa28ea128c69f04a100f64d28429148228ec42489ff009a012451f840309be00f423c8a368853269420b8a13087e29ca20bc43d13e9100e032806906d90ff6507843f14d10fa61be933a828f019c0328069028e19b433383fd08060fa455a8a531589100e5588a5315810fa62c3871507d10ff6c688aaf14a62afa1f4c04f009248d42ab904887cb343c2148c2885a3142c168439f987a030a06ac779058a0352199c0b1166d0b463bc80d481471de406a82c90a2501d605a841100ea0f0c70a8693082d01d670a840327fa01d428a82d107d20ff42128ce918b20dcc40098fb0d261e646828d5700060e7c2cd8611014619342da93ef2036349c2578917246217ac87a40a385a210941f4807531f634141fe84031aae0e7c30880030d26))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c2ed85fb1e8613b42674069801a574cab782af0056092c0348399097904f614882951e2600347ab40c18db21b5425b82f50a3e5c247a3405d9c361b6c36c86d70daa01740ab8ecb1e9e04f495a80c1037e16e42e78efd1c5e3cfc13c852b118e246c25b4163842a4fd202ec05d1e5605f470d828d05260a6477e8ee50182091401e85cb0bea49d20abc05d1e56044c0298e1b0db61b6436b86d5027a4ad42dc85cb0b9e000479f8f3d08e2030477e8279118e231448d88ad096a281c02d8f430476074caa240c1878a030209ec17d1c3608bc0a1805f8bea188a02ece1b07460ef41dc83bf02ba0304bab836280a7386c36d86d700ba014c765816b02e605c40b28e751e963cac74a83b9077e030477e94d900ab1b6c36a805e80a7015c02e86db0dae014c7a5816f02d205d473a8e951e5606cc08983b9077e3abc77e8279118e21c402a405f870e0e9c0d040559c3606fc7a78e2f00fa0274b40851f1e7e052c9f7813c80a70154029805d0db61b6436b805f1d2a058c73a81571dfa09e446381b3048d055e0ab805f1d2a059c79581631cea015c02a80530db61b6436a83bb1e7a06cc0df8f4f1d5e38bc0f5810f00fa214442b886f11465a0404e81931e7e19542e78b5882af017c74a81671e56055c77e82a70479055e0b18e7500aa014c02e86db0db21b5c13c88c7119221fc0ab8e530402091e757810f10a601f4104c1bf1c5d055e0b18e7502ae02040f9c1b31d5d06861318ee482af074c02b805500a61b6c36c966510a63cf408782031d5d017e02b805d0db61b5c02f81d303fe08241038eaf1e7a394c04081571dfa09e44eb966482af017c0ae8e1b077e0f14795816d1cea0304a1596b680bf0154029805d0db61b6436b81571ca6017c083811b02263abc73a808102da214c79588c7077e058613c8efc80bf017c02e8e1b0db61b6436b95812a8a176c2fa8f43045e133c49688cd04f205820abc05f00ba386c36c86d701e6055cac095450bb617d47a1822f099e24b446681a102c33bf41df83c51e5603040b68e7482af017c02e81610db61b6436b80290042056c0ab811301a60c4c73a854f02da3cac1df8efd04ee233c49784cd1e860e6c1e541a18db61b5c13c419da63a1ddc5dd419189be205400e832882673a3c9248429080a128426e412b8b7a53da094c5b5005903262278132817b112c2838681031a4e3c3db87ab0f621ee4c6d40119c2a4d1c008409b8ffe289a03fc7ff0a0e0bba00dc83d063d0046094801100fe32fc00d83fd16b9006e03f842b002232fc00d812906fa1f6c335862b03923744ba6838880ff01fc51c812901360674409807f0caa167405e870b00360df4881818b034247f40648da103e6382470b409b8252204c03f801119b2026c4a69355126e633c66a409b80fe006c2ce86550252204c0088cd90192262c25787db0b8e170c0958935126e248c4dc809b285d04ae32a84af0ed6140c359852c819312bc3ed896512c621749aa894b137650bc2e3809b871e0d9203fc011025202f400d8cb3019201fc37180c90fb6204c6c0812b10ba26ec04d412b833a0324385837d07fa440c5a581a12f9235240f9812a8193195c1a6407f802232cc094801b0fb601fc4a589b70192204c04d8d8081931da42188d8080ff1f6c4098d810ed201fc3778923136e026e3fd842119d501fe2ce87db0b8e0e3c2178524802304a405e801b0fb618ac00886e5019226cc03f8d59102636046b4841b0ff501fe06489b3129224cc05e80110dce006c12d86e500660dcc09482d70fb6140c1f7827b0b3a1954a388a9f0a26170c29680e9071e13e40c8886310e2583c04d807f2e8d06464098afa819302f400886e700360964372803302520b5c4af80c90a06091c555826704f6196420d83ef07e218dc4dc818f0322168415f4267848e2aac00d80bd02520044064926d0dce0964372803306e60b5c3ed86d50ffe0a6c13388b70b42168c318862d04f6140c1b9841b07de0fd44dc82c1057f24dc42a852d0a6621cc074809a84cf2aac281895f0c561ecc18f865907de18f44dc818f032224dc296853309ee03a4133960e8537091c555801b017a04a400880c90a06257c37382590dca00cc1b982d70fb61b543ff862b0b3e0c7c45b865907de179c31e89b9092e063c0c8893710aa14b4299887301d2583a133c873122a215424b85510dee1342123c01b017a004409480c90fb6195418040c990260dcc3ed86d51ab2167493686e70dca095c3158d811ad2106c14d87fb169626dc4a585c301921cfc28383f51a9218ccc6b8d591b0235a46ae869b098648ca064c3730ffe167445b862b1ad2106c3fd89b70536257c385925306d2127c6ae80c912ce1bcc12340c99aba062c331860f16960af40648c16848f35e4a2786671a910326bbb815d24d603242904011817a1c2c12382bd0022099c60b4011862a257c12382bf05821cfc39c801b06e61f6c0088aab154e09ec32c841b07de26e44db935511d61bbc1ca8391095205b418e810d021618f218ec8572c2d09ee315831e848f006c31582470b3a10ac13d89b308a909ee123859d08561dac2818aa71556168c2d0801b06e602f43ed86d50ffe18ac9368967063e196420d8ad90ff60fd44db819111d62b0c1ca82a102da04bc44388c510a221ac37a831d04f5091e00d83730fb6) (ReplayFast.packedGroup 6 0x21427a84f91e8e3d5c03382b51e260f2416e8e2e810b1b6c36b800f1dfa09e436a800900be233c4b588cd1cea00c40238f3f02f601140028f4b00a6219406d835f1eae1fac391405f808e3cfc00483b9001e3bf470d86db0dae1b54089814b256a54a41c38ee5051e536a023c009077a3cf40bd800f1dfa00147a586db0db21b5c36a84f1008e39d40898085051e0a541488ee51eae3c4ca9485b9096a2484466827d06360b847294047800a3d2c2788009077a3cf40078efd00a61b6c36b85bf008e248448888cd112209e413e829106260c6c7898e5301ea13940b24009801e3bf40028f4b0db61b5c795829304f2231c48d80b91cea002479f84f1008d0026795800f1dfa0a4c36d86d704f2231c45e80b91cea03047729447000a3d2c467896b00be3d5c444887100a655bcae982d7005612fc25e85b90a3e02c40978e2f00120282060c6db0daa0e3413140b9800a3d2c79586db0dae003c77e829304f2233c4b5805f1eae231c43881771e9e1b0c76581b3037e3abc717802f01720acc1578f1311c23b9205cc6db0dae003c77e829304f2233402280051e9600f463380db07623d1a043c3a10471021636d86d7001e3bf413c88c7123600147a586d90daa00ce27884b50b763d3a007c0051e96386c36c86d70daa0efc1e28f2b006616e4007814b1e7e13c425a8921123224c4492805f1eae030c2d289b11e9e3d0c26785df1ea629d4034c6c31d95003e01983c71e7a0efc79583c5000a3d2c0298e75288e003c479898700be3d5c15498831dca0e3423b89c108e23c4c765817901fe00f202fc6d70daa1fbc15084f90e45003e73a85b91e56386c36a8889117a003c7728249018601242d28e751e963d3ca4e8eaf11c6021c0e84033878e3cf41df8f2b000a3d2c02986d70daa00cc7ab87ef054213e4391896b11f60f6c238846f1d963c4c0bc80ff12b5011e36c86d50b7e12d2019c3c51c36030c1e28e1b008e037c0198f1300be0aa41df8f2b010a3d1c0778068810b319c76580eb00d3030424e8f3e808f00cc789805f05520f1c79e83bf1e5600147a580530db21b5c2ed86011e86011c27584cf125a249447c89c1070e4ad473a803101725cfc7658c671e8d00ce068815b02ba05540338f4700d218042d78f430066038c0748e53010a38ba034c3c500d103461e28e1b01860f1470d811f01a200cc06fc9b11e85034670d80d11e8e03b40718ecb1ca6081c11040d181b60aa46338e4f1d96054c07280df1c5e394c1959614806700147a584eb008e017c1df8f2b00a6386c36d86d501823cfc10f82391dca4ad40198e7510c60e344fd40c1800a3d2c275804700a61b6436b86d5006a58bc03188f7125e244426784b50c2616fc1ec8e75070e4ad202fc2a9077e3cac1e280051e96386c0ab8299053a047c7728f1304920cb406880c10e6a05dc02f40d1800a3d2c2ff81551ea6019c3598f468183079409a84a280bf019c01e805d9e8e03fc3668eca800b017402f80051dfa0efc795944705324ab4772400580be001470d82930182062479540c185260a5479595ef1ead017e02f80051fb1017e06086db0dae017c77e8279119e24bc02e86d90bb617e40ae85fb1ea63d0cb5784d31e8e153c2ab8e53298e094c0e340c18db61b5c02f8efd04f2233c49786d90182176c2fc85fb1ea63d0cb5784d31e8e153c2ab96991ca5030636d86d700be3bf413c88c711120114002805d1cea00c40be8e1b0db2238c757810b10a601e4040807d1ca638bc079820701a248147a7817100520e042e08f3f0982189476f831113f901a670d80c280bf0f140028e1b018605f402f400580ba39d470d86db0dae16e40348ecb000a17240e280011e9e3caca238f3d02ae11c4764838d1dca030413c816f1dfa620c7ab40c1918e2224b358eaf042e1ac47a9400580d23b2c2dc805d1cea05f436d86d70daa3cfc00283bf02363bf40608279118e222448d975f140e041caa28f42800b3cac79f800502ae01a476585b91c361b6c36b80011e7a11c40b5817d00a61b5446388c5123623c450383db1e861f9ca7c41579c360a4c0b4400580d23b2c0be811f0bea48147a7811b1e560014146829d1e2609443638f46800b17d408f9205023616a43e480691d9616e402e8e75006205f402986d90daa055c25a891b12222244b35975f1d5e0014109886301be394a0abc6db09de13cc2738f471eae3d0c03383ed2d963c4c3818e531dfa63f418b86ed1d5d046e0e980691d9616e402e8e7502fa1b6c36c86d70daa0ef41df8f3d1dfa030413c88c71192222448d887f2cd65d7c25a8eaf0012016c10996651ca5030614682911e2609443688f4680d3017470d806928d2058a034c5b900ba39d40298e1b0db61b540ab8f57001a3c4c08d891101823cfc2e48069038a000477285371e563cf41c6826331a6270208dc1571eae16e402e8e751c361b5444888c302e23abc47185f502363cfc03481c51dca003c795411b823607fcaa28f4311c6176c36c86d70182139cb27415782ce16e402e8e7502de3cfc0608919122222440b889251d5e055c471417180a653920b7ce1b0db61b5c2e481c51e560a840b5c27902d33bf41e280c282cf16e402e8e7500a6386c36a88c7119e222445e891b125e030479f85c9038a3cac0078ee500d23d5c0ab88e302cb539475741578db2)) (q (ReplayFast.packedGroup 6 0x2e0048f3f006a01a42e7800b0a7a38ba005c0091e7e01a42e78183006a001474a80530daa002c789810304a2256c155805d1dfa3b9446388cd117a226cb1b8623070e176cb6981448017003402d80091e7e01a42e7802f006a0d1c0058f5709da3d0c24c96bd1e9e59e428f8f5300aa21bc02286b11d95015601a80091e7e0274b6b807d1ca60234757400b810201a40c186db0daa0154441800b007a021415788c71dca22f428e4055801a016c04080091e7e01a42e7802f006a001474a80430db61b6446688c1010a040407b8ecb1ca6003c03d805f115a002c43f8855020e5e4c02a8f2b090e0e72005c069010200d40808ecb00163d0c00780f71ca6002479f8e1b2d3e29c42ab8319062e3d4c79e8efd152a17c41e080c280bf00d40048f3f010201a4466808501ee394c03d88c10b9e00bc0028e950086386c36d86d910a2041cbc98055010d00360408069005e002479f8035000a3a5402180530db21b5c0068925118a017478980e710ca24c402f8f57010a0404765800b1e86019c267405f81021b5c36a805e80bb01a40c180350dae040c128895b05560172006c08100d200bc0048f3f000a3a5402180530dae1b544c2885b01ca039c7658f13001a08b47ab87e70e4502060048f3f00d2173c0c18035051a0944789829d052e3cac5028ee480d33d2c7a78069010238bc0f98047005e00d40028e9500861b6c36c810f00fa214c44a88bf03da07a47a9969b1ca502067a786c3037e3b2a023c5db006a002479f8005013e3a52017c03500123cfc018802f1cea38bc0df8ecb0102011c7a5409f8bc617947a983a91e8502062e7853c80cf176c54a4065800a3a5402180530db6043c01886d9063a0204729812f110e249403c86d71d8258c40e98f5330565b24031c54f09a63d0a01acf470d8a3d3a019c6db0db24eda004c0351e961b5436c8009006500d600486d90daa018c7a380671d9600d4259851f2e1100d60318f4700ce3b2c0c38101007a0a3401a8e7509e6139c0328f571e86231c1f4968f117a3cac0608ee480cf018c7a38067001f00140078e9480cf00d473a80051d2a02fc7a74063806a39d400486d90daa0bd42e08f4e80bf1e8c39040358db21b5400480351eae13cc02f403580121b6436a803500bf12cc25a865b1e9d00d60c186db0daa018427784e71e8e3d0c0338f1300163b2c0328101118e5a3c45e8ee504c20b74104400b800a3a54005800f83aa07740f08eaf1ca65cbc7a9400b8016394c07b9289001d002e0c180671e26001474a80350482393c795800b1df900d636d86d701fa38bc01a8efd062e0bec13b403581fa38bc0028e9500a600d42b2800e806b1c0cb9884e30056176c2938313047e0542004c035000a3a544908919119a21ec0048ecb00be018427884ef09e6139c7a58f471eae3d0c0318f13013e39d404280f701fa394c71781dd14e25a7c18983170a9e0d8477e409f9126001474a80430db61b6408480d110a2074c0ee80791402394a042c6db0dae060c727816080c7017c2798f5709de3d1c2788f4b122222440028e9500a6019c0c18e7506ae3d3a02fc0091d9624644498911006a001474a80a101be39d402f809f0171017e06f8e75006a244402f8f4b000a3a54021805300c60a340428f13053a0a7c14b8f2b1eae3b943f883a72bc502160028e950086014c488803500c60a3402f8f4b01be39d40c180091d96028448c8893124a1b6436b82511e8e021472980f515ee3d0cb4a84cd1ea6153cb9680b9832a3aba042c05f1e96037c73a8183123a21cc48c8925006a02e47a1808501f61e9471740b98db21b5c05c40df806a24440048ecb0142246444980d1800a587474a40b98aa61332050c0051d2a010c02981d503ba077c7578e531e7a2f4c78980eb00c60a741488f2b07763bf204fc0e5037238ba02fc0091d96011e3618f4e8013246401a804700123d2c2df80451ce9002649088cd00ca24744398911123200d40028e950086014c36d86d900be3d1c00480db01fe03cc07c80631e26394c717813d053a0a5c04f807b1dfa3cac77282d710a20eac0848e748013017c7a38187124223340328919124a00d40028e95010a3d0cb4a8f5300125a9a042c9111242001474a804300a61b5c57b828d00c603bc789895b05563bf42298ee480bf061c49088cd00ca011c2dc8919124a24c436b86d5020200f431496b7051a1f9c2ed8723044a3d5c02f8f4280cb1b5c27884ef09e6139c7a58f471eae3d0c0c3810100bf393cb47805d9dfa04847724047922222440028e95008e53dc73a4047923200d4022c0051d2a010c36d86d9037e06cc7178eaf00fa043c4284009800a3a5402186db0db208141078eaf1ca6043c004400f8d7a3d4a004c08110a100160028f4b001e3bf4004817b008e3cfc022828d052a0a447ab8f1300ca019c02e404580be39d4018800902f6003c77e8045000a3d2c02986db0db21b5c13c88cf118a23344978085055a028478980b91e8e13d4a9a88651c5e036c07680e315ee3b2c7298f43040e531c2a784cc8173040c1ea40a18012021415686db0dae003c77e8279118a22b402f8e7500620ef479e8045000a3d2c029973f1e8e319c1ea8ecb01fa03dc23a8e2f1ca6078c16940858db61b5c0078efd04f2231c45e80471e7e00240bd80051e961b5477280f105ae) (q (ReplayFast.packedGroup 6 0x9c077884d0fce4ba40508ca481df1f9c05080ee81e3141c45a40ef81e621344d1802701de565c1b988010fa233d468780f50d2e346407b8d2b01e2167c3ef837310021f443de9313006f00dcab340f78b3e1f7c36b89570bd903d642689a3004e03bcacb8cf501e6343c336861508320dcc3e893ed1a5603d49d68c0c81eb1e4440082ff08fe34641fd8d0281e7268cc23802681df21344098849177901f6401839107a601f4082843900961dd42a540bb84ba248c47582a4811f066c4084039803a2052013c7e70142213401380ef13461f444098bbd007234643ff808f1a1e1f7c2cf9843194a0dcc0c682bb08320fd411380bb1201023e04781a71949023e0e083710b4a34644098bbd1006063415d841907ea240c482935510ba3a8c6728ab30702012c0d698be80734f2465283731346009cc7d8cf50b4e03bc4018211134a030c0c581a3181a051c206851919ca12ecc5f402781de268c3e887e7109a009c6818d1910264f2430b8bbd194a106440083730072343c3ef86710b3603cc60684633036343c67a847f011e34aa079c44b080203c636a8d22807360cc6ab868f255660a46728cf5031610346064027909a009c30b8d02804f204c42680ef13461f9c1c38d03177a193c1848ca5086603c401c8fe12f7a563c95a98cd004e428a078c4332b3a28649e793c308b2505c1b5408f811e4eb2077c84d010903b60508d02818b0314075853b01d620ec0759843091503ae0508d18818b03ac16b80c51a2e0be44d280ed04ea0c9a076cdc11a31031607580c510c203b461689a5107637e2076c0eb018a3774385886110961c3c21395071bdd03ae075881317c903ae409884d177103a66308caf1ada00545e540e798ea2f6c6dc8015197903960508bea80cf1e0c03f806681c7004469440c9810a2ef465280c919e9037eac2956f0fe9037622184491625034e3c1878119f502ce059830281a3213c6304001877a02949bf8000818b21346f540c1909e37a205fc7e5005e1b041ad40bb8fbe167c39d8514817349dca1c40a1909206ac42780a110262efa050c84f01421e0c0d593c9194e611440082bb31ee315c69280b909fe4d1c67340b98daa1d9c23588b50f46248ca2640a184fe0284427853f2b2e33da050c27f0142213c67b980f1a35028642780b9194e06ac4098bbf05766114c7b8c571a4a0dcca1c8903268e028467340b9a79206aa056c0ad120625941ac40ad857a0ac2037c79b285201ba014c029027612fa048c0f32de20242053c0b10c0d028e4d2848480b31434c48405780ae016423940a191aa4d5436a82bb08324964a26939709261e7c291987c813f1b5425785030ed60aec2ce8801046a097401f89713192207c4b3409da4b2148c2494089aeae0224186408f900a118c92482892a0e5ecc6de97b1020a5b9201ec03d04821582046c0e706b9022e1a88d090cd23452042cb39011602140ac83b50a7d0216788853f1026022c0038837167e20543f989f508661c2c042408b811e023459a88131602022c5968b31013a25dc11a9845162902760458b2d166224e44a78c91249a2cbc6ab8b32811f2cf44218b38811b056459c408b9c0e2ce2043c7830135021621e81388103166c4d684c90c224b3a03ec37f307101ee9f6975c80f3031422b8b2a80d30eecaa14027aa4e46541c791f28043008401380a680cf26643d44065a61a241ca1c406385761074335818d24f602ec1fa885d0f5e26ec3b8406192ca25a4989826a80bf1374384405d90561a7cc20405b887a005202ac4ff10020af4a088791131d014e3bc808e808f1054056404581160f92021c0b1071501061ba8132806b206c11140338f82028a017c66708a1003e02083e6801b187c01e400b9be6334c08a8d9c801343348d385e52341001601a800b1cea00247a58047001a003c7658f4f0b7a001471781b500ca3aba002c0091e96002c73a8f4f0b7a00d4006800f1d9604040198047000a3a54084802f0086014c36d86d90dae04ac18e888700f201ec4928e531402018c069403383a600360028e95001639d408480091e96011c45f8895000a3a540058e75111200247a5812b1e9d002600480331ca65a6401a4009806a00cc72980f700123d0c0068e2f000a3a540058e75021200bc02186db0db21b5c2a785691ea617a42698927125a24bc42988cd113a01f44ce8e7d1d5e074c0fb8ecb023a3cf40c38313066e00f4c4c8efc806700247a1800d1c5e001474a800b1cea0424017803500861b6c36c86d701ba01ec42c8853119a249c02a854f00660114266800f1eae01847658279030e04047278efc80ab1b6436d80051d2a002c73a8109005e010c0068e2f00f6214c44a961d006a001474a802f001639d4084800d1c5e010c36c86db00f62154439800f1d962bb4b3e4009801a38bc0028e95001639d4084802f006a002479f80430db61b6424c96791ea6015426e85db00b6394c03d81f51579016e02e80091e7e12640068e2f006a59e47a9805509ba176c7a780051d2a03dc2c8851f00b6074c0f682531d5d01760068e2f006a002479f84992cf23d4c02a80e526423b2a02dc00b1cea001474a899d112a1ac44388ecb2d665bc47574055800a3a540058e75021200bc01a80430a9e159c72980dd00f607d401940458db21b5c27684cc801b00d400495bb1e7d) (ReplayFast.packedGroup 6 0xc243b980852b2e5bec6798c0b0cce4cc44b2896908464c4c01b8d20805b004c1b9880101ee00349a388130daa00b49668031057610643b6825d002a4a1421e957f12cd00c65d88bb514722eca016c62b002603dc00693471026355c96d805d0cc610f400a8bb115be2ed2009c0f7001a4d1c409802d00262eec5d88bb514722b7cc068bb2805b03dc0068051070e204c06f84df08ba658c018802c80a34d1c9e4980f194a00fe2c781908063204c64f92df04e900b689986c9231900ae9e48ca0802700349a380133086325a009c00d3086328428b8c9a801b003401582f7002602140168677001a00ac0289773279200fc260807300ae10e4018865b243248cc20c840a806300c46814073802602140168677001a00ac02893c910265f6c21c88370191015e0428677036e06f402b83030661015e2c79263060a49d42cb4051aee61dd49ae97490a1e54640de823080574d1c0188d19007e00b40098085001a204c1c386831a46339412e8651235209b4137802b004601cc25e8597016500fe05d802c806320dc016cd370026021401680f31a3e204c5e1800d070e34a412e803119d619442c4923d23523d742cb40319a5200b468f8813178629e40098085004e205c9ae8cab08220dcc15d943912064d5407c944c805b003417b93c919560dcc4098bc3057610640068d07005a062c1fa890326aa34dc3b38a79004e34a412e80f91c9900b6ba492ab2fb633ac68a8acf19f5004e0068013005a347cbff98250d2a066c6758d1519f65a2c5678d06805b0034016951b00260d12016c013005a60941a2402d801a004c0168d0919fa5ffc34a843909020cec2c7865b247900b600680130cde4d1c21c802d00621a541a24031815e163c91e865b19d900b656780ee8027004c409807100260144041802d24ba03dc531866903a6009c691841906e61db412e8057250900b6041805108320aec009866901ee00b41b98801001a1bc40458d0f0fc6167c0cb8c0d1a461b543ed825d006222cc01f88b711a6129c474849308c2026403e408b92fe186c2d284d90a71020e41b8012805b004c077801300a202ec41b934719ca027c691401390262f0c028800d01ee34dc04185b91a5202345e18d2904ba34dc3158387005a3454045859f002634c42028281172a0d9c137918e811b09743ed86d50ece106415d8a7906e6200467d80d301e2141c49188eb08d63ff4a268995072a0d3c1aa818f0e362bfa041c38701c5014604192e9195500b60ae98b4801b00b402892e9194a20dc0064083a792293a028d347001a204c038800d00a220dc691405188320aec1b9802d001a074c33180270fb6097402886f10fc2067c1cf883700ae23444748995072a05b406640578fc20e7c3c3825d0eda1f6c36a841905760dcc3fe89bf125649b44b388b714961bfc1fa8495022218d404181931142229447a885511ca21ac139808d11a6248c475944d132a0e54388816d00ae4ac2046c493011a4e5a028c02d001a0c84018c25d0fb61b5420c82bb06e61ff401380310f021e3c04e882100a223b445c8995072a04340b680cd11a6248ca26942f054204bca9e83da819b09743b6939731ba30d2028c25d0eda4d5446a80512899027612e876d08320aecc24956712064d5446a8051a4b24e5cc6e84ad053e0d74473872480631db436a841905761ff4018956712064d5446a809d131100c63b686d508320aec1b987fd03a6009c22680cd24da259c1fa85050a06140407d810b0326228447a8031064e28a414e805080630dcc20c82bb24da0fd40e9810b0326228447a825d004e00c456482a100a305b41ed403183a6042c0c988a11192228c018829f2942036c435805110ad03ee12e876d0fb60e546d488ed0a4604b206dc1d30216064c45288e5106e0d72066c25d0eda1f6c46888e9272e63744ca839502da20dc61a40bb902601c641b8bbc801b00b41c38d29001a341c0718d1f304a1a5468a8cfb319611f2006d3c901ee34dc4098bc31a5209743b687db14f200b4013838719560dcc20c80fb017616642d28d150d42004c69880cd124623aca269259072a0e4438d871d094e049c03882810bb2036c00640cd8f920aec469890105c60b941fa8b950132062c14280cd009102ee0168813178634dc65580fb1a3e106415d8373100209743b687db0daa02ec46982e3172a03c434d8d150b3e004c2028d3081e333ec06980f081f7106415d837310021db43ed86d50d2a066c2d380d32d5602ecc31402d902603f45e18d290fb64f2465583730576106408086a5005a0d0c2d380bb03166252016c1010d4a1aa407e8d15070e03dc9e48cab1a52204c5e180fb13a6166c0098d31050209bc0168ceb0986196c4a3402d9026200c3ba929103b6040c06185b30b6a127401692f90aca5232081c37f028e0b5426b92488203204c07e8bc3279232ac69480850202347c3468cfb03ce274c60d847c8203204c5e1841905760dcc69487db070e038ca1c85a5059d03f641b80fb902602145de8a671a6e009c69180fd0202329422d80fa820310cc547874b2af103f64098bbd004e4f2421e8a671a6e021465280fbb09a612407cc25d0eda1f6c15d841906e6240c480935511aa23ac92c939731ba26541ca84f3053a01c207bc02701c903d636b87870a6103ce33586771a3d03be41b8d02804f)))) (q (q (ReplayFast.packedGroup 6 0xe204cd347102620544fa8433087a213c0744097a5e200e2047c81300262eea046c00d0392126a041c039008e4d1c0418015102661140688815275e213c208843312d22e8c620931305764c22041c01501061944c2280d08107020cc228813109e2c6cacb96fb0b1e13ec02c836723c5020ec22848880d3204c21b814316da54841ee4015802a0034c2283d6802b0e1c00680c5102601cc06f8069001a004c0168083198a218400a8c2b011710f474d40839026003421992df06ce09d4b744073801a213c6fa4069909e2f8a023c83b00734d1c0068009308a313c332803918961844623931718a100e60048047308a01e462a8039268e002462a884918ae137c22f803503221fcc18289f5056a1e642b28068808f61140234065855653ca031c79905a100fe0048c5480471354173400d801a20dc006883b102a0024c3a400d801a023c9a3800d304a204c0328063007e01cc6c28d8f1a92184432d858f0546008c91c91e324ea1292039c00d304a019403189cb00ca018c01f80730546020c044c84f0859020e27f93df12b901cec2293c91026018c720406580c6003401f807919f610dcc12819b300e10e468a83791a52632c6834063adce0032011cbd706a6367a006d347001a008c0318ceb1a6e1d9401f80d319f601e405788132792001c5e18cab1a52341c40082bb0cb6101a031d845001a011e004833e804700fc0069347004600d600498450b1e064462a4023806a00369a3884f00466114039800d10264f24011827f1076019466a4023a5e2018c01f858f2792204cc228023001a064426f858f01d2011c4d28485175a0d9c11b83492291011e98e875f008e06745ea86d500aa01ee4d28b90808f01dc6358047134a2fd203bc0150025018e9e48813308a003401f84fb1c8e3ab4031802706e6559c54d926d00ee38cc0094077807e20ec15140639c8e10547564023b08a008c0319347001a00fc2c793c9102606445828b25163600545b8406381ee61142224023907601ea006c063082e4f240068023001201dc221807b82b22dfa03bc83b1655018e9e48417001a008c00484410892016e4278cd4806b205400480a130e90036006803f03521aa2011c063012d0036006843d007e4f24a10803500ee2064011828305961d0cbc4400d887a003441584330069003603d93ad086600340418085086e016a041c07b001a10dc031c05b00c601e203dc43d007e200c4158433006a01ec98c80830c8a00d421e803f0b321f242d681d92efa09c4044808b19f6110465d408b887a022c2208cbf1946330c26487e5258e053c96292708117097c68a8d3100f213243c483f8811310f4224844f169a002464c8c9d1876328c3c683fe8107021441d8803087a20ac219803f006a01ec98c8b5d0c8a2d5c3e485ad03b25df45b2827116f619b430882df258d01ee3ad874f0a361464c1a8147035e16d406140798012316a01fd80f00f200fcc22807a80fb20d462b407b867e316a03cd80f109e00fcc2280739076325201fc0f7301e4f244098695005a002401f807310762dfa039c441107601965f780151c0900d601a807880c7113c61d405b81ba2c7c2208c44801b009c0068483170611242208cd6807b19b473440019086211c4058e15000231543eb8373083600f468c824d267a565c232984b2fba611c67a931f0cc61df468782ff1a5500f64238843000231541b987d71016385415e96e7301e021467a844b0f2219d405b9449120624fca088ce5007a2b6408c8737177a63042ad403d908e210c2259449120624fca088ce50a1e19d432e86c91a0637f41a040019d6e202c70a806d1086211c189813106ea0f84a20803d2dce603c0d4805b0b4e02140008d030c4649d4b5b83cd0cba060c06b83af019663cc549403d908e210c036880b1c2a3adc0328e130e16298c68c803d25b64fb4c258cf51a5602144c1814c807b211c4218d190ca601b4a208e1307c2202c70a81310be200f45de8063267a119498f975d011100f6036880b1c2a384c1ba8073086a51a409f803c80e7510409885f107c249d42e58435288d0196709944106ea1044a34813f028600f431180e100f50176092838106fe060202dc8070352029495240578b3a1f743b982bb083e378c4818901120a49b446a894b10ba244c171898b0d6a1af424785c480a3004c004884f1076381201fd47b0011004e00993c9199600b6427800880270b5c1c383eb00260dec9ae40138576137c004881513ea10f46f18903120a24fc42e884f1ada004c2c78d950652007c6ec93af1bd25b9c5b8941108c630ca009c0091aae603c6ec93af0181002640980f7001a4d1c40a931d082210cc3a180091776338c65080370a0619441b982bb00ca5f74042400981ee00344fa843d102a10cc9a388130012163c0c88bbd002a3292004c00d00264c743a188270cc627d421e8815086610449a388131aae565cc7d808500122ec45dc8bab0f5a2eda004c0f7001a200c40995971aae029400998fb263a1d0c41389f5087a0e1c06f881508664d1c12e8015194a325c64e8c9f0006064432885650011004e07b800d1026004c0168037007e355cc07805d00b62ee201fc0f7001a00b401b8013268e204c4fa858f087a064400a8bbc806f4d1c68b980f007e348a016c013001a4d1c409802d1776340467182bb0cb6) (q (ReplayFast.packedGroup 6 0x12e2d8804b006501ae10e89ae803301bc7864017934a004e01d845900265184a2f882910564c7c0de81b7042e1e64194858f30ba5d743f9401388b220ac22c837d28ce0d9c06980172d621a3c00c946128be10440db801300d6032e05780ca8027150c04c82750ca6004a069c45928be20a40cc81a5307d006600c93bd081d03460eb8074819f30ac000803e819b00045864019859a4fca005c80702520062004c0090015032e004933c8193002425c4075801201d2062c009084900ee004803a804b002401240b5801202d2061c00904a9030600487628177002425840b380122942057c0091e21028e00498e6813f00245fe409d8012524a04cc0091725025e0048d26812b0024572408f80122f02046c00919d102260048c0e810b00246c640838012324a03ec0091a7101ee0048d2e80f300246544077801233e2039c00916f901c60048d1280d300246f0405b8012380a02cc0091b39015e0048c3680a3002469e40478012385a022c0091a6901060048cd2807f00246f940398012347201bc0091c1500d60048ae88063002421d402d80123162015c0091af5009e0048bec803f00246e5401b8012341200ac1cb030a0f42009c3970485004636286cb242d003670a8009a68e004c008801b09be355c2c780090c360ca2004c813002a00240068be30022004c00d8d5717aa199c5e58bdb15be2eea00dc813002a0024a194015805a00540048813109e2e6200ac0110026355c0049807086e001c19c884f102600340188bb8802700540048813176e213c5f04011802200244098071107600460048813320a2f0a004d845002a004401b8009003e003400d8027139609fc20a88030c36297c18593d9024e0dc4253884f192a004c0284027a792016a00fc009003e009c00a802b25e2137c30d8d57092100ae9e484c6804f007c0048015005600d40139807028601a49fa83dc804f213c5f5802718f500d600f80cf03ce0252015d31d308a1d0c413802b2fee079a015c9f5087a213c03b8c7a803f00240088015003e213c6d3401f802200246ab808d1d324bc420a802b006a007c9a384df08f500d600681c91026501c427843d01cd00ae9a3842b0b02137c0068403086e119c2c7884f0d3a07c48ae4009801200dc0088015007200ac0208007189a01e401f9347006901060048c4b00ae33f201cc01101da00540508038807f1a6404a4039900600fc10a8d0e806f004400a881b106e20ec13f802b9a0600fc5198d0e802709743ed8dba80234d1c009801125e2003407540138056004400a800d006e374c66280131aae51f2009c00d1a3210546b182fd0b1e004c409800d28fa137c01c83672392452400f888a807300344d2947c8027003468c841528fa123426f915d086e32042748012806f00440158015001a00dc1a98d0919c2327c40082bb0072010467898d51a2d00e60068353007100de0088015001a00dc4278d090073355c01c4037802200ac0068041006e213c6704041801a1e0c02c40378cb6163c0068813008a0d9c039884f193e0aec0238037008101ce0068059909e33c2022c9a5109e010600680388057004400a8041008a00aa023c7730b063c74203404590264b7c006836704ea137c4278dd31aae0ddc17e858f16d208dc8a4402b9026010496f83670022003413a83eb002a34246708d191812355c2c482b90f0a163c678802b1e3a6352020c011001a0104008883b00e5010668c8039906e347a008d3c90022010401c804510761f9c004804718a1011641d800900f900e6022827f008a0104008803900b23252020c045008220ec041807a808301140208a4f1955010602280110ee6167400a88030576020c68a843714ba61e41ef8835087a11344b28d1104d2301c07a80411a19020e022827f00af204c4018084808b004400a88131006020c26f89a5008a355cc23805900ae021611783e108124dfc19a40598a2e014202bc58f10260d9c27d805922921af43678ee3074a4c5c00f91c9082a3142022c9a50b7219444098045010a343c6608c292e9e10fc5b1805708ca0c3463d4085805a213c00194411899020e008859d01ca2124041896527565fb4978866b010a565c67a408380220224072884926aa1f3c04140898022039446b8617262e0284041d2f11a4501ee00a89e8808f1674c3c89631296259449b86690ca21f649ad84af08f25efc16c8a2b13a900e6427807880230044163883b0872004632793c9002a07f46ab8011192e336c96686672662339442e8ce30f061d02008c047279200442ce80390576105426f801503fa355c2c7884f18c2351421b97fb1c6a1a745a3404781424bc46724011a79200540fe804700124bc4004802d107635f46ab8013001221843b6830905760e1c42786d50b722d1c6a28c152a2a00443c6809a808f002401cc84f195d005601c804700f6257401c8047011201ec4098083320a00543ff93af0b3e259446a8813083e5d9c427808f278630e2044c03900f64d1c044408f97de3354702837310c20aec6ee86d50fb630e438595071c1a1f94bd788b711a6240447493972ace11bc4ca407b8072011c00a8083012e4f241c3808f013202749d7896512c625a49aa88d511d64c4c409809f0e161fd41e980a300f62eb2051c7db04ba5d9c51680a2813f0e1ca268a5500f7592c03d409d909e) (ReplayFast.packedGroup 6 0x2f401c4027804e00a4046402b8056004a00ac75905920b140274011806e60cc0208001000615fc01b80110652070c2d3851080230004020803f0c821a5c001857f006e005c19480110b4e1f2403a8015037e144200ac0150759010600080030afe00dc00b93f724ce01040db8011026202d2020c001000615fc194403f807e561c01b403f806e15fc00080032e9216cc01f81b5065d00fe1c1854c806f603c01b403b8f264f8a01bc21b000100d6acb80ca8053213c000401f845602c405380ab07c62e5c1738029079d006605883b50032007c18384db055a1fe200cc035076a08ac402838501621de407f8019006e073c179817f040608144174037816203fc00c88050ef204ec0d982e7061e4ab4155806506da052c2a68e59039900d61da822b100a02c43bc81d1022e010c173830f001201940a5950b0a9900be0dd81b3226a1b248cc402b801a1194065402790860002012c0130141007e3bc80b10a5d003e20880d0801700e403b937d00350026402806280030034004806d0026000422c80c8800300340048001134a0372004c05b003e01cc0128041001e00fc0058095006a0274023800900ae08cc013400988c6002200fc00908ca0032004c00b00120032007c02b008e007c0078073001619d4013402b803e003c33b8072803f0034005801f004f355c02c401f80161a3c2d6801f2b0e00aa00fc54f008a003c039823700161a3c2d6851f0b02163c8bc8091208e02dc9d68056801f6094005c00b004e00fc007819b00e5003e013803f001e007c0348689301e011a013c00f003e01a433d867d015e011a007c0250082007c005818b008a01a4017803f0b3e027402388052b2e1e640398441006e020c1b9841328ee0bc4a25833d120a229c4b888d111d22174ac5873f0a0600ac11b864f03f607e40a4817f0ef2009c02d8ddd143a265492c939709e6003a01bc03b013a011c0988025001600bc00f95971f06201409185b702861e640bf875f036201cc01f8041008a51a49b08411086a095c19e802711a20aec17183470132118c049402f801a603c00f4025802e003200fc00b031601140348059003e009402387e30d0a00bc01f859f064a112406f980300e500be00f81a50015009600f804508b200ba00fc0590016062c02280690082007c012803f0cf2141cac5896312d2217498989c7006e011c02480832c965bec02b404988ca01a409883f3014500de3f1878d0886208a012c19b0015007e00f8057134a003200fc045008201cc220805900d21a1c005818b017202dc3c882bd008e2fa401f823724f2525445480c511b604c402683230b661e4c037400b813a011c012803f001600dc029808300920164035805d003d01ae03484c90cda1f94022859b0c221f7404092bf0056254400b980100824b9c03940538016009401f809d008e603c026c0690262169c00f86110b3200dc02c866d1d3a1c2c709803a801700ec012803f00ba02740238025007e603c00580590106011404e8047004a00fc3c9981300e62694a2f8057013e010415e964b016e1e4448188db127e0c8ca0882710056017c2d992668017011404e8047004a00fc3c9981300e604c41d98c850b66015c04f8041057a012402c805f016e1e4413882870646002c46e8941282200ac05494410516418a024c09d008e0094c07803e804b0274023804500d218ac332803b00262694a2f846500ae0104039818d0092007c012943112d24c4ca2d964b0822020c1ef86232881012604e80470076004c232945f008202b4034859f00e601144d280570c7e01643cc8805014a01240418375026251041f083cd0b56172c143946926c20134114929a809300ec04e8047002610f4232945f008202b4034859f00e601144d280570c7e016496d8799031a0af4332880506e6104c035833d24b600ac46884fd00b65d9c013833300a6035425d8049028e4a0a056c06900e601144d28057057a201401b86d70fca02fc05280cd01060dcc20980ad0fb6016a066c9a506ea04c4a2083e1079a172c1a540bf831a01a4332862b008a007c012943112d24c4ca2d964b0822083404140b980821e3403486850fc6011422488231386497c96c89c51302074c40d83132c9602dc1ac8469010626d401f8271100e0764bab805b1d1e2facc498036815f565c03940ad9002167c05c402f909a2fac009ce9b01ce004c42180da802700244148799005e004c038884f01ad00be02c884f00ed004e98f80130fca3a6c07180e707d6002441487990efa20ac26480ad0d8a1b442c3802f019e011434b809f01a602dc2719163291e40da056d31f002613240738e9b01c60af41f588290efa20ac3318805015a02bc34b80d3089602dc2ae80e5127a24ec4a180752596497c42f89c9133e50543d18082815f00e4427803e815b132405f401380f6213c01b400980260324415869d1d3602b400480cd01a500260568013302220a43cc8e9b01ba00040228237001102b674d882b10521e6434e9811015e02b4421884f0111039e00980c8815b112c05640e381c60222056c84f1086022403b80ad007102f605e808880273a6c00940e5a54a510410c80a4816702cc02040e3909e0372070c02d011e097404b40df808e0114223805681bb509402b40db908e000460640d79a1e211c03440d3815e01ca037c27100bd))) (q (ReplayFast.packedGroup 5 0x44016801700f2023c003800f0142030c00d8039100a0634335821928624a944b283e1049e0dbc21e88db13260222002c0a1000a51040164009801e005c006880501621de421a8265018200243cd97f5026e012c0a09560801300dc00a8008800b005c0068005002600643cc86990a16002401980210046181200cc013000a005c03c8373000e006c3ee800f007201dc3c185070cce5fb42c38965127e1564262800b0d3a55f2005c00f007201dc33387830b0e141c003801b2fda259449f8559098a25a498989730186005c00680b10b3a01e4065800b031a0224161808b041626bc1fb84110e720e641a387a90e161bdcbf8807a8027001400b807906e6001c00d800f0072003440280c3006a004cacb815f019602240c697fd2885004e03b8071002e01e41b9800700361f740078801014200f4009807b27da11943514005800e006c1c3800f0072005c03c808f006202d43b382bb000a0c240659597010e01da008c387002e02d4018800500f2023c15d8767000e006c00780390612032ca8a9597011201dc3c2809a800f005c03c80a1000e00b41b98011004a297c04b81270032023c05a82b6803302841da8017001a004404b80250182001c01687db27b2129c374897911de297c093807906e60064208839307a602ea008c0070142005c0068071004e00640088017001e00e405083b5000e003403880270182025c36a822b00f201dc2838679003a161c063807b0f26017c956801f068e019c15e958d0111009e013801700f2023c15d8007016a00b41b980a1076a003c01c95970196025c0c69439143a240c093935509961762013c007002e02d4018800500f2023c15d8767005a003c01c8077003a01fc4b8944d012d003e00b800d014260cc0018027000e0494c7d92f705e6003c3f981ef037600bc1e180e0804f006c01389a50111009e050980f00ee004c21e8017001a6004065983300e219c4001807910020af4a20802d00ea1f741b9985b007a240c01d807a804b1c2c40280970e321c3403e807b0c360c2c3c98707076e1fe200ec70b0bb6027402880170006003404b870d00f608ac26e97f08023007400482ed05d2007a006c00d01660114021803f004a004401480cb0006009c3b284630112603c2c78077016e015472e8f7b01b20bac020851b2d5501160218029019600fc0138765008e118c0448039008a01e43c28060808f00fc0219840808b01c49d7803880871194012404180e2184400d40358cca199c3358035010900fe01f98291aae163c01f868f0b5a60dc00898470196213c06c807705b6022201fcd57004e1d9442798470196269401bc07900ee) (q (ReplayFast.packedGroup 1 0x3c01c80070036001400180c30022004c065818d0cd60024a18802d12d21f741b993130016510c0af808880270014c2380028023028401580050006) (ReplayFast.packedGroup 0 0x884f1086000c41b80508007201400b8079001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37805 : (runProg 6 (evenMask 217) (s37805,get4 s37805 0) p37805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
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
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h91 h96 h100 h110 h112 h114 h120 h122 h123
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37805 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 (R u53 Z3123 53) 57),Z6924,(R u1 Z6 1)⟩,⟨Z733,(R Z4202 u96 96),(R Z7719 u110 110),Z733⟩,⟨Z1484,(R Z5235 u96 96),Z1484,Z1484⟩,⟨Z2230,(R (R Z5857 u114 114) u120 120),Z2230,Z2230⟩⟩,⟨⟨(R u1 Z186 1),Z3386,Z7111,(R u1 Z186 1)⟩,⟨(R u91 Z952 91),Z4484,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1620,(R Z5393 u120 120),Z1620,Z1620⟩,⟨Z2416,(R Z6154 u110 110),Z2416,Z2416⟩⟩,⟨⟨(R u68 Z378 68),Z3593,Z7281,(R u68 Z378 68)⟩,⟨Z1120,(R Z4908 u96 96),Z1120,Z1120⟩,⟨(R u53 Z1877 53),(R (R Z5611 u96 96) u114 114),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2646,Z6414,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z586 68),Z3789,(R Z7483 u110 110),(R u68 Z586 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5054,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u48 Z2032 48),Z5707,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u53 Z2808 53),(R Z6660 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3229,(R Z6967 u110 110),(R u65 Z28 65)⟩,⟨Z749,Z4272,Z7784,Z749⟩,⟨Z1513,Z5269,Z1513,Z1513⟩,⟨(R (R Z2289 u100 100) u112 112),Z5962,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩⟩,⟨⟨(R Z253 u14 14),Z3445,Z7161,(R Z253 u14 14)⟩,⟨(R u4 Z990 4),Z4556,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1700 65),(R (R Z5515 u96 96) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2448 u112 112),(R Z6218 u110 110),(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u65 Z430 65),Z3639,Z7351,(R u65 Z430 65)⟩,⟨Z1153,(R Z4966 u96 96),Z1153,Z1153⟩,⟨Z1925,(R (R Z5638 u96 96) u114 114),Z1925,Z1925⟩,⟨Z2689,Z6474,Z2689,Z2689⟩⟩,⟨⟨(R u78 Z633 78),Z3835,(R Z7548 u110 110),(R u78 Z633 78)⟩,⟨Z1322,Z5080,Z1322,Z1322⟩,⟨(R u57 Z2100 57),Z5752,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 Z2876 64),Z6740,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u64 Z3277 64),(R Z7012 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z809 u96 96) u112 112),Z4416,Z7840,(R (R Z809 u96 96) u112 112)⟩,⟨Z1556,(R Z5336 u120 120),Z1556,Z1556⟩,⟨Z2334,Z6022,Z2334,Z2334⟩⟩,⟨⟨Z307,Z3495,Z7196,Z307⟩,⟨(R u53 Z1043 53),(R Z4636 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1763 u114 114),(R Z5555 u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6286,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R u78 Z479 78),Z3686,Z7423,(R u78 Z479 78)⟩,⟨Z1179,Z4991,Z1179,Z1179⟩,⟨Z1969,Z5655,Z1969,Z1969⟩,⟨(R u53 Z2736 53),Z6538,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z690 78),Z3881,Z7637,(R u78 Z690 78)⟩,⟨(R u91 Z1378 91),(R Z5125 u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2154,(R Z5779 u120 120),Z2154,Z2154⟩,⟨(R u121 Z2940 121),Z6824,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3341,Z7062,(R u4 Z157 4)⟩,⟨Z887,(R Z4452 u96 96),Z887,Z887⟩,⟨(R u91 Z1596 91),(R Z5359 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2365,Z6082,Z2365,Z2365⟩⟩,⟨⟨(R u4 Z340 4),Z3547,Z7235,(R u4 Z340 4)⟩,⟨Z1093,Z4704,Z1093,Z1093⟩,⟨(R Z1815 u100 100),(R Z5590 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6354,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z546,Z3735,Z7450,Z546⟩,⟨Z1209,(R Z5023 u114 114),Z1209,Z1209⟩,⟨Z2005,Z5682,Z2005,Z2005⟩,⟨(R u53 Z2754 53),Z6590,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z712,Z4122,Z7673,Z712⟩,⟨(R u91 Z1424 91),(R Z5161 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2195,(R Z5812 u120 120),Z2195,Z2195⟩,⟨(R u57 Z3010 57),Z6895,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 (R u117 Z3149 117) 121),Z6934,(R u1 Z12 1)⟩,⟨Z737,Z4222,(R Z7728 u110 110),Z737⟩,⟨Z1496,(R Z5239 u96 96),Z1496,Z1496⟩,⟨(R Z2239 u123 123),(R Z5862 u114 114),(R Z2239 u123 123),(R Z2239 u123 123)⟩⟩,⟨⟨(R u65 Z207 65),Z3413,Z7116,(R u65 Z207 65)⟩,⟨(R u91 Z961 91),Z4504,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u64 Z1624 64),(R Z5405 u114 114),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2420,Z6170,Z2420,Z2420⟩⟩,⟨⟨(R u1 Z389 1),Z3601,Z7295,(R u1 Z389 1)⟩,⟨Z1124,Z4923,Z1124,Z1124⟩,⟨(R u53 Z1891 53),(R Z5617 u96 96),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2665 u123 123),Z6430,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u68 Z592 68),Z3799,Z7502,(R u68 Z592 68)⟩,⟨Z1299,Z5061,Z1299,Z1299⟩,⟨(R u48 Z2044 48),(R Z5719 u114 114),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u53 Z2818 53),Z6678,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3259 u123 123) u128 128),(R Z6978 u110 110),(R u65 Z32 65)⟩,⟨Z754,(R Z4298 u120 120),Z7803,Z754⟩,⟨Z1531,(R Z5281 u120 120),Z1531,Z1531⟩,⟨(R (R Z2294 u100 100) u112 112),Z5978,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩⟩,⟨⟨(R u78 Z263 78),Z3464,Z7170,(R u78 Z263 78)⟩,⟨(R u68 Z1006 68),Z4586,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1718,(R Z5519 u96 96),Z1718,Z1718⟩,⟨(R Z2452 u112 112),Z6238,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨Z450,Z3645,Z7383,Z450⟩,⟨Z1160,Z4977,Z1160,Z1160⟩,⟨Z1939,(R (R Z5642 u96 96) u114 114),Z1939,Z1939⟩,⟨(R (R (R Z2713 u100 100) u114 114) u120 120),Z6486,(R (R (R Z2713 u100 100) u114 114) u120 120),(R (R (R Z2713 u100 100) u114 114) u120 120)⟩⟩,⟨⟨Z639,Z3841,(R Z7561 u110 110),Z639⟩,⟨Z1331,Z5087,Z1331,Z1331⟩,⟨(R u121 Z2117 121),Z5759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2882,Z6758,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u64 (R u48 Z3281 48) 64),Z7025,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u65 Z840 65),(R Z4424 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1563,(R Z5341 u96 96),Z1563,Z1563⟩,⟨(R Z2345 u110 110),Z6042,(R Z2345 u110 110),(R Z2345 u110 110)⟩⟩,⟨⟨Z321,Z3501,Z7200,Z321⟩,⟨(R u117 Z1059 117),Z4646,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1782,(R Z5572 u114 114),Z1782,Z1782⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6306,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨Z506,Z3707,Z7428,Z506⟩,⟨Z1184,Z5000,Z1184,Z1184⟩,⟨(R Z1974 u110 110),Z5662,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2740 117),Z6546,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z3886,Z7646,(R (R u78 Z700 78) u110 110)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5130,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2164,(R Z5783 u120 120),Z2164,Z2164⟩,⟨(R u121 Z2944 121),Z6833,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3355,Z7071,(R u68 Z162 68)⟩,⟨(R Z913 u114 114),(R (R Z4456 u96 96) u120 120),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1603 u96 96),Z5368,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u48 Z2404 48),Z6102,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u4 Z347 4),Z3563,Z7251,(R u4 Z347 4)⟩,⟨Z1104,(R Z4715 u120 120),Z1104,Z1104⟩,⟨(R u4 Z1825 4),(R Z5596 u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2581,Z6366,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z555 4),Z3741,Z7459,(R u4 Z555 4)⟩,⟨(R Z1231 u120 120),(R Z5032 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2012,Z5686,Z2012,Z2012⟩,⟨(R u53 Z2758 53),Z6610,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z716,(R Z4137 u96 96),(R Z7678 u110 110),Z716⟩,⟨(R Z1446 u96 96),(R (R Z5179 u114 114) u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2207,(R (R Z5824 u114 114) u120 120),Z2207,Z2207⟩,⟨Z3061,Z6904,Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3205 u110 110) u122 122) u128 128),Z6940,(R u1 Z18 1)⟩,⟨Z741,Z4242,(R Z7755 u110 110),Z741⟩,⟨Z1500,(R Z5246 u96 96),Z1500,Z1500⟩,⟨(R u48 Z2243 48),Z5868,(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩,⟨⟨(R u65 Z214 65),Z3420,(R Z7124 u110 110),(R u65 Z214 65)⟩,⟨(R u4 Z976 4),Z4511,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u1 Z1663 1),(R Z5412 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2440,Z6186,Z2440,Z2440⟩⟩,⟨⟨(R u1 Z405 1),Z3613,(R Z7303 u110 110),(R u1 Z405 1)⟩,⟨Z1128,Z4936,Z1128,Z1128⟩,⟨(R u117 Z1907 117),(R Z5622 u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2669,Z6450,Z2669,Z2669⟩⟩,⟨⟨Z619,Z3805,Z7512,Z619⟩,⟨Z1310,(R Z5069 u120 120),Z1310,Z1310⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5728 u120 120),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u53 Z2822 53),Z6702,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u64 Z3266 64),Z6990,(R u4 (R u1 Z37 1) 4)⟩,⟨Z758,Z4310,Z7809,Z758⟩,⟨Z1535,(R Z5298 u114 114),Z1535,Z1535⟩,⟨Z2308,Z5990,Z2308,Z2308⟩⟩,⟨⟨(R u78 Z274 78),Z3471,Z7180,(R u78 Z274 78)⟩,⟨(R u68 Z1013 68),(R Z4608 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1734,Z5530,Z1734,Z1734⟩,⟨(R u48 Z2458 48),Z6254,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z464,Z3658,Z7395,Z464⟩,⟨Z1164,(R Z4981 u96 96),Z1164,Z1164⟩,⟨Z1947,(R Z5646 u96 96),Z1947,Z1947⟩,⟨(R (R (R Z2718 u100 100) u114 114) u120 120),Z6510,(R (R (R Z2718 u100 100) u114 114) u120 120),(R (R (R Z2718 u100 100) u114 114) u120 120)⟩⟩,⟨⟨Z651,Z3868,Z7576,Z651⟩,⟨(R Z1339 u122 122),(R Z5115 u96 96),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2125 121),Z5765,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2920 57),Z6781,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3317,(R Z7032 u110 110),(R u4 Z144 4)⟩,⟨(R u65 Z851 65),(R Z4430 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1573,(R (R Z5346 u96 96) u114 114),Z1573,Z1573⟩,⟨(R u48 Z2350 48),Z6058,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z328,Z3527,Z7221,Z328⟩,⟨(R u117 Z1067 117),(R Z4676 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1790,(R Z5581 u120 120),Z1790,Z1790⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6318,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R Z518 u27 27),Z3718,Z7434,(R Z518 u27 27)⟩,⟨Z1196,Z5007,Z1196,Z1196⟩,⟨Z1982,Z5667,Z1982,Z1982⟩,⟨(R u117 Z2745 117),(R Z6554 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4080,(R Z7656 u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5142 u114 114),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5788,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z2950 57),Z6871,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3373,Z7079,(R u68 Z168 68)⟩,⟨Z917,(R Z4462 u96 96),Z917,Z917⟩,⟨Z1612,Z5374,Z1612,Z1612⟩,⟨(R u48 Z2408 48),Z6122,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u68 Z361 68),Z3581,Z7263,(R u68 Z361 68)⟩,⟨Z1110,(R Z4719 u120 120),Z1110,Z1110⟩,⟨(R u4 Z1833 4),(R Z5600 u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2613,Z6382,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z563 4),Z3775,Z7468,(R u4 Z563 4)⟩,⟨Z1235,(R (R Z5043 u114 114) u120 120),Z1235,Z1235⟩,⟨Z2023,(R Z5696 u114 114),Z2023,Z2023⟩,⟨(R u53 Z2762 53),Z6630,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z720,(R Z4176 u120 120),Z7691,Z720⟩,⟨Z1470,Z5192,Z1470,Z1470⟩,⟨Z2216,Z5830,Z2216,Z2216⟩,⟨Z3098,Z6910,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3209 u110 110) u122 122),Z6944,(R u65 Z24 65)⟩,⟨Z745,Z4258,(R Z7763 u110 110),Z745⟩,⟨Z1505,(R Z5262 u114 114),Z1505,Z1505⟩,⟨Z2266,Z5872,Z2266,Z2266⟩⟩,⟨⟨Z228,Z3427,(R Z7141 u110 110),Z228⟩,⟨(R u4 Z984 4),(R Z4540 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1689 65),(R Z5510 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2444,Z6202,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z422 65),Z3632,Z7338,(R u65 Z422 65)⟩,⟨Z1137,(R Z4946 u114 114),Z1137,Z1137⟩,⟨(R u117 Z1914 117),(R (R Z5628 u96 96) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2677,Z6466,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z628 78),Z3826,(R Z7527 u110 110),(R u78 Z628 78)⟩,⟨Z1316,(R Z5075 u96 96),Z1316,Z1316⟩,⟨Z2083,(R Z5741 u114 114),Z2083,Z2083⟩,⟨(R u117 Z2846 117),Z6725,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u64 Z3273 64),Z7003,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u48 Z778 48),Z4382,(R Z7833 u110 110),(R u48 Z778 48)⟩,⟨(R u78 Z1546 78),(R Z5309 u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2318,Z6006,Z2318,Z2318⟩⟩,⟨⟨Z302,Z3483,Z7190,Z302⟩,⟨(R u53 Z1027 53),Z4618,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1738,Z5540,Z1738,Z1738⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6270,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u78 Z472 78),Z3677,Z7408,(R u78 Z472 78)⟩,⟨Z1175,(R (R Z4987 u96 96) u120 120),Z1175,Z1175⟩,⟨Z1957,(R Z5650 u96 96),Z1957,Z1957⟩,⟨(R u53 Z2725 53),Z6526,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3877,(R Z7619 u110 110),(R u78 Z683 78)⟩,⟨(R u91 Z1370 91),(R Z5119 u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2136,(R (R Z5775 u114 114) u120 120),Z2136,Z2136⟩,⟨(R u57 Z2927 57),Z6791,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3325,Z7042,(R u4 Z153 4)⟩,⟨Z873,(R Z4437 u96 96),Z873,Z873⟩,⟨(R u91 Z1592 91),(R Z5350 u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2356,Z6070,Z2356,Z2356⟩⟩,⟨⟨Z333,Z3538,Z7230,Z333⟩,⟨Z1082,(R Z4690 u114 114),Z1082,Z1082⟩,⟨Z1805,Z5586,Z1805,Z1805⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6334 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z532,Z3726,Z7441,Z532⟩,⟨Z1203,(R Z5015 u114 114),Z1203,Z1203⟩,⟨Z1998,Z5671,Z1998,Z1998⟩,⟨(R u117 Z2750 117),Z6562,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z708,(R Z4108 u120 120),(R Z7663 u110 110),Z708⟩,⟨(R Z1418 u27 27),Z5149,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5803 u114 114) u120 120),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z2954 57),Z6884,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨Z175,Z3380,Z7089,Z175⟩,⟨(R Z941 u27 27),(R Z4467 u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u64 Z1616 64),Z5381,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2412,Z6138,Z2412,Z2412⟩⟩,⟨⟨(R u68 Z371 68),Z3586,Z7272,(R u68 Z371 68)⟩,⟨Z1116,Z4730,Z1116,Z1116⟩,⟨(R u4 Z1838 4),(R Z5606 u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2622,Z6402,Z2622,Z2622⟩⟩,⟨⟨(R u68 Z577 68),Z3783,Z7476,(R u68 Z577 68)⟩,⟨(R u121 Z1270 121),Z5048,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2027,Z5701,Z2027,Z2027⟩,⟨(R u117 Z2789 117),Z6646,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z728,Z4188,Z7703,Z728⟩,⟨Z1474,Z5223,Z1474,Z1474⟩,⟨Z2222,Z5836,Z2222,Z2222⟩,⟨(R (R Z3102 u122 122) u123 123),Z6915,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 (R u117 Z3136 117) 121),Z6926,(R u1 Z8 1)⟩,⟨Z734,(R Z4204 u96 96),Z7721,Z734⟩,⟨Z1485,(R Z5236 u96 96),Z1485,Z1485⟩,⟨Z2233,(R (R Z5858 u114 114) u120 120),Z2233,Z2233⟩⟩,⟨⟨(R u1 Z193 1),Z3388,Z7112,(R u1 Z193 1)⟩,⟨(R u91 Z954 91),Z4496,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u64 Z1621 64),Z5395,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2417,Z6158,Z2417,Z2417⟩⟩,⟨⟨(R u68 Z379 68),Z3594,Z7284,(R u68 Z379 68)⟩,⟨Z1121,Z4909,Z1121,Z1121⟩,⟨(R u53 Z1879 53),(R (R Z5613 u96 96) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2649,Z6418,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z587 68),Z3791,(R Z7484 u110 110),(R u68 Z587 68)⟩,⟨(R u121 Z1279 121),Z5055,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2033,(R Z5713 u120 120),Z2033,Z2033⟩,⟨(R u53 Z2809 53),Z6662,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3237,Z6972,(R u65 Z29 65)⟩,⟨Z751,Z4276,Z7785,Z751⟩,⟨Z1515,(R Z5273 u120 120),Z1515,Z1515⟩,⟨(R (R Z2290 u100 100) u112 112),Z5966,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩⟩,⟨⟨(R Z254 u14 14),Z3446,(R Z7163 u110 110),(R Z254 u14 14)⟩,⟨(R u68 Z999 68),Z4560,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1703 65),(R Z5516 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2449 u112 112),Z6222,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u65 Z431 65),Z3641,Z7356,(R u65 Z431 65)⟩,⟨Z1155,Z4967,Z1155,Z1155⟩,⟨Z1931,(R (R (R Z5639 u96 96) u114 114) u120 120),Z1931,Z1931⟩,⟨Z2690,(R Z6478 u110 110),Z2690,Z2690⟩⟩,⟨⟨(R u78 Z634 78),Z3837,(R Z7553 u110 110),(R u78 Z634 78)⟩,⟨Z1325,(R Z5084 u120 120),Z1325,Z1325⟩,⟨(R u57 Z2102 57),Z5753,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 Z2877 64),Z6742,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u64 (R u48 Z3278 48) 64),Z7022,(R u4 (R u1 Z90 1) 4)⟩,⟨Z811,Z4418,(R Z7843 u110 110),Z811⟩,⟨Z1557,Z5338,Z1557,Z1557⟩,⟨Z2336,Z6030,Z2336,Z2336⟩⟩,⟨⟨Z310,Z3496,Z7197,Z310⟩,⟨(R u117 Z1053 117),Z4638,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5558,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u48 Z2467 48),Z6294,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u78 Z485 78),Z3688,Z7424,(R u78 Z485 78)⟩,⟨Z1180,Z4994,Z1180,Z1180⟩,⟨(R Z1971 u110 110),(R Z5657 u114 114),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2737 117),Z6541,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3882,(R Z7639 u110 110),(R u78 Z692 78)⟩,⟨(R u91 Z1379 91),(R Z5126 u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2157,Z5780,Z2157,Z2157⟩,⟨(R u121 Z2941 121),(R Z6825 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3351,Z7066,(R u4 Z158 4)⟩,⟨Z888,(R (R Z4453 u96 96) u120 120),Z888,Z888⟩,⟨(R u91 Z1597 91),Z5361,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2401,(R Z6086 u110 110),Z2401,Z2401⟩⟩,⟨⟨(R u4 Z341 4),Z3548,Z7236,(R u4 Z341 4)⟩,⟨Z1098,Z4706,Z1098,Z1098⟩,⟨(R Z1816 u100 100),(R (R Z5592 u96 96) u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2572,Z6358,Z2572,Z2572⟩⟩,⟨⟨(R u4 Z548 4),Z3737,Z7454,(R u4 Z548 4)⟩,⟨Z1211,(R Z5025 u120 120),Z1211,Z1211⟩,⟨Z2007,(R Z5683 u120 120),Z2007,Z2007⟩,⟨(R u53 Z2755 53),Z6594,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z713,Z4126,(R Z7674 u110 110),Z713⟩,⟨(R u91 Z1429 91),(R Z5168 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2196,(R Z5813 u120 120),Z2196,Z2196⟩,⟨(R u57 Z3011 57),Z6899,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3158,Z6935,(R u1 Z13 1)⟩,⟨Z738,(R Z4230 u114 114),Z7730,Z738⟩,⟨Z1497,(R (R Z5241 u96 96) u114 114),Z1497,Z1497⟩,⟨(R Z2240 u123 123),(R Z5864 u120 120),(R Z2240 u123 123),(R Z2240 u123 123)⟩⟩,⟨⟨(R u65 Z208 65),Z3415,Z7120,(R u65 Z208 65)⟩,⟨Z966,Z4508,Z966,Z966⟩,⟨(R u64 Z1625 64),(R Z5407 u114 114),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2421,Z6174,Z2421,Z2421⟩⟩,⟨⟨(R u1 Z392 1),Z3602,Z7298,(R u1 Z392 1)⟩,⟨Z1125,(R Z4924 u96 96),Z1125,Z1125⟩,⟨(R u117 Z1900 117),(R (R Z5619 u96 96) u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2666,(R Z6434 u110 110),Z2666,Z2666⟩⟩,⟨⟨Z599,Z3800,Z7506,Z599⟩,⟨Z1300,Z5062,Z1300,Z1300⟩,⟨Z2053,(R Z5721 u120 120),Z2053,Z2053⟩,⟨(R u53 Z2819 53),Z6682,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3260 u123 123) u128 128),Z6979,(R u65 Z33 65)⟩,⟨Z755,(R Z4299 u120 120),(R Z7804 u110 110),Z755⟩,⟨(R u78 Z1532 78),(R Z5288 u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2295,Z5982,Z2295,Z2295⟩⟩,⟨⟨Z264,Z3465,Z7173,Z264⟩,⟨(R u68 Z1008 68),Z4587,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1720,(R Z5520 u96 96),Z1720,Z1720⟩,⟨(R u48 Z2455 48),Z6242,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨Z456,Z3647,(R Z7384 u110 110),Z456⟩,⟨Z1161,Z4978,Z1161,Z1161⟩,⟨Z1942,(R (R Z5643 u96 96) u120 120),Z1942,Z1942⟩,⟨(R (R (R Z2715 u100 100) u114 114) u120 120),Z6493,(R (R (R Z2715 u100 100) u114 114) u120 120),(R (R (R Z2715 u100 100) u114 114) u120 120)⟩⟩,⟨⟨Z641,Z3854,Z7567,Z641⟩,⟨(R Z1336 u122 122),(R Z5102 u96 96),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2119 121),(R Z5762 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2916 57),Z6767,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u64 Z3282 64),(R Z7027 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u65 Z843 65),(R Z4425 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1567,(R Z5342 u96 96),Z1567,Z1567⟩,⟨(R Z2346 u110 110),Z6046,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨Z322,Z3503,Z7209,Z322⟩,⟨(R u117 Z1062 117),Z4648,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1787,(R (R Z5573 u114 114) u120 120),Z1787,Z1787⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6309,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R Z514 u27 27),Z3710,(R Z7430 u110 110),(R Z514 u27 27)⟩,⟨Z1186,Z5001,Z1186,Z1186⟩,⟨(R Z1975 u110 110),Z5663,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2741 117),Z6549,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z3922 u96 96),(R Z7648 u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5134 u120 120),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2166,(R Z5784 u120 120),Z2166,Z2166⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6842,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3357,Z7074,(R u68 Z164 68)⟩,⟨(R Z914 u114 114),(R Z4457 u96 96),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1607,(R Z5369 u120 120),Z1607,Z1607⟩,⟨(R u48 Z2405 48),Z6110,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u4 Z351 4),Z3566,(R Z7253 u110 110),(R u4 Z351 4)⟩,⟨Z1105,(R Z4716 u120 120),Z1105,Z1105⟩,⟨(R u4 Z1827 4),(R Z5597 u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2582,Z6370,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z557 4),Z3756,Z7461,(R u4 Z557 4)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5034,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2014,(R Z5693 u114 114),Z2014,Z2014⟩,⟨(R u53 Z2759 53),(R Z6614 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z717,(R Z4138 u96 96),(R Z7682 u110 110),Z717⟩,⟨Z1447,(R Z5187 u120 120),Z1447,Z1447⟩,⟨Z2208,(R Z5825 u114 114),Z2208,Z2208⟩,⟨(R u64 Z3069 64),Z6905,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3206 u122 122) u128 128),Z6941,(R u65 Z20 65)⟩,⟨Z742,Z4248,Z7756,Z742⟩,⟨Z1501,Z5247,Z1501,Z1501⟩,⟨Z2245,(R Z5869 u120 120),Z2245,Z2245⟩⟩,⟨⟨(R u65 Z218 65),Z3422,Z7126,(R u65 Z218 65)⟩,⟨(R u4 Z978 4),Z4512,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u1 Z1666 1),(R Z5413 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2441,Z6190,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z415 65),Z3614,Z7304,(R u65 Z415 65)⟩,⟨Z1129,Z4938,Z1129,Z1129⟩,⟨(R u117 Z1909 117),(R Z5623 u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2670,Z6453,Z2670,Z2670⟩⟩,⟨⟨(R Z621 u14 14),Z3806,Z7516,(R Z621 u14 14)⟩,⟨Z1311,Z5071,Z1311,Z1311⟩,⟨(R (R Z2079 u100 100) u120 120),Z5731,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u117 Z2843 117),Z6716,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 (R u48 Z3267 48) 64),Z6995,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u48 Z765 48),(R Z4369 u96 96),(R Z7812 u110 110),(R u48 Z765 48)⟩,⟨(R u78 Z1536 78),(R (R Z5299 u114 114) u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2310,Z5994,Z2310,Z2310⟩⟩,⟨⟨Z277,Z3472,Z7182,Z277⟩,⟨(R u68 Z1015 68),Z4610,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1735,Z5531,Z1735,Z1735⟩,⟨(R u48 Z2459 48),Z6258,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R Z465 u14 14),Z3671,Z7399,(R Z465 u14 14)⟩,⟨Z1166,(R Z4982 u96 96),Z1166,Z1166⟩,⟨Z1949,(R (R Z5647 u96 96) u120 120),Z1949,Z1949⟩,⟨(R u53 Z2722 53),Z6514,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3873,Z7582,(R u78 Z679 78)⟩,⟨(R Z1340 u122 122),(R Z5116 u96 96),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2126 121),Z5766,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2921 57),Z6782,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3319,Z7034,(R u4 Z145 4)⟩,⟨(R u65 Z854 65),(R Z4432 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1574 u27 27),(R Z5347 u96 96),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u48 Z2351 48),Z6061,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z329,Z3530,Z7227,Z329⟩,⟨(R u117 Z1069 117),(R (R Z4678 u114 114) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1791,(R Z5582 u120 120),Z1791,Z1791⟩,⟨(R u48 Z2476 48),Z6322,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨(R u91 Z525 91),Z3719,Z7436,(R u91 Z525 91)⟩,⟨Z1197,(R Z5008 u120 120),Z1197,Z1197⟩,⟨Z1984,(R Z5668 u120 120),Z1984,Z1984⟩,⟨(R u117 Z2747 117),Z6557,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z705,Z4086,Z7657,Z705⟩,⟨Z1394,Z5143,Z1394,Z1394⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5792 u120 120),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z2951 57),Z6872,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3375,Z7080,(R u68 Z169 68)⟩,⟨Z921,(R Z4464 u96 96),Z921,Z921⟩,⟨(R u64 Z1613 64),(R Z5376 u114 114),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u48 Z2409 48),Z6126,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u68 Z365 68),Z3582,Z7266,(R u68 Z365 68)⟩,⟨Z1113,(R Z4720 u120 120),Z1113,Z1113⟩,⟨(R u4 Z1834 4),(R (R Z5602 u96 96) u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2618,(R Z6386 u110 110),Z2618,Z2618⟩⟩,⟨⟨(R u4 Z564 4),Z3778,Z7471,(R u4 Z564 4)⟩,⟨(R u57 Z1242 57),(R Z5044 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2024,(R Z5697 u114 114),Z2024,Z2024⟩,⟨(R u53 Z2763 53),Z6634,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z722,Z4185,(R Z7693 u110 110),Z722⟩,⟨Z1471,(R Z5195 u96 96),Z1471,Z1471⟩,⟨Z2217,(R Z5833 u120 120),Z2217,Z2217⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z6911,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3211,Z6953,(R u65 Z25 65)⟩,⟨Z746,(R Z4261 u96 96),Z7776,Z746⟩,⟨Z1507,Z5263,Z1507,Z1507⟩,⟨Z2271,Z5914,Z2271,Z2271⟩⟩,⟨⟨(R Z249 u14 14),Z3428,Z7143,(R Z249 u14 14)⟩,⟨(R u4 Z986 4),Z4542,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1692 65),(R Z5511 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2445,Z6206,Z2445,Z2445⟩⟩,⟨⟨(R u65 Z424 65),Z3633,(R Z7339 u110 110),(R u65 Z424 65)⟩,⟨Z1146,(R Z4948 u120 120),Z1146,Z1146⟩,⟨(R u117 Z1917 117),(R Z5629 u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2678,Z6470,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z629 78),Z3829,(R Z7535 u110 110),(R u78 Z629 78)⟩,⟨Z1317,Z5076,Z1317,Z1317⟩,⟨(R u57 Z2086 57),Z5745,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2847 117),Z6733,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u64 (R u48 Z3274 48) 64),(R Z7005 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z779 u14 14),(R Z4408 u120 120),Z7834,(R Z779 u14 14)⟩,⟨(R Z1548 u96 96),(R Z5327 u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2319,Z6010,Z2319,Z2319⟩⟩,⟨⟨Z303,Z3488,Z7191,Z303⟩,⟨(R u53 Z1032 53),(R Z4626 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1743,Z5541,Z1743,Z1743⟩,⟨(R u48 Z2463 48),Z6274,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u78 Z473 78),Z3682,Z7411,(R u78 Z473 78)⟩,⟨Z1176,(R Z4988 u96 96),Z1176,Z1176⟩,⟨Z1962,(R Z5651 u96 96),Z1962,Z1962⟩,⟨(R u53 Z2731 53),Z6528,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3878,Z7621,(R u78 Z684 78)⟩,⟨(R u91 Z1372 91),(R (R Z5121 u96 96) u114 114),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2147,(R Z5776 u114 114),Z2147,Z2147⟩,⟨(R u57 Z2928 57),Z6798,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3327,Z7047,(R u4 Z154 4)⟩,⟨Z879,(R Z4438 u96 96),Z879,Z879⟩,⟨Z1593,(R Z5351 u96 96),Z1593,Z1593⟩,⟨(R u48 Z2359 48),Z6074,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z334,Z3540,Z7232,Z334⟩,⟨Z1087,(R Z4693 u120 120),Z1087,Z1087⟩,⟨Z1808,(R Z5587 u96 96),Z1808,Z1808⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6338,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u91 Z535 91),Z3727,Z7442,(R u91 Z535 91)⟩,⟨Z1205,(R Z5017 u120 120),Z1205,Z1205⟩,⟨Z2001,(R Z5676 u120 120),Z2001,Z2001⟩,⟨(R u117 Z2751 117),Z6570,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z709,Z4110,Z7665,Z709⟩,⟨(R Z1419 u27 27),(R Z5153 u120 120),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2189,(R Z5804 u114 114),Z2189,Z2189⟩,⟨(R u57 Z2955 57),Z6885,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3382,Z7105,(R u1 Z176 1)⟩,⟨(R Z942 u27 27),(R Z4468 u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1617,(R Z5386 u120 120),Z1617,Z1617⟩,⟨Z2413,Z6142,Z2413,Z2413⟩⟩,⟨⟨(R u68 Z372 68),Z3587,Z7278,(R u68 Z372 68)⟩,⟨Z1117,Z4731,Z1117,Z1117⟩,⟨Z1839,(R Z5607 u96 96),Z1839,Z1839⟩,⟨Z2623,Z6406,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z580 68),Z3784,Z7477,(R u68 Z580 68)⟩,⟨(R u121 Z1271 121),Z5050,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2028,(R Z5703 u120 120),Z2028,Z2028⟩,⟨(R (R Z2805 u114 114) u120 120),Z6653,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨Z729,Z4190,Z7706,Z729⟩,⟨Z1475,(R Z5231 u120 120),Z1475,Z1475⟩,⟨Z2224,(R (R Z5853 u114 114) u120 120),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6917,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 (R u117 Z3142 117) 121),(R Z6928 u110 110),(R u1 Z9 1)⟩,⟨Z735,Z4206,(R Z7723 u110 110),Z735⟩,⟨Z1487,(R Z5237 u96 96),Z1487,Z1487⟩,⟨(R Z2236 u123 123),(R (R Z5859 u114 114) u120 120),(R Z2236 u123 123),(R Z2236 u123 123)⟩⟩,⟨⟨(R u65 Z202 65),Z3390,(R Z7114 u110 110),(R u65 Z202 65)⟩,⟨Z956,(R Z4500 u120 120),Z956,Z956⟩,⟨(R u64 Z1622 64),(R Z5403 u114 114),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2418,Z6162,Z2418,Z2418⟩⟩,⟨⟨Z384,Z3595,(R Z7287 u110 110),Z384⟩,⟨Z1122,(R Z4917 u120 120),Z1122,Z1122⟩,⟨(R u53 Z1881 53),(R Z5615 u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2660 u123 123),Z6422,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u68 Z589 68),Z3793,Z7486,(R u68 Z589 68)⟩,⟨(R u121 Z1280 121),Z5057,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2035 48),Z5716,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u53 Z2810 53),Z6666,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3257,Z6973,(R u65 Z30 65)⟩,⟨Z752,Z4293,(R Z7787 u110 110),Z752⟩,⟨Z1518,Z5275,Z1518,Z1518⟩,⟨(R Z2292 u100 100),Z5970,(R Z2292 u100 100),(R Z2292 u100 100)⟩⟩,⟨⟨(R u78 Z256 78),Z3447,Z7165,(R u78 Z256 78)⟩,⟨(R u68 Z1002 68),Z4584,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1706,(R (R Z5517 u96 96) u120 120),Z1706,Z1706⟩,⟨(R Z2450 u112 112),Z6226,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨Z436,Z3642,Z7364,Z436⟩,⟨Z1157,(R Z4975 u120 120),Z1157,Z1157⟩,⟨Z1935,(R (R Z5640 u96 96) u114 114),Z1935,Z1935⟩,⟨Z2691,(R Z6480 u110 110),Z2691,Z2691⟩⟩,⟨⟨(R u78 Z635 78),Z3839,Z7555,(R u78 Z635 78)⟩,⟨Z1326,Z5085,Z1326,Z1326⟩,⟨(R u121 Z2112 121),(R Z5755 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2878,Z6749,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u64 Z3279 64),(R Z7023 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u1 Z814 1),(R Z4421 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1561,Z5339,Z1561,Z1561⟩,⟨(R Z2342 u110 110),Z6034,(R Z2342 u110 110),(R Z2342 u110 110)⟩⟩,⟨⟨Z315,Z3498,(R Z7198 u110 110),Z315⟩,⟨(R u117 Z1056 117),Z4640,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1765,(R Z5562 u120 120),Z1765,Z1765⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6298,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨Z490,Z3689,Z7425,Z490⟩,⟨Z1181,(R Z4996 u114 114),Z1181,Z1181⟩,⟨(R Z1972 u110 110),(R Z5659 u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2738 117),Z6542,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3884,Z7641,(R u78 Z695 78)⟩,⟨(R u91 Z1381 91),Z5127,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2159,Z5781,Z2159,Z2159⟩,⟨(R u121 Z2942 121),Z6826,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3352,Z7069,(R u68 Z160 68)⟩,⟨Z895,(R (R Z4454 u96 96) u120 120),Z895,Z895⟩,⟨(R u91 Z1598 91),Z5362,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u48 Z2402 48),Z6090,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u4 Z345 4),Z3550,Z7242,(R u4 Z345 4)⟩,⟨Z1101,(R Z4713 u120 120),Z1101,Z1101⟩,⟨Z1817,(R (R Z5594 u96 96) u120 120),Z1817,Z1817⟩,⟨Z2573,Z6361,Z2573,Z2573⟩⟩,⟨⟨(R u4 Z551 4),Z3738,Z7455,(R u4 Z551 4)⟩,⟨(R Z1229 u96 96),Z5028,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2008,Z5684,Z2008,Z2008⟩,⟨(R u53 Z2756 53),Z6602,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z714,Z4127,Z7675,Z714⟩,⟨(R u91 Z1430 91),Z5169,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2198,Z5814,Z2198,Z2198⟩,⟨(R u57 Z3013 57),Z6901,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 Z3174 64),Z6937,(R u1 Z14 1)⟩,⟨Z739,(R Z4238 u120 120),Z7735,Z739⟩,⟨Z1498,(R (R Z5243 u96 96) u120 120),Z1498,Z1498⟩,⟨(R Z2241 u123 123),(R Z5865 u120 120),(R Z2241 u123 123),(R Z2241 u123 123)⟩⟩,⟨⟨(R u65 Z212 65),Z3417,Z7122,(R u65 Z212 65)⟩,⟨Z970,Z4509,Z970,Z970⟩,⟨(R u64 Z1626 64),Z5409,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2438,Z6178,Z2438,Z2438⟩⟩,⟨⟨(R u1 Z396 1),Z3603,Z7299,(R u1 Z396 1)⟩,⟨Z1126,(R Z4933 u120 120),Z1126,Z1126⟩,⟨(R u117 Z1903 117),(R Z5620 u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2667,Z6438,Z2667,Z2667⟩⟩,⟨⟨Z615,Z3801,(R Z7508 u110 110),Z615⟩,⟨Z1302,Z5064,Z1302,Z1302⟩,⟨Z2060,Z5723,Z2060,Z2060⟩,⟨(R u53 Z2820 53),(R Z6690 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3261 u128 128),Z6980,(R u65 Z34 65)⟩,⟨Z756,(R Z4300 u120 120),Z7805,Z756⟩,⟨Z1533,Z5289,Z1533,Z1533⟩,⟨Z2296,Z5986,Z2296,Z2296⟩⟩,⟨⟨(R u78 Z268 78),Z3469,Z7176,(R u78 Z268 78)⟩,⟨(R u68 Z1010 68),(R Z4600 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1724,Z5521,Z1724,Z1724⟩,⟨(R u48 Z2456 48),Z6246,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z461 u14 14),Z3649,Z7385,(R Z461 u14 14)⟩,⟨Z1162,(R Z4979 u96 96),Z1162,Z1162⟩,⟨Z1945,(R Z5644 u96 96),Z1945,Z1945⟩,⟨(R (R Z2716 u100 100) u114 114),Z6494,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨Z644,Z3861,Z7572,Z644⟩,⟨(R Z1337 u122 122),(R Z5111 u120 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2121 121),Z5763,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2917 57),Z6773,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u64 (R u48 Z3283 48) 64),Z7028,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u65 Z845 65),(R Z4428 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1568,(R Z5343 u96 96),Z1568,Z1568⟩,⟨Z2347,Z6050,Z2347,Z2347⟩⟩,⟨⟨Z323,Z3505,(R Z7211 u110 110),Z323⟩,⟨(R u117 Z1064 117),(R Z4673 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1788,(R Z5575 u114 114),Z1788,Z1788⟩,⟨(R u48 Z2472 48),Z6310,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨Z515,Z3712,Z7431,Z515⟩,⟨Z1191,Z5003,Z1191,Z1191⟩,⟨(R Z1976 u110 110),Z5664,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2742 117),Z6550,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4058,Z7650,(R (R u78 Z702 78) u110 110)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5136,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2171,(R Z5785 u120 120),Z2171,Z2171⟩,⟨(R u57 Z2948 57),Z6860,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3359,Z7076,(R u68 Z165 68)⟩,⟨(R Z915 u114 114),(R Z4460 u96 96),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1609,Z5370,Z1609,Z1609⟩,⟨(R u48 Z2406 48),Z6114,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u4 Z352 4),Z3568,Z7259,(R u4 Z352 4)⟩,⟨Z1107,(R Z4717 u120 120),Z1107,Z1107⟩,⟨(R u4 Z1828 4),(R Z5598 u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2583,Z6374,Z2583,Z2583⟩⟩,⟨⟨(R u4 Z560 4),Z3758,Z7462,(R u4 Z560 4)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5035,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2018,(R (R Z5694 u114 114) u120 120),Z2018,Z2018⟩,⟨(R u53 Z2760 53),Z6618,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z718,Z4169,(R Z7683 u110 110),Z718⟩,⟨Z1450,(R Z5188 u120 120),Z1450,Z1450⟩,⟨Z2210,(R Z5826 u114 114),Z2210,Z2210⟩,⟨(R u64 Z3070 64),Z6908,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3207 u110 110) u122 122) u128 128),(R Z6942 u110 110),(R u65 Z21 65)⟩,⟨Z743,Z4250,Z7757,Z743⟩,⟨Z1502,(R Z5254 u120 120),Z1502,Z1502⟩,⟨(R u48 Z2248 48),(R Z5870 u120 120),(R u48 Z2248 48),(R u48 Z2248 48)⟩⟩,⟨⟨(R u65 Z219 65),Z3424,Z7131,(R u65 Z219 65)⟩,⟨(R u4 Z980 4),Z4524,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u1 Z1677 1),(R Z5414 u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2442,Z6193,Z2442,Z2442⟩⟩,⟨⟨(R u65 Z418 65),Z3620,Z7314,(R u65 Z418 65)⟩,⟨Z1134,(R Z4939 u96 96),Z1134,Z1134⟩,⟨(R u117 Z1911 117),(R Z5624 u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2671,Z6454,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z626 78),Z3808,(R Z7518 u110 110),(R u78 Z626 78)⟩,⟨Z1313,Z5072,Z1313,Z1313⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z5739 u114 114) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u117 Z2844 117),Z6719,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u64 (R u48 Z3270 48) 64),(R Z6997 u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨Z766,(R Z4370 u96 96),Z7821,Z766⟩,⟨(R u78 Z1543 78),(R Z5307 u120 120),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2313,Z5998,Z2313,Z2313⟩⟩,⟨⟨Z281,Z3477,(R Z7184 u110 110),Z281⟩,⟨(R u68 Z1016 68),Z4612,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1736,(R Z5536 u114 114),Z1736,Z1736⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6262,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R Z466 u14 14),Z3674,Z7401,(R Z466 u14 14)⟩,⟨Z1169,(R (R Z4985 u96 96) u114 114),Z1169,Z1169⟩,⟨Z1950,(R (R Z5648 u96 96) u120 120),Z1950,Z1950⟩,⟨(R u53 Z2723 53),(R Z6518 u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3875,Z7586,(R u78 Z680 78)⟩,⟨(R u91 Z1368 91),(R Z5117 u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 Z2128 121),Z5767,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2922 57),Z6787,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3321,Z7037,(R u4 Z149 4)⟩,⟨Z859,(R Z4433 u96 96),Z859,Z859⟩,⟨(R u91 Z1590 91),(R (R Z5348 u96 96) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2353,Z6062,Z2353,Z2353⟩⟩,⟨⟨Z330,Z3531,Z7228,Z330⟩,⟨Z1070,(R (R Z4680 u114 114) u120 120),Z1070,Z1070⟩,⟨Z1802,(R Z5583 u120 120),Z1802,Z1802⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6326,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u91 Z529 91),Z3721,Z7438,(R u91 Z529 91)⟩,⟨Z1198,Z5010,Z1198,Z1198⟩,⟨Z1986,Z5669,Z1986,Z1986⟩,⟨(R u117 Z2748 117),Z6558,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z706,Z4092,Z7658,Z706⟩,⟨Z1407,(R Z5144 u120 120),Z1407,Z1407⟩,⟨(R Z2186 u122 122),Z5793,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2952 57),(R Z6874 u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3376,Z7083,(R u68 Z171 68)⟩,⟨(R Z938 u27 27),(R Z4465 u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1614,(R Z5378 u120 120),Z1614,Z1614⟩,⟨(R u48 Z2410 48),Z6129,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u68 Z366 68),Z3583,Z7267,(R u68 Z366 68)⟩,⟨Z1114,Z4724,Z1114,Z1114⟩,⟨(R u4 Z1836 4),(R (R Z5604 u96 96) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2620,Z6390,Z2620,Z2620⟩⟩,⟨⟨(R u4 Z566 4),Z3780,Z7474,(R u4 Z566 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5045 u114 114),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2025,(R Z5698 u120 120),Z2025,Z2025⟩,⟨(R u117 Z2787 117),(R Z6638 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z723,Z4186,Z7699,Z723⟩,⟨Z1472,(R Z5204 u120 120),Z1472,Z1472⟩,⟨Z2219,(R Z5834 u120 120),Z2219,Z2219⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z6912,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3221 64),Z6964,(R u65 Z26 65)⟩,⟨Z747,(R Z4262 u96 96),Z7780,Z747⟩,⟨Z1509,(R Z5264 u120 120),Z1509,Z1509⟩,⟨Z2278,Z5954,Z2278,Z2278⟩⟩,⟨⟨(R Z250 u14 14),Z3430,Z7146,(R Z250 u14 14)⟩,⟨(R u4 Z987 4),Z4550,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1694 65),(R Z5512 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2446,Z6210,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z427 65),Z3635,Z7340,(R u65 Z427 65)⟩,⟨Z1147,Z4950,Z1147,Z1147⟩,⟨Z1919,(R Z5630 u96 96),Z1919,Z1919⟩,⟨Z2679,Z6471,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z631 78),Z3830,Z7540,(R u78 Z631 78)⟩,⟨Z1319,Z5077,Z1319,Z1319⟩,⟨(R u57 Z2089 57),(R Z5748 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2848 117),Z6734,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u64 Z3275 64),Z7007,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u78 Z785 78),Z4410,(R Z7837 u110 110),(R u78 Z785 78)⟩,⟨Z1553,Z5329,Z1553,Z1553⟩,⟨Z2320,(R Z6014 u110 110),Z2320,Z2320⟩⟩,⟨⟨Z304,Z3489,Z7193,Z304⟩,⟨(R u53 Z1038 53),(R Z4628 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5547 u120 120),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u64 (R u48 Z2464 48) 64),(R Z6278 u110 110),(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨Z476,Z3683,Z7415,Z476⟩,⟨Z1177,(R Z4989 u96 96),Z1177,Z1177⟩,⟨Z1963,(R Z5652 u96 96),Z1963,Z1963⟩,⟨(R u53 Z2732 53),Z6533,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3879,Z7633,(R u78 Z686 78)⟩,⟨(R u91 Z1373 91),(R (R Z5123 u96 96) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2149,(R Z5777 u114 114),Z2149,Z2149⟩,⟨(R u57 Z2929 57),Z6821,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3337,Z7051,(R u4 Z155 4)⟩,⟨Z882,(R (R Z4445 u96 96) u114 114),Z882,Z882⟩,⟨Z1594,Z5352,Z1594,Z1594⟩,⟨(R u48 Z2360 48),Z6077,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R u4 Z335 4),Z3542,Z7233,(R u4 Z335 4)⟩,⟨Z1088,(R Z4696 u120 120),Z1088,Z1088⟩,⟨(R Z1813 u100 100),(R Z5588 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6342,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u91 Z538 91),Z3729,Z7447,(R u91 Z538 91)⟩,⟨Z1207,Z5020,Z1207,Z1207⟩,⟨Z2002,Z5679,Z2002,Z2002⟩,⟨(R u117 Z2752 117),Z6578,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z710,Z4116,Z7667,Z710⟩,⟨Z1420,Z5155,Z1420,Z1420⟩,⟨Z2190,Z5808,Z2190,Z2190⟩,⟨(R u57 Z2956 57),Z6886,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3384,Z7107,(R u1 Z180 1)⟩,⟨(R Z943 u27 27),Z4476,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1618,Z5387,Z1618,Z1618⟩,⟨Z2414,Z6146,Z2414,Z2414⟩⟩,⟨⟨(R u68 Z373 68),Z3589,(R Z7279 u110 110),(R u68 Z373 68)⟩,⟨Z1118,Z4732,Z1118,Z1118⟩,⟨Z1871,(R Z5608 u96 96),Z1871,Z1871⟩,⟨Z2634,Z6409,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z581 68),Z3786,(R Z7479 u110 110),(R u68 Z581 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5052 u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2029,(R Z5704 u120 120),Z2029,Z2029⟩,⟨Z2806,Z6654,Z2806,Z2806⟩⟩,⟨⟨Z731,Z4198,Z7707,Z731⟩,⟨Z1476,Z5233,Z1476,Z1476⟩,⟨Z2226,(R Z5854 u114 114),Z2226,Z2226⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6920,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u121 (R u117 Z3148 117) 121),Z6933,(R u1 Z11 1)⟩,⟨Z736,Z4218,Z7725,Z736⟩,⟨Z1495,(R Z5238 u96 96),Z1495,Z1495⟩,⟨(R Z2238 u123 123),(R Z5860 u114 114),(R Z2238 u123 123),(R Z2238 u123 123)⟩⟩,⟨⟨(R u65 Z206 65),Z3412,Z7115,(R u65 Z206 65)⟩,⟨(R u91 Z958 91),Z4502,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1623,(R (R Z5404 u114 114) u120 120),Z1623,Z1623⟩,⟨Z2419,Z6164,Z2419,Z2419⟩⟩,⟨⟨Z387,Z3596,Z7290,Z387⟩,⟨Z1123,Z4919,Z1123,Z1123⟩,⟨(R u53 Z1885 53),(R Z5616 u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2661 u123 123),Z6426,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u68 Z590 68),Z3794,Z7501,(R u68 Z590 68)⟩,⟨Z1288,(R Z5060 u96 96),Z1288,Z1288⟩,⟨(R u48 Z2038 48),Z5717,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u53 Z2817 53),(R Z6674 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3258 u123 123) u128 128),Z6976,(R u65 Z31 65)⟩,⟨Z753,Z4296,(R Z7792 u110 110),Z753⟩,⟨(R Z1526 u14 14),Z5276,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R (R Z2293 u100 100) u112 112),Z5974,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩⟩,⟨⟨(R u78 Z262 78),Z3462,(R Z7168 u110 110),(R u78 Z262 78)⟩,⟨(R u68 Z1004 68),Z4585,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1712,(R Z5518 u96 96),Z1712,Z1712⟩,⟨(R Z2451 u112 112),Z6234,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨Z440,Z3644,Z7371,Z440⟩,⟨Z1158,Z4976,Z1158,Z1158⟩,⟨Z1937,(R (R Z5641 u96 96) u114 114),Z1937,Z1937⟩,⟨Z2701,Z6482,Z2701,Z2701⟩⟩,⟨⟨Z637,Z3840,(R Z7557 u110 110),Z637⟩,⟨Z1328,Z5086,Z1328,Z1328⟩,⟨(R u121 Z2115 121),(R Z5757 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z2879 64),Z6752,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u64 (R u48 Z3280 48) 64),Z7024,(R u4 (R u1 Z92 1) 4)⟩,⟨Z833,(R Z4422 u96 96),Z833,Z833⟩,⟨Z1562,(R Z5340 u96 96),Z1562,Z1562⟩,⟨(R Z2344 u110 110),Z6038,(R Z2344 u110 110),(R Z2344 u110 110)⟩⟩,⟨⟨Z316,Z3500,Z7199,Z316⟩,⟨(R u117 Z1058 117),Z4644,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1773,Z5563,Z1773,Z1773⟩,⟨(R u48 Z2469 48),Z6302,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z493,Z3691,Z7426,Z493⟩,⟨Z1182,(R Z4998 u120 120),Z1182,Z1182⟩,⟨Z1973,Z5660,Z1973,Z1973⟩,⟨(R u117 Z2739 117),Z6545,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z699 78),Z3885,Z7643,(R u78 Z699 78)⟩,⟨(R u91 Z1384 91),Z5128,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2161,Z5782,Z2161,Z2161⟩,⟨(R u121 Z2943 121),Z6827,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3353,Z7070,(R u68 Z161 68)⟩,⟨Z911,(R (R Z4455 u96 96) u120 120),Z911,Z911⟩,⟨Z1599,(R Z5367 u114 114),Z1599,Z1599⟩,⟨(R u48 Z2403 48),Z6094,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u4 Z346 4),Z3551,Z7246,(R u4 Z346 4)⟩,⟨Z1103,(R Z4714 u120 120),Z1103,Z1103⟩,⟨(R u4 Z1822 4),(R Z5595 u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2576,Z6362,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z554 4),Z3739,(R Z7457 u110 110),(R u4 Z554 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5030 u114 114),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2010,Z5685,Z2010,Z2010⟩,⟨(R u53 Z2757 53),Z6606,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z715,Z4128,Z7676,Z715⟩,⟨Z1435,Z5170,Z1435,Z1435⟩,⟨Z2206,(R Z5823 u114 114),Z2206,Z2206⟩,⟨Z3052,Z6902,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3183,Z6938,(R u1 Z15 1)⟩,⟨Z740,(R Z4240 u120 120),(R Z7744 u110 110),Z740⟩,⟨Z1499,(R Z5245 u96 96),Z1499,Z1499⟩,⟨Z2242,Z5866,Z2242,Z2242⟩⟩,⟨⟨(R u65 Z213 65),Z3418,Z7123,(R u65 Z213 65)⟩,⟨(R u4 Z973 4),Z4510,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1627,Z5410,Z1627,Z1627⟩,⟨Z2439,Z6182,Z2439,Z2439⟩⟩,⟨⟨(R u1 Z398 1),Z3611,Z7301,(R u1 Z398 1)⟩,⟨Z1127,Z4935,Z1127,Z1127⟩,⟨(R u117 Z1905 117),(R (R Z5621 u96 96) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2668,Z6442,Z2668,Z2668⟩⟩,⟨⟨Z618,Z3803,Z7509,Z618⟩,⟨Z1305,Z5065,Z1305,Z1305⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z5724,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u53 Z2821 53),(R Z6694 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3263 u123 123),Z6986,(R u4 (R u1 Z36 1) 4)⟩,⟨Z757,Z4302,(R Z7808 u110 110),Z757⟩,⟨(R u78 Z1534 78),Z5290,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2299,Z5989,Z2299,Z2299⟩⟩,⟨⟨(R u78 Z269 78),Z3470,Z7179,(R u78 Z269 78)⟩,⟨(R u68 Z1012 68),Z4604,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1729,(R Z5528 u120 120),Z1729,Z1729⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6253,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R Z462 u14 14),Z3651,Z7386,(R Z462 u14 14)⟩,⟨Z1163,(R Z4980 u96 96),Z1163,Z1163⟩,⟨Z1946,(R Z5645 u96 96),Z1946,Z1946⟩,⟨(R (R Z2717 u100 100) u120 120),Z6502,(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩⟩,⟨⟨Z645,Z3866,(R Z7574 u110 110),Z645⟩,⟨(R Z1338 u122 122),Z5113,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2123 121),(R Z5764 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),Z6780,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u64 (R u48 Z3284 48) 64),(R Z7031 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z849 65),(R Z4429 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1569,(R Z5344 u96 96),Z1569,Z1569⟩,⟨(R u48 Z2349 48),Z6054,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z327,Z3506,Z7220,Z327⟩,⟨(R u117 Z1065 117),(R Z4674 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1789,(R Z5577 u120 120),Z1789,Z1789⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6314,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R Z517 u27 27),Z3713,Z7432,(R Z517 u27 27)⟩,⟨Z1195,Z5004,Z1195,Z1195⟩,⟨Z1977,(R Z5666 u114 114),Z1977,Z1977⟩,⟨(R u117 Z2744 117),(R Z6553 u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4072 u96 96),Z7654,(R (R u78 Z703 78) u110 110)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5137,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2177,Z5787,Z2177,Z2177⟩,⟨(R u57 Z2949 57),(R Z6870 u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3372,(R Z7078 u110 110),(R u68 Z166 68)⟩,⟨(R Z916 u114 114),(R Z4461 u96 96),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1611,Z5371,Z1611,Z1611⟩,⟨(R u48 Z2407 48),Z6118,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u4 Z353 4),Z3570,(R Z7261 u110 110),(R u4 Z353 4)⟩,⟨Z1108,(R Z4718 u120 120),Z1108,Z1108⟩,⟨(R u4 Z1831 4),(R Z5599 u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2585,Z6378,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z561 4),Z3763,(R Z7464 u110 110),(R u4 Z561 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5042 u114 114),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2021,(R Z5695 u114 114),Z2021,Z2021⟩,⟨(R u53 Z2761 53),Z6622,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z719,(R Z4174 u120 120),Z7685,Z719⟩,⟨Z1469,(R Z5189 u120 120),Z1469,Z1469⟩,⟨Z2215,(R Z5828 u120 120),Z2215,Z2215⟩,⟨Z3072,Z6909,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3208 u110 110) u128 128),Z6943,(R u65 Z22 65)⟩,⟨Z744,Z4252,(R Z7759 u110 110),Z744⟩,⟨Z1504,Z5257,Z1504,Z1504⟩,⟨(R u48 Z2254 48),(R Z5871 u120 120),(R u48 Z2254 48),(R u48 Z2254 48)⟩⟩,⟨⟨Z225,Z3425,Z7139,Z225⟩,⟨(R u4 Z982 4),Z4536,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1680,(R Z5509 u96 96),Z1680,Z1680⟩,⟨Z2443,Z6194,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z421 65),Z3621,Z7337,(R u65 Z421 65)⟩,⟨Z1135,Z4940,Z1135,Z1135⟩,⟨(R u117 Z1913 117),(R (R Z5626 u96 96) u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2672,Z6462,Z2672,Z2672⟩⟩,⟨⟨(R u78 Z627 78),Z3823,Z7525,(R u78 Z627 78)⟩,⟨Z1315,Z5074,Z1315,Z1315⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z5740 u114 114),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u117 Z2845 117),Z6720,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u64 (R u48 Z3272 48) 64),Z7002,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u48 Z768 48),(R Z4372 u96 96),(R Z7827 u110 110),(R u48 Z768 48)⟩,⟨(R u78 Z1545 78),(R Z5308 u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2316,Z6002,Z2316,Z2316⟩⟩,⟨⟨Z301,Z3481,Z7186,Z301⟩,⟨Z1018,Z4616,Z1018,Z1018⟩,⟨Z1737,(R Z5538 u120 120),Z1737,Z1737⟩,⟨(R u48 Z2461 48),Z6266,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u78 Z467 78),Z3675,Z7405,(R u78 Z467 78)⟩,⟨Z1172,(R Z4986 u96 96),Z1172,Z1172⟩,⟨Z1954,(R (R Z5649 u96 96) u120 120),Z1954,Z1954⟩,⟨(R u53 Z2724 53),Z6522,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z681 78),Z3876,(R Z7601 u110 110),(R u78 Z681 78)⟩,⟨(R u91 Z1369 91),(R Z5118 u96 96),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2131,(R Z5774 u114 114),Z2131,Z2131⟩,⟨(R u57 Z2926 57),(R Z6789 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3323,Z7038,(R u4 Z152 4)⟩,⟨Z864,(R Z4436 u96 96),Z864,Z864⟩,⟨(R u91 Z1591 91),(R Z5349 u96 96),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2354,Z6066,Z2354,Z2354⟩⟩,⟨⟨Z332,Z3534,Z7229,Z332⟩,⟨Z1076,(R Z4682 u114 114),Z1076,Z1076⟩,⟨Z1803,Z5585,Z1803,Z1803⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6330,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u91 Z531 91),Z3722,(R Z7440 u110 110),(R u91 Z531 91)⟩,⟨Z1202,Z5011,Z1202,Z1202⟩,⟨Z1995,Z5670,Z1995,Z1995⟩,⟨(R u117 Z2749 117),Z6561,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z707,Z4104,Z7661,Z707⟩,⟨(R Z1415 u27 27),Z5147,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5802 u114 114),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z2953 57),(R Z6878 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3378,Z7087,(R (R u68 Z174 68) u100 100)⟩,⟨Z940,(R Z4466 u96 96),Z940,Z940⟩,⟨(R u64 Z1615 64),Z5380,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u48 Z2411 48),Z6130,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u68 Z367 68),Z3585,(R Z7268 u110 110),(R u68 Z367 68)⟩,⟨Z1115,Z4726,Z1115,Z1115⟩,⟨(R u4 Z1837 4),(R Z5605 u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2621,Z6394,Z2621,Z2621⟩⟩,⟨⟨(R u68 Z574 68),Z3782,(R Z7475 u110 110),(R u68 Z574 68)⟩,⟨(R u121 Z1268 121),(R Z5046 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2026,Z5699,Z2026,Z2026⟩,⟨(R u117 Z2788 117),Z6642,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z724,Z4187,(R Z7701 u110 110),Z724⟩,⟨Z1473,(R Z5222 u96 96),Z1473,Z1473⟩,⟨Z2220,Z5835,Z2220,Z2220⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z6913 u110 110),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3228,Z6965,(R u65 Z27 65)⟩,⟨Z748,(R Z4264 u96 96),(R Z7783 u110 110),Z748⟩,⟨Z1511,Z5267,Z1511,Z1511⟩,⟨Z2284,Z5958,Z2284,Z2284⟩⟩,⟨⟨Z251,Z3441,(R Z7159 u110 110),Z251⟩,⟨(R u4 Z989 4),Z4552,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1698 65),(R Z5513 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2447,Z6214,Z2447,Z2447⟩⟩,⟨⟨(R u65 Z428 65),Z3637,Z7341,(R u65 Z428 65)⟩,⟨Z1151,Z4951,Z1151,Z1151⟩,⟨Z1924,(R Z5631 u96 96),Z1924,Z1924⟩,⟨Z2680,Z6472,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z632 78),Z3833,(R Z7542 u110 110),(R u78 Z632 78)⟩,⟨Z1320,Z5078,Z1320,Z1320⟩,⟨(R u57 Z2095 57),(R Z5749 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2866,Z6736,Z2866,Z2866⟩⟩⟩,⟨⟨⟨Z88,(R u64 (R u48 Z3276 48) 64),Z7010,Z88⟩,⟨(R u78 Z786 78),Z4412,(R Z7838 u110 110),(R u78 Z786 78)⟩,⟨Z1555,Z5330,Z1555,Z1555⟩,⟨Z2321,Z6018,Z2321,Z2321⟩⟩,⟨⟨Z306,Z3493,Z7194,Z306⟩,⟨(R u53 Z1041 53),Z4632,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5550,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u48 Z2465 48),Z6282,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u78 Z478 78),Z3684,Z7417,(R u78 Z478 78)⟩,⟨Z1178,(R Z4990 u96 96),Z1178,Z1178⟩,⟨Z1966,Z5654,Z1966,Z1966⟩,⟨(R u53 Z2735 53),Z6537,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z689 78),Z3880,Z7635,(R u78 Z689 78)⟩,⟨(R u91 Z1375 91),(R Z5124 u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2151,(R Z5778 u114 114),Z2151,Z2151⟩,⟨(R u121 Z2939 121),Z6823,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3339,Z7053,(R u4 Z156 4)⟩,⟨Z885,(R (R Z4446 u96 96) u114 114),Z885,Z885⟩,⟨Z1595,Z5355,Z1595,Z1595⟩,⟨(R u48 Z2362 48),Z6078,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R u4 Z339 4),Z3543,(R Z7234 u110 110),(R u4 Z339 4)⟩,⟨Z1090,Z4701,Z1090,Z1090⟩,⟨(R Z1814 u100 100),(R Z5589 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6350,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z541,Z3733,(R Z7449 u110 110),Z541⟩,⟨Z1208,Z5021,Z1208,Z1208⟩,⟨Z2003,(R Z5681 u114 114),Z2003,Z2003⟩,⟨Z2753,Z6582,Z2753,Z2753⟩⟩,⟨⟨Z711,Z4120,(R Z7669 u110 110),Z711⟩,⟨(R u91 Z1423 91),Z5156,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2194,(R Z5811 u120 120),Z2194,Z2194⟩,⟨(R u57 Z3002 57),Z6889,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3385,Z7108,(R u1 Z181 1)⟩,⟨(R u91 Z948 91),Z4480,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u64 Z1619 64),Z5388,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2415,Z6150,Z2415,Z2415⟩⟩,⟨⟨(R u68 Z377 68),Z3591,Z7280,(R u68 Z377 68)⟩,⟨Z1119,Z4905,Z1119,Z1119⟩,⟨(R u53 Z1874 53),(R Z5609 u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2639,Z6410,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z583 68),Z3787,Z7480,(R u68 Z583 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5053 u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2030,Z5706,Z2030,Z2030⟩,⟨(R u53 Z2807 53),(R Z6658 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z732,Z4200,(R Z7708 u110 110),Z732⟩,⟨Z1479,Z5234,Z1479,Z1479⟩,⟨Z2228,(R Z5855 u114 114),Z2228,Z2228⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6923,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37805 ok37805)
