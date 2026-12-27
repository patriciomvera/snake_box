import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s23480 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8925921287) (lf 90117) (lf 90117)) (node (lf 158331889188880) (lf 15436071014) (lf 158331889188880) (lf 158331889188880)) (node (lf 1026930679425286276) (lf 6493974566855176880140) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1941707)) (node (node (lf 1138699) (lf 95666438012974) (lf 1138699) (lf 1138699)) (node (lf 11745452195) (lf 95665833738286) (lf 11745452195) (lf 11745452195)) (node (lf 122609573945487) (lf 8191291195521168441358) (lf 122609573945487) (lf 122609573945487)) (lf 8389566565)) (node (node (lf 10134659219) (lf 125353252061284) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 117656066375756) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 6936768489915630878746) (lf 122610110881943) (lf 122610110881943)) (lf 3227925)) (node (node (lf 120407194820755) (lf 14227767350) (lf 120407194820755) (lf 120407194820755)) (node (lf 9224227824150620029082) (lf 1022431474957811738) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14967054545) (lf 3178833))) (node (node (node (lf 1335435) (lf 12482723847) (lf 1335435) (lf 1335435)) (node (lf 125906229436579) (lf 86869740535838) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 6493920524759159963662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315693645)) (node (node (lf 9887652990688889487364) (lf 98965107228724) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 963869283820683316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396576851988690042896) (lf 8191210134026410508308) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8523800631)) (node (node (lf 117110136316053) (lf 113260301500446) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 116556554960980) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882121) (lf 7010591498306157215776) (lf 66526426882121) (lf 66526426882121)) (lf 3277089)) (node (node (lf 18144022421519) (lf 12483166266) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564735) (lf 1022413883576811558) (lf 1564735) (lf 1564735)) (lf 1859779) (lf 3514795))) (node (node (node (lf 122887) (lf 14630821978) (lf 122887) (lf 122887)) (node (lf 96218610196643) (lf 954849989938020382) (lf 96218610196643) (lf 96218610196643)) (node (lf 15638012101) (lf 6493947546356924235790) (lf 15638012101) (lf 15638012101)) (lf 7449731119)) (node (node (lf 113810124955787) (lf 963872583764852794) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524510351) (lf 1035944469373550646) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698569875) (lf 7674566193072293806102) (lf 14698569875) (lf 14698569875)) (lf 69826975096895)) (node (node (lf 963857191877664902) (lf 119858310889516) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93696104730989123407855638) (lf 999876089734742028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825607806998102042) (lf 8191147093527231856678) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3309873)) (node (node (lf 86441664369572614550798358) (lf 119860592590926) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819341473) (lf 1022431476971077688) (lf 12819341473) (lf 12819341473)) (lf 9003056068993060733092) (lf 3408241))) (node (node (node (lf 79791760605869320014184452) (lf 1106046) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637749927) (lf 927836089560449068) (lf 15637749927) (lf 15637749927)) (node (lf 5436448781) (lf 6493992582353198022670) (lf 5436448781) (lf 5436448781)) (lf 2007251)) (node (node (lf 5436088337) (lf 963886877416013908) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688745) (lf 954865383906115642) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098997070630109332) (lf 8191201127926667378710) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3211529)) (node (node (lf 10805780629) (lf 11677974574) (lf 10805780629) (lf 10805780629)) (node (lf 34638710399027) (lf 127558583746580) (lf 34638710399027) (lf 34638710399027)) (node (lf 52232909873183) (lf 8191210149419573297200) (lf 52232909873183) (lf 52232909873183)) (lf 3309885)) (node (node (lf 105014031999119) (lf 14362280022) (lf 105014031999119) (lf 105014031999119)) (node (lf 1597507) (lf 1022439175700070488) (lf 1597507) (lf 1597507)) (lf 128108541542600) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 11543830572) (lf 155659) (lf 155659)) (node (lf 1319057) (lf 1015928) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 8191075021639542636556) (lf 47834058006599) (lf 47834058006599)) (lf 1958059)) (node (node (lf 2885902347) (lf 98964972601396) (lf 2885902347) (lf 2885902347)) (node (lf 1417261) (lf 8043744282121173909550) (lf 1417261) (lf 1417261)) (node (lf 8191291231262545068174) (lf 7010438369321756573716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7852564533)) (node (node (lf 10403111059) (lf 9060712560) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 954876378217087054) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1044936278954934298) (lf 118211661586583) (lf 118211661586583)) (lf 3162391)) (node (node (lf 120409073868947) (lf 15435874358) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548349) (lf 792721501991600160) (lf 1548349) (lf 1548349)) (lf 1826977) (lf 3359063))) (node (node (node (lf 1597603) (lf 622599) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 927828389892030494) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 6124994650483552600078) (lf 4899528773) (lf 4899528773)) (lf 7315497005)) (node (node (lf 79174300680324) (lf 116557158711350) (lf 79174300680324) (lf 79174300680324)) (node (lf 8707709974640019669132) (lf 1026919679543509044) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 6789095455934860443670) (lf 1728595) (lf 1728595)) (lf 16577781975)) (node (node (lf 954862087250813060) (lf 125354929586206) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857885867424759956) (lf 1035947769384976474) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384981) (lf 8191201133424225517600) (lf 14564384981) (lf 14564384981)) (lf 3260709)) (node (node (lf 52229017165839) (lf 13825065036) (lf 52229017165839) (lf 52229017165839)) (node (lf 34638576082975) (lf 1022425978204897318) (lf 34638576082975) (lf 34638576082975)) (lf 13134604257418382426180) (lf 3457381))) (node (node (node (lf 1171591) (lf 15301927012) (lf 1171591) (lf 1171591)) (node (lf 1035920284480454790) (lf 981871587702292510) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 7674539167076483022862) (lf 1663051) (lf 1663051)) (lf 1657386792662171728)) (node (node (lf 7600842263877932630150) (lf 102263507877946) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 96218744414351) (lf 119855089664054) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369429) (lf 6494001593950499291158) (lf 48933972369429) (lf 48933972369429)) (lf 14093884496544902398014)) (node (node (lf 3825410071) (lf 11543756844) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813353) (lf 1022413881966198798) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126020317460381850) (lf 6936804530807277813808) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3522871)) (node (node (lf 88521357615247) (lf 13825441870) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564857) (lf 1022421581634715708) (lf 1564857) (lf 1564857)) (lf 13208400242012121219110) (lf 3359091))) (node (node (node (lf 1646727) (lf 86870345089054) (lf 1646727) (lf 1646727)) (node (lf 12416589993) (lf 1026915281362780204) (lf 12416589993) (lf 12416589993)) (node (lf 44535523139655) (lf 6789194530728616263694) (lf 44535523139655) (lf 44535523139655)) (lf 2023603)) (node (node (lf 11879456911) (lf 116557158940756) (lf 11879456911) (lf 11879456911)) (node (lf 11215841098488869093392) (lf 981886981670387770) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 8191210135125922136086) (lf 1761367) (lf 1761367)) (lf 3326217)) (node (node (lf 14563942553) (lf 113261777895476) (lf 14563942553) (lf 14563942553)) (node (lf 34638576115739) (lf 1022418280549646358) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825364418591) (lf 8191327247407931654200) (lf 69825364418591) (lf 69825364418591)) (lf 3195205)) (node (node (lf 7010483411371519295630) (lf 126458467762266) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14161584323) (lf 5903597691702104670220) (lf 14161584323) (lf 14161584323)) (lf 128108541313192) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080021511) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 774706005782396958) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 8191183108030599725068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1663147)) (node (node (lf 13624254603) (lf 981883683739484212) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 1026916381008625710) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092016033906830) (lf 6493974571253223391252) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 134705476960436)) (node (node (lf 14161240211) (lf 8926511228) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 981897975981359182) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 8191327230915257237530) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293463)) (node (node (lf 981886983952621714) (lf 1032246) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570810925) (lf 1022435873407041568) (lf 68723570810925) (lf 68723570810925)) (lf 122060287901856) (lf 3211609))) (node (node (node (lf 172037) (lf 13825064967) (lf 172037) (lf 172037)) (node (lf 30239724216359) (lf 86868935409694) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286981) (lf 7010438366023221690382) (lf 5973286981) (lf 5973286981)) (lf 8523751535)) (node (node (lf 25840603766799) (lf 125353251864630) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637904994343) (lf 954865381221548086) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430150867) (lf 7674539171474529533974) (lf 14430150867) (lf 14430150867)) (lf 13872496543863466033208)) (node (node (lf 84023517438318590189256710) (lf 10604216350) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638441930803) (lf 8456732784) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564368585) (lf 8191327234213792120864) (lf 14564368585) (lf 14564368585)) (lf 3391789)) (node (node (lf 52228882915351) (lf 15301640268) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823216672815) (lf 127558583894054) (lf 69823216672815) (lf 69823216672815)) (lf 130307766132901) (lf 3457383))) (node (node (node (lf 139271) (lf 1106040) (lf 139271) (lf 139271)) (node (lf 3288670247) (lf 1035914784036143134) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 6936696425724523053070) (lf 13893198019) (lf 13893198019)) (lf 958563)) (node (node (lf 1140973581) (lf 119855693643852) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 954865381221695546) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972254741) (lf 7010555464011580047382) (lf 48933972254741) (lf 48933972254741)) (lf 3195139)) (node (node (lf 5972893717) (lf 113261375242286) (lf 5972893717) (lf 5972893717)) (node (lf 66524279136281) (lf 127552879091726) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389353549) (lf 7231970450385677025328) (lf 8389353549) (lf 8389353549)) (lf 3359035)) (node (node (lf 122606352326807) (lf 125358553464916) (lf 122606352326807) (lf 122606352326807)) (node (lf 12685090977) (lf 1022431477373730878) (lf 12685090977) (lf 12685090977)) (lf 128108608413863) (lf 3506547))) (node (node (node (lf 1646725) (lf 837764097616855084) (lf 1646725) (lf 1646725)) (node (lf 3154485291) (lf 94566456721452) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784527) (lf 8191147080333092323342) (lf 52232238784527) (lf 52232238784527)) (lf 1859763)) (node (node (lf 14026940557) (lf 1026938371845161046) (lf 14026940557) (lf 14026940557)) (node (lf 11879686313) (lf 102263038017594) (lf 11879686313) (lf 11879686313)) (node (lf 48934106488855) (lf 6493974574551758274586) (lf 48934106488855) (lf 48934106488855)) (lf 3293453)) (node (node (lf 32437673615379) (lf 125356405981236) (lf 32437673615379) (lf 32437673615379)) (node (lf 94905178124557991190806554) (lf 1022431474689376278) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14967070879) (lf 8191291221909447508030) (lf 14967070879) (lf 14967070879)) (lf 3162439)) (node (node (lf 8191210140627843072142) (lf 14630764634) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 5682272791614206427148) (lf 46734412161093) (lf 46734412161093)) (lf 909411) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 442375) (lf 1138823) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 810734802667208734) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486173379) (lf 1044953870201716748) (lf 127007486173379) (lf 127007486173379)) (lf 8389533805)) (node (node (lf 11476885643) (lf 98964972994612) (lf 11476885643) (lf 11476885643)) (node (lf 97318390243469) (lf 95665968349230) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523155985) (lf 7010555462912068419604) (lf 44535523155985) (lf 44535523155985)) (lf 8121147479)) (node (node (lf 10182981044251920580612) (lf 98966650126366) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93091568025196665124454420) (lf 963886876812034132) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061472918) (lf 6936768493214165762080) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3522847)) (node (node (lf 18144022454295) (lf 117660227125306) (lf 18144022454295) (lf 18144022454295)) (node (lf 12685107373) (lf 1022420480512458788) (lf 12685107373) (lf 12685107373)) (lf 811075) (lf 3391835))) (node (node (node (lf 1220741) (lf 14228185172) (lf 1220741) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 927828392979054622) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 7969669057857863204878) (lf 14564270279) (lf 14564270279)) (lf 7449927759)) (node (node (lf 81605370651179753903570950) (lf 9060728886) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637770711055) (lf 954876376337989686) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698602707) (lf 6936696430122569564182) (lf 14698602707) (lf 14698602707)) (lf 1007675)) (node (node (lf 118208171532435) (lf 11543347244) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772698647) (lf 1022408384273760268) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376087627) (lf 7010591500505180471332) (lf 6376087627) (lf 6376087627)) (lf 3457327)) (node (node (lf 34636696838159) (lf 1015884) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325087) (lf 1022420481854636088) (lf 12819325087) (lf 12819325087)) (lf 130307497435301) (lf 3441003))) (node (node (node (lf 598033) (lf 1106044) (lf 598033) (lf 598033)) (node (lf 3825606697) (lf 783720901618548780) (lf 3825606697) (lf 3825606697)) (node (lf 14698504331) (lf 7674566188674247294990) (lf 14698504331) (lf 14698504331)) (lf 811059)) (node (node (lf 2214731789) (lf 8926494796) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 927843786141843514) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307415701) (lf 7969822184643240591382) (lf 119311307415701) (lf 119311307415701)) (lf 3514795)) (node (node (lf 10268893333) (lf 125356003328046) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 1022408384810631188) (lf 12416622761) (lf 12416622761)) (node (lf 52232909938767) (lf 8191201142220318539824) (lf 52232909938767) (lf 52232909938767)) (lf 3506491)) (node (node (lf 105014032031895) (lf 14228111444) (lf 105014032031895) (lf 105014032031895)) (node (lf 1515697) (lf 1022435875957178438) (lf 1515697) (lf 1515697)) (lf 8781695141208057757862) (lf 3408249))) (node (node (node (lf 1384601) (lf 981879285692973100) (lf 1384601) (lf 1384601)) (node (lf 11745468587) (lf 95665833558062) (lf 11745468587) (lf 11745468587)) (node (lf 114912858300559) (lf 8191201123528620867598) (lf 114912858300559) (lf 114912858300559)) (lf 8389599349)) (node (node (lf 1204243) (lf 119855693824090) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 963886874261880908) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 7305631313796454940698) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244303)) (node (node (lf 50031738707979) (lf 12080627764) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916399648923) (lf 127558583762966) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245099727) (lf 1044953874765119568) (lf 122610245099727) (lf 122610245099727)) (lf 3342663)) (node (node (lf 1297054836638023696) (lf 15301836900) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 97926681115941660810297348) (lf 8191029985643268849676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 614443) (lf 3473791))))) (node (node (node (node (node (lf 548869) (lf 10604290078) (lf 548869) (lf 548869)) (node (lf 10805829785) (lf 983152) (lf 10805829785) (lf 10805829785)) (node (lf 8412670170696942895236) (lf 6789122472035066576908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1941675)) (node (node (lf 1006739467) (lf 95666572345390) (lf 1006739467) (lf 1006739467)) (node (lf 12550791339) (lf 8043708253324154880046) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967695) (lf 8191327224318187470862) (lf 131405666967695) (lf 131405666967695)) (lf 8389566549)) (node (node (lf 10403094675) (lf 126452763705446) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 125352647884876) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 7010555466210603302938) (lf 135804250415303) (lf 135804250415303)) (lf 3277077)) (node (node (lf 102815008776331) (lf 14362001462) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150619963546) (lf 1022439171539320858) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1827033) (lf 3211601))) (node (node (node (lf 1597579) (lf 12483354682) (lf 1597579) (lf 1597579)) (node (lf 99517413531813) (lf 8043618172535514284062) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 8191020979543525720078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7315693613)) (node (node (lf 9887797105876965343236) (lf 102263507337270) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709976289488486564) (lf 963869284625989684) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448521) (lf 8191327227616722354196) (lf 14027448521) (lf 14027448521)) (lf 7986798679)) (node (node (lf 810731505810817156) (lf 116558836432926) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 981902374833176662) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426865737) (lf 7969822190140798730272) (lf 66526426865737) (lf 66526426865737)) (lf 3326241)) (node (node (lf 34636831121431) (lf 12483231802) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638576148527) (lf 1022418281623388198) (lf 34638576148527) (lf 34638576148527)) (lf 1859747) (lf 3375461))) (node (node (node (lf 188423) (lf 14630469639) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 954849990743326750) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 6789095451536813932558) (lf 14564335817) (lf 14564335817)) (lf 16040911055)) (node (node (lf 113811198828687) (lf 981886982274367546) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524477583) (lf 116555749425206) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 7969714098252183502870) (lf 1744981) (lf 1744981)) (lf 69826438225983)) (node (node (lf 963857191810515078) (lf 11543642156) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104703966975552176150) (lf 127558583681036) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1126021967331868874) (lf 1044936279760240678) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3424565)) (node (node (lf 86441664369572614550765582) (lf 125358150811726) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564861) (lf 1022435875017654328) (lf 1564861) (lf 1564861)) (lf 9003074083391570215076) (lf 3441009))) (node (node (node (lf 1187975) (lf 810734803271188510) (lf 1187975) (lf 1187975)) (node (lf 11879653541) (lf 954857687324721196) (lf 11879653541) (lf 11879653541)) (node (lf 5167947789) (lf 8191093037137563779086) (lf 5167947789) (lf 5167947789)) (lf 2007219)) (node (node (lf 5436219409) (lf 963886877550231636) (lf 5436219409) (lf 5436219409)) (node (lf 62125695688721) (lf 8043744288718243676218) (lf 62125695688721) (lf 62125695688721)) (node (lf 9002984002601856041108) (lf 7231979443291280621590) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227913)) (node (node (lf 12416393365) (lf 12080037940) (lf 12416393365) (lf 12416393365)) (node (lf 34638710399019) (lf 1022407285433204758) (lf 34638710399019) (lf 34638710399019)) (node (lf 69825364451359) (lf 7010609525898806263864) (lf 69825364451359) (lf 69825364451359)) (lf 3350935)) (node (node (lf 122606218043535) (lf 14362312790) (lf 122606218043535) (lf 122606218043535)) (node (lf 4765294659) (lf 127558584303704) (lf 4765294659) (lf 4765294659)) (lf 128108541542568) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 11678048302) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 1032312) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 8191093036038052151308) (lf 56630151028807) (lf 56630151028807)) (lf 1859787)) (node (node (lf 5033385995) (lf 927840488210939956) (lf 5033385995) (lf 5033385995)) (node (lf 33538393350181) (lf 8486484154289517969454) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781587041621250719886) (lf 8191029990041315360788) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16443547861)) (node (node (lf 12013723795) (lf 8926494840) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286643) (lf 954876379022393422) (lf 33538930286643) (lf 33538930286643)) (node (lf 122609976533143) (lf 7010609509406131847194) (lf 122609976533143) (lf 122609976533143)) (lf 3211543)) (node (node (lf 120409073868939) (lf 917558) (lf 120409073868939) (lf 120409073868939)) (node (lf 33539064504365) (lf 1022420480244023328) (lf 33539064504365) (lf 33539064504365)) (lf 1777873) (lf 3408215))) (node (node (node (lf 7158066364012550996100) (lf 1105996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 954849988058906654) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 6493929531958414721038) (lf 5436416071) (lf 5436416071)) (lf 15906676909)) (node (node (lf 774698310208405636) (lf 116557292929078) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 1035926878664048692) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 6936669408524805292054) (lf 5839167571) (lf 5839167571)) (lf 16577773782)) (node (node (lf 1237015) (lf 126454441230366) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 119855089844314) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441764505) (lf 7674701306558673305632) (lf 119311441764505) (lf 119311441764505)) (lf 3162407)) (node (node (lf 52231030448159) (lf 14227767372) (lf 52231030448159) (lf 52231030448159)) (node (lf 69823216705583) (lf 1022431475763118118) (lf 69823216705583) (lf 69823216705583)) (lf 13134604257418382426148) (lf 3359079))) (node (node (node (lf 1237127) (lf 1089648) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 981871588507598878) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302231115) (lf 8191048001141289992206) (lf 5302231115) (lf 5302231115)) (lf 1657386792662171696)) (node (node (lf 7600842271574581174406) (lf 113258623778892) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105904783) (lf 126451891093558) (lf 105015105904783) (lf 105015105904783)) (node (lf 5704933445) (lf 8191102048734865047574) (lf 5704933445) (lf 5704933445)) (lf 14093884496544365527102)) (node (node (lf 5972893719) (lf 11677384750) (lf 5972893719) (lf 5972893719)) (node (lf 31339772813337) (lf 1022420479036063758) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956382669815962) (lf 7010591507102250238000) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227961)) (node (node (lf 122606352326811) (lf 13825458254) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564849) (lf 1022431477239513148) (lf 1564849) (lf 1564849)) (lf 131407277777063) (lf 3391859))) (node (node (node (lf 1187973) (lf 86870479306782) (lf 1187973) (lf 1187973)) (node (lf 15637815465) (lf 1035922480617537580) (lf 15637815465) (lf 15637815465)) (node (lf 52232238784587) (lf 6936768483318561112078) (lf 52232238784587) (lf 52232238784587)) (lf 2056419)) (node (node (lf 14026940559) (lf 116557159039060) (lf 14026940559) (lf 14026940559)) (node (lf 11879702701) (lf 981886981804605498) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721043) (lf 8191237156723686408214) (lf 52232775721043) (lf 52232775721043)) (lf 3195149)) (node (node (lf 14564139161) (lf 116560312827956) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 1022420479572934678) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364353055) (lf 1044957171689439288) (lf 69825364353055) (lf 69825364353055)) (lf 3227973)) (node (node (lf 8191075032088930599054) (lf 14630649946) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14161600707) (lf 6493893502061884063756) (lf 14161600707) (lf 14161600707)) (lf 128108407095464) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 12080701492) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 8043564129339985739806) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1044936278015410188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9224444023323630321834)) (node (node (lf 10403045515) (lf 1026919680013271092) (lf 10403045515) (lf 10403045515)) (node (lf 90673421184014633310388236) (lf 1035923580263383086) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1712209) (lf 8191075026037589147668) (lf 1712209) (lf 1712209)) (lf 2023543)) (node (node (lf 7748434236364146507923) (lf 9060728956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 981897976786665550) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 6493992592248802672672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326231)) (node (node (lf 981886983952621706) (lf 12482871354) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1423171021246464044) (lf 127558583844896) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 1859683) (lf 3227993))) (node (node (node (lf 303109) (lf 13825531982) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 86869740716062) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973352521) (lf 7231799294908138962958) (lf 5973352521) (lf 5973352521)) (lf 7584211023)) (node (node (lf 43432789811215) (lf 126452763508790) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189316623) (lf 981886979388424246) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698586323) (lf 8191048005539336503318) (lf 14698586323) (lf 14698586323)) (lf 1024123)) (node (node (lf 84023517546404981246148614) (lf 10604232734) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772796967) (lf 124805710831654) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368537) (lf 1044957170078826528) (lf 14564368537) (lf 14564368537)) (lf 3522861)) (node (node (lf 34636696870927) (lf 15435874380) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216672799) (lf 1022420481317765168) (lf 69823216672799) (lf 69823216672799)) (lf 134705812644037) (lf 3539303))) (node (node (node (lf 335877) (lf 1015813) (lf 335877) (lf 335877)) (node (lf 3825541159) (lf 86869741010974) (lf 3825541159) (lf 3825541159)) (node (lf 14698537163) (lf 7010483402019495477262) (lf 14698537163) (lf 14698537163)) (lf 958515)) (node (node (lf 2214731791) (lf 125353251864652) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 102262903504954) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704818709) (lf 7969786155846221561878) (lf 5704818709) (lf 5704818709)) (lf 3260675)) (node (node (lf 3825475609) (lf 116559910174766) (lf 3825475609) (lf 3825475609)) (node (lf 66524279119913) (lf 127558583697422) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389304397) (lf 7305757426680649449520) (lf 8389304397) (lf 8389304397)) (lf 3391803)) (node (node (lf 105014166282383) (lf 14227996756) (lf 105014166282383) (lf 105014166282383)) (node (lf 1548465) (lf 1022435875420307518) (lf 1548465) (lf 1548465)) (lf 135805189808295) (lf 3539315))) (node (node (node (lf 1253521) (lf 927836090164428844) (lf 1253521) (lf 1253521)) (node (lf 3959791659) (lf 810743598894448686) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929465414) (lf 7010591488410552565774) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1728691)) (node (node (lf 14027071633) (lf 117656670568534) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 102263038083130) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470535) (lf 6789122479731647971354) (lf 52232641470535) (lf 52232641470535)) (lf 3326221)) (node (node (lf 32437673615371) (lf 12080513076) (lf 32437673615371) (lf 32437673615371)) (node (lf 105016045559987) (lf 972859989528608790) (lf 105016045559987) (lf 105016045559987)) (node (lf 14967038159) (lf 8191327250706466537534) (lf 14967038159) (lf 14967038159)) (lf 3211591)) (node (node (lf 8191210140077751713934) (lf 126459138850916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 55530505183301) (lf 5903633720499123699724) (lf 55530505183301) (lf 55530505183301)) (lf 909387) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 1105974) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 810734802801426462) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 5534689832924518449166) (lf 127008023044291) (lf 127008023044291)) (lf 7584194637)) (node (node (lf 13624369291) (lf 98964502642693) (lf 13624369291) (lf 13624369291)) (node (lf 130304007577765) (lf 837768495193604148) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434513) (lf 7010591491709087449108) (lf 62127843434513) (lf 62127843434513)) (lf 8121147447)) (node (node (lf 83418980840614172431630340) (lf 10603642910) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 8486484175180238897236) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 7010555469509138186272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178785)) (node (node (lf 18144022454287) (lf 119859250413626) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399665325) (lf 1022425978070679588) (lf 103916399665325) (lf 103916399665325)) (lf 811043) (lf 3490139))) (node (node (node (lf 1351813) (lf 14362386518) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 7896161313535881281566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 8191029986742780477454) (lf 15638012103) (lf 15638012103)) (lf 7449927727)) (node (node (lf 81605370723245044590043142) (lf 102263507484730) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 91277957943850287122169894) (lf 113258019799094) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134467) (lf 7010483406417541988374) (lf 14430134467) (lf 14430134467)) (lf 2056411)) (node (node (lf 711652314142883974) (lf 113261241024556) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638307680279) (lf 1022413881831981068) (lf 34638307680279) (lf 34638307680279)) (node (lf 6376087579) (lf 7010609514903689986084) (lf 6376087579) (lf 6376087579)) (lf 3522863)) (node (node (lf 52228882882575) (lf 1032268) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819226783) (lf 1022421581366280248) (lf 12819226783) (lf 12819226783)) (lf 9003074085041039229124) (lf 3457387))) (node (node (node (lf 335897) (lf 1032197) (lf 335897) (lf 335897)) (node (lf 11342766245) (lf 810742499382820908) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921925) (lf 7969714093854136991758) (lf 44535388921925) (lf 44535388921925)) (lf 111830139851395718072385586)) (node (node (lf 3288473613) (lf 113258624057422) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 7896161328929044070458) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771093) (lf 8191183113528157863958) (lf 134704738771093) (lf 134704738771093)) (lf 3547567)) (node (node (lf 10805780631) (lf 11677859886) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 1022420479438716948) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451415) (lf 1044938479454617648) (lf 69825364451415) (lf 69825364451415)) (lf 3522875)) (node (node (lf 122606218076311) (lf 119861129461846) (lf 122606218076311) (lf 122606218076311)) (node (lf 1515681) (lf 1022439174492110918) (lf 1515681) (lf 1515681)) (lf 9076843046387410583718) (lf 3424633))) (node (node (node (lf 1646745) (lf 1026915281966759980) (lf 1646745) (lf 1646745)) (node (lf 11611234467) (lf 7822257252446690033710) (lf 11611234467) (lf 11611234467)) (node (lf 122609573945543) (lf 7674701296663068655630) (lf 122609573945543) (lf 122609573945543)) (lf 8121131109)) (node (node (lf 1543675923) (lf 119855693889626) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 116556554731596) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 7674566195271317061658) (lf 122610110882003) (lf 122610110882003)) (lf 3260687)) (node (node (lf 10404369013426501148690) (lf 12482723894) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 105015911276699) (lf 1022405086678351898) (lf 105015911276699) (lf 105015911276699)) (lf 122610245099679) (lf 3391821)) (node (node (lf 158331889238040) (lf 15301853284) (lf 158331889238040) (lf 158331889238040)) (node (lf 97926681115943860034904068) (lf 5903651734897633214476) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 109412288176133264657432618) (lf 3506559))))) (node (node (node (node (node (lf 90119) (lf 10604306462) (lf 90119) (lf 90119)) (node (lf 10805829777) (lf 1015920) (lf 10805829777) (lf 10805829777)) (node (lf 1026937276495052932) (lf 7010483400919983849484) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1958115)) (node (node (lf 1812045835) (lf 98964972421172) (lf 1812045835) (lf 1812045835)) (node (lf 12550758563) (lf 954858786031042606) (lf 12550758563) (lf 12550758563)) (node (lf 122609439662223) (lf 1044957168870866958) (lf 122609439662223) (lf 122609439662223)) (lf 8389566517)) (node (node (lf 12013707411) (lf 126452897923174) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 8322416716) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 8191147086930162090010) (lf 119311441649815) (lf 119311441649815)) (lf 3293461)) (node (node (lf 120407194820747) (lf 14630469686) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224218816401005428890) (lf 127558583795738) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 14967054497) (lf 3260753))) (node (node (node (lf 1335443) (lf 622597) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 837756400431480862) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 5682272792713718054926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389501005)) (node (node (lf 81000834017446539126980612) (lf 8926101558) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 981883683135504436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448465) (lf 5903651740395191353366) (lf 14027448465) (lf 14027448465)) (lf 7986798647)) (node (node (lf 954846693886673028) (lf 117658348077086) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 6936804533563976614036) (lf 1035945570361720918) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691760790363645214744) (lf 8191183119025716002848) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3178789)) (node (node (lf 52229017165847) (lf 12483264570) (lf 52229017165847) (lf 52229017165847)) (node (lf 34638576148511) (lf 1022420480646676518) (lf 34638576148511) (lf 34638576148511)) (lf 1876069) (lf 3391845))) (node (node (node (lf 319495) (lf 14630838362) (lf 319495) (lf 319495)) (node (lf 783718705347707014) (lf 963857189192777758) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 7010456380421731205134) (lf 15638077641) (lf 15638077641)) (lf 16040911023)) (node (node (lf 6420178585566483398790) (lf 1026922978548154426) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155279) (lf 116556554731574) (lf 105015240155279) (lf 105015240155279)) (node (lf 5973385299) (lf 8191075027137100775446) (lf 5973385299) (lf 5973385299)) (lf 14093884496544902529118)) (node (node (lf 1677910037) (lf 11543707692) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 1022408384407977998) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126021967331868826) (lf 8191210143922015158310) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3473717)) (node (node (lf 86441664369572064459407374) (lf 13825343566) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819308721) (lf 1022439173552586808) (lf 12819308721) (lf 12819308721)) (lf 1892455) (lf 3457393))) (node (node (node (lf 1253511) (lf 963857190602063902) (lf 1253511) (lf 1253511)) (node (lf 12416524453) (lf 963864886579478572) (lf 12416524453) (lf 12416524453)) (node (lf 100344827885064449117683724) (lf 7010510423617259749390) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2023651)) (node (node (lf 9731956877) (lf 1026937272199315540) (lf 9731956877) (lf 9731956877)) (node (lf 62125695672361) (lf 963872583160873018) (lf 62125695672361) (lf 62125695672361)) (node (lf 1098995421161226388) (lf 7674701301061115166742) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260681)) (node (node (lf 14563877013) (lf 102266661453876) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399003) (lf 1022408384944848918) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364418639) (lf 1044938479991488568) (lf 69825364418639) (lf 69825364418639)) (lf 3547567)) (node (node (lf 122608365592727) (lf 14362329174) (lf 122608365592727) (lf 122608365592727)) (node (lf 13356277955) (lf 127558584352862) (lf 13356277955) (lf 13356277955)) (lf 1049465172316979368) (lf 3375485)))) (node (node (node (node (lf 548875) (lf 12080021509) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 1032316) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 6936768482219049484300) (lf 56630687948871) (lf 56630687948871)) (lf 1859755)) (node (node (lf 9597722763) (lf 954862085975212084) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 981880384600621102) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297806) (lf 5903651739295679725588) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16443547829)) (node (node (lf 14161207443) (lf 8926511224) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286629) (lf 963883577471844430) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653068439) (lf 8191201130125690634266) (lf 135804653068439) (lf 135804653068439)) (lf 3227927)) (node (node (lf 837756402512576650) (lf 983094) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570860085) (lf 855771896774901792) (lf 68723570860085) (lf 68723570860085)) (lf 1777825) (lf 3424599))) (node (node (node (lf 1089541) (lf 13825064965) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 963857187447865374) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286983) (lf 6789077437138304417806) (lf 5973286983) (lf 5973286983)) (lf 15906668716)) (node (node (lf 94567664820356) (lf 117656670355510) (lf 94567664820356) (lf 94567664820356)) (node (lf 1433647) (lf 98964368916532) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 7010456384819777716246) (lf 6107603027) (lf 6107603027)) (lf 1693419988264583256)) (node (node (lf 47832447049751) (lf 10604118046) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 125352782299236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 8191210140623480274976) (lf 14564384969) (lf 14564384969)) (lf 3211559)) (node (node (lf 17044242358287) (lf 14362001484) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705567) (lf 1022435873809694758) (lf 69823216705567) (lf 69823216705567)) (lf 107598678076771388835266596) (lf 3408231))) (node (node (node (lf 1368199) (lf 1106032) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 1026907584781385758) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 6493974567954688507918) (lf 6107537483) (lf 6107537483)) (lf 13577312605488510795824)) (node (node (lf 7600842271574514024582) (lf 117656670355532) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 8322416694) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973385285) (lf 6789194535126662774806) (lf 5973385285) (lf 5973385285)) (lf 115457101795695841518534718)) (node (node (lf 2214797333) (lf 102266258800686) (lf 2214797333) (lf 2214797333)) (node (lf 66524279136309) (lf 936826794463068174) (lf 66524279136309) (lf 66524279136309)) (node (lf 6107603021) (lf 1044936280431329328) (lf 6107603021) (lf 6107603021)) (lf 3277113)) (node (node (lf 88521357582479) (lf 117661971955796) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564833) (lf 127558584074300) (lf 1564833) (lf 1564833)) (lf 135805324288199) (lf 3424627))) (node (node (node (lf 1253509) (lf 810742499852582956) (lf 1253509) (lf 1253509)) (node (lf 15637881001) (lf 94566322405420) (lf 15637881001) (lf 15637881001)) (node (lf 52232238784583) (lf 7010555459613533536270) (lf 52232238784583) (lf 52232238784583)) (lf 2056403)) (node (node (lf 10805715085) (lf 116557293256788) (lf 10805715085) (lf 10805715085)) (node (lf 11879702697) (lf 1026922978078392378) (lf 11879702697) (lf 11879702697)) (node (lf 52232775721031) (lf 8191327228716233981974) (lf 52232775721031) (lf 52232775721031)) (lf 3244301)) (node (node (lf 7969822190145161576596) (lf 117659824472116) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550665754) (lf 1130507970141470742) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070935) (lf 8191210156016643063868) (lf 14967070935) (lf 14967070935)) (lf 3260741)) (node (node (lf 8191210140627843104918) (lf 14630715482) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8338874188302428700867) (lf 8190993956846249820172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 909421) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 442373) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 783713204902936606) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768226848774) (lf 8191210129628363997196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1941613)) (node (node (lf 11476787339) (lf 1035926879268028468) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292645) (lf 95665968250926) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523156041) (lf 7010501419716539875348) (lf 44535523156041) (lf 44535523156041)) (lf 8523817079)) (node (node (lf 1220629) (lf 94568603549726) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 113258020077646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 8191093047033168429088) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162395)) (node (node (lf 981886983751221386) (lf 113262180548666) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1423205656064065580) (lf 1022408385884373028) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 827491) (lf 3277145))) (node (node (node (lf 565253) (lf 14228168788) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 7822347315643144585246) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490512069) (lf 7305586271203111387150) (lf 13490512069) (lf 13490512069)) (lf 7584210991)) (node (node (lf 43433863667727) (lf 8926396470) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994319) (lf 102262903357494) (lf 34637904994319) (lf 34637904994319)) (node (lf 14295916739) (lf 6493974572352735019030) (lf 14295916739) (lf 14295916739)) (lf 1040507)) (node (node (lf 118207768879251) (lf 11543167020) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638441930791) (lf 15571116155) (lf 34638441930791) (lf 34638441930791)) (node (lf 977398781112287384) (lf 6936768495413189017636) (lf 977398781112287384) (lf 977398781112287384)) (lf 3359023)) (node (node (lf 52228882915343) (lf 917580) (lf 52228882915343) (lf 52228882915343)) (node (lf 69823216607263) (lf 1130506872374657072) (lf 69823216607263) (lf 69823216607263)) (lf 134705812644005) (lf 3359083))) (node (node (node (lf 204817) (lf 1089660) (lf 204817) (lf 204817)) (node (lf 3288670245) (lf 86869875294238) (lf 3288670245) (lf 3288670245)) (node (lf 13893197963) (lf 7231844330904412749838) (lf 13893197963) (lf 13893197963)) (lf 974947)) (node (node (lf 3288473615) (lf 8926396492) (lf 3288473615) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 7822347331036307374138) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311307530389) (lf 8191147084731138834454) (lf 119311307530389) (lf 119311307530389)) (lf 3293443)) (node (node (lf 5972959257) (lf 117659421818926) (lf 5972959257) (lf 5972959257)) (node (lf 11511025036863824265240) (lf 1022405086275698708) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 191321063718988) (lf 7674692308155511570480) (lf 191321063718988) (lf 191321063718988)) (lf 3440955)) (node (node (lf 122606352326799) (lf 14228062292) (lf 122606352326799) (lf 122606352326799)) (node (lf 1548449) (lf 127558584090686) (lf 1548449) (lf 1548449)) (lf 9076870068535266394310) (lf 3252619))) (node (node (node (lf 1384593) (lf 954857687928700972) (lf 1384593) (lf 1384593)) (node (lf 3959808043) (lf 954858784151748654) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465358) (lf 8191183109130111352846) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9224480056518695862450)) (node (node (lf 14027202705) (lf 117656670666838) (lf 14027202705) (lf 14027202705)) (node (lf 797232803100295312) (lf 102263038115898) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232641372183) (lf 6936696432321592819738) (lf 52232641372183) (lf 52232641372183)) (lf 3162383)) (node (node (lf 50031738740763) (lf 12080578612) (lf 50031738740763) (lf 50031738740763)) (node (lf 105016045559979) (lf 1022435872735952918) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967038111) (lf 1044949475913236548) (lf 14967038111) (lf 14967038111)) (lf 3227975)) (node (node (lf 1318945) (lf 15301738596) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 6493929530858903093260) (lf 55531042086981) (lf 55531042086981)) (lf 909355) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 12482723845) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 954849988058726430) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023109831) (lf 5682263785514463297550) (lf 127008023109831) (lf 127008023109831)) (lf 7584194605)) (node (node (lf 7453250302387237781643) (lf 98964973010996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 927840487606960180) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843418185) (lf 1044936278552281108) (lf 62127843418185) (lf 62127843418185)) (lf 8523800679)) (node (node (lf 117108257235091) (lf 102265185058846) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973625493) (lf 981901275321548884) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 7674638256163890004000) (lf 1777753) (lf 1777753)) (lf 3211553)) (node (node (lf 34636831121435) (lf 125356808634426) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685058221) (lf 1022431475628900388) (lf 12685058221) (lf 12685058221)) (lf 1876195) (lf 3277149))) (node (node (node (lf 1613957) (lf 14362402902) (lf 1613957) (lf 1613957)) (node (lf 88859811120682653817520134) (lf 8043735266125826129950) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 1044917586451677198) (lf 14027399365) (lf 14027399365)) (lf 8523735119)) (node (node (lf 113810124972175) (lf 927843786745823290) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943850287122169870) (lf 963886874261880886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 7231844335302459260950) (lf 14430134419) (lf 14430134419)) (lf 2056379)) (node (node (lf 7895918115861830975622) (lf 116559775957036) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 1022420478901846028) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586587) (lf 8191210142822503530532) (lf 6107586587) (lf 6107586587)) (lf 3211569)) (node (node (lf 52231030431767) (lf 116562057658446) (lf 52231030431767) (lf 52231030431767)) (node (lf 105015911243935) (lf 882806688678707256) (lf 105015911243935) (lf 105015911243935)) (lf 9003074085041039229092) (lf 3285391))) (node (node (node (lf 598041) (lf 1089662) (lf 598041) (lf 598041)) (node (lf 11879653543) (lf 837764097147093036) (lf 11879653543) (lf 11879653543)) (node (lf 5436448837) (lf 8191075022739054264334) (lf 5436448837) (lf 5436448837)) (lf 2023669)) (node (node (lf 5435957261) (lf 113258758275150) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 8043735281518988918842) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109380) (lf 1044936278686498838) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3383707)) (node (node (lf 12416393367) (lf 11677925422) (lf 12416393367) (lf 12416393367)) (node (lf 101716906541208) (lf 1022431474555158548) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232909938719) (lf 7674701315354766327856) (lf 52232909938719) (lf 52232909938719)) (lf 3244349)) (node (node (lf 105014032031887) (lf 125358687682646) (lf 105014032031887) (lf 105014032031887)) (node (lf 1450145) (lf 127558584156230) (lf 1450145) (lf 1450145)) (lf 9076870067985174806694) (lf 3449251))) (node (node (node (lf 1646761) (lf 94566926385196) (lf 1646761) (lf 1646761)) (node (lf 12550774955) (lf 8043618181331607306286) (lf 12550774955) (lf 12550774955)) (node (lf 131405666967751) (lf 8191210130727875624974) (lf 131405666967751) (lf 131405666967751)) (lf 8121131093)) (node (node (lf 1812111379) (lf 119855693922394) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 116556688949324) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 8191075029336124031002) (lf 122610110881991) (lf 122610110881991)) (lf 3178773)) (node (node (lf 10404369013426501148682) (lf 622646) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 105015911211163) (lf 1022408385213284378) (lf 105015911211163) (lf 105015911211163)) (lf 122610245034143) (lf 3457359)) (node (node (lf 158331889238032) (lf 15436021862) (lf 158331889238032) (lf 158331889238032)) (node (lf 125908377182403) (lf 8191048000041778364428) (lf 125908377182403) (lf 125908377182403)) (lf 1958125) (lf 3539327))))) (node (node (node (node (node (lf 548871) (lf 11543814188) (lf 548871) (lf 548871)) (node (lf 1319071) (lf 1032304) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 7674566187574735667212) (lf 1630279) (lf 1630279)) (lf 1958091)) (node (node (lf 1812062219) (lf 837768495663366196) (lf 1812062219) (lf 1812062219)) (node (lf 12550758539) (lf 954858786836348974) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297862) (lf 5903633724897170210836) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7852564565)) (node (node (lf 14161191059) (lf 8926494832) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 8043735292514105196622) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 8191183115727181119514) (lf 135804250415255) (lf 135804250415255)) (lf 3326229)) (node (node (lf 120409073901723) (lf 15301640246) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227823600260169882) (lf 1022408385615937568) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1827025) (lf 3342673))) (node (node (node (lf 1597587) (lf 1089612) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 837756400565698590) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 5903633721598635327502) (lf 1646665) (lf 1646665)) (lf 8389500973)) (node (node (lf 774698310208405636) (lf 113258623778870) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 981883683269722164) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912791167120) (lf 6493947550754970746902) (lf 114912791167120) (lf 114912791167120)) (lf 7986667575)) (node (node (lf 954862087049461892) (lf 119857371365406) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759972) (lf 117656066588758) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103972048106303450790821912) (lf 1044936279357587488) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3227941)) (node (node (lf 34636831121423) (lf 12483280954) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216705591) (lf 1022421580158320678) (lf 69823216705591) (lf 69823216705591)) (lf 64328208785445) (lf 3424613))) (node (node (node (lf 581639) (lf 15301910628) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 963857189998084126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 7305604285601620901902) (lf 15638143177) (lf 15638143177)) (lf 16040714415)) (node (node (lf 7600770206283894702214) (lf 102263507779642) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131403519221903) (lf 117656066375734) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972369477) (lf 1044923084546768918) (lf 48933972369477) (lf 48933972369477)) (lf 14093884496544902529086)) (node (node (lf 2214797335) (lf 11543740460) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 792711606386950158) (lf 1515577) (lf 1515577)) (node (lf 1126021967331803290) (lf 1044939578295173158) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3424567)) (node (node (lf 88521357615255) (lf 13825409102) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819308705) (lf 127558584041528) (lf 12819308705) (lf 12819308705)) (lf 13208400242012121219142) (lf 3482023))) (node (node (node (lf 1384583) (lf 981871589111578654) (lf 1384583) (lf 1384583)) (node (lf 15637749925) (lf 981879285088993324) (lf 15637749925) (lf 15637749925)) (node (lf 1695823) (lf 8191102044336818536462) (lf 1695823) (lf 1695823)) (lf 2023635)) (node (node (lf 10805715087) (lf 1035944471454072916) (lf 10805715087) (lf 10805715087)) (node (lf 62125695672337) (lf 981886980865081402) (lf 62125695672337) (lf 62125695672337)) (node (lf 1098997070629994644) (lf 7969849206241004863510) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3293449)) (node (node (lf 12416458905) (lf 12080218164) (lf 12416458905) (lf 12416458905)) (node (lf 33539064422427) (lf 792716004433461270) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232641437727) (lf 8191210153817619808312) (lf 52232641437727) (lf 52232641437727)) (lf 3178821)) (node (node (lf 122608365592719) (lf 125358956118106) (lf 122608365592719) (lf 122608365592719)) (node (lf 13624713411) (lf 5534662810227242549260) (lf 13624713411) (lf 13624713411)) (lf 1049465172316979368) (lf 3391869)))) (node (node (node (node (lf 548899) (lf 12080685108) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 774706005648179230) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 7674638245168773726220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2056363)) (node (node (lf 10403029131) (lf 963869285229969460) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350157) (lf 1026916380874407982) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125265038) (lf 8191048004439824875540) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16443416757)) (node (node (lf 12013756563) (lf 9060728952) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286613) (lf 963883578277150798) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 8191210137324945391642) (lf 135804116066455) (lf 135804116066455)) (lf 3277079)) (node (node (lf 981871590588432522) (lf 1015862) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 68723570860077) (lf 1022421579755667488) (lf 68723570860077) (lf 68723570860077)) (lf 1712289) (lf 3490135))) (node (node (node (lf 106501) (lf 13825515598) (lf 106501) (lf 106501)) (node (lf 1368103) (lf 981871586225782814) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 6936651389728249266190) (lf 5436416069) (lf 5436416069)) (lf 7584211047)) (node (node (lf 1171471) (lf 119855693643830) (lf 1171471) (lf 1171471)) (node (lf 34637904994347) (lf 98964503232564) (lf 34637904994347) (lf 34637904994347)) (node (lf 6107619411) (lf 7305604289999667413014) (lf 6107619411) (lf 6107619411)) (lf 1693419988264583224)) (node (node (lf 84022336846697872777953286) (lf 10604183582) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424645268) (lf 126452159610982) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384921) (lf 8191237162221244547104) (lf 14564384921) (lf 14564384921)) (lf 3309863)) (node (node (lf 34636696870935) (lf 14630469708) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638307647519) (lf 1022439172344627238) (lf 34638307647519) (lf 34638307647519)) (lf 130307766132933) (lf 3424615))) (node (node (node (lf 1630343) (lf 1089656) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 1026907584915603486) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 6789122473134578204686) (lf 6107553867) (lf 6107553867)) (lf 974965)) (node (node (lf 1187857) (lf 117656804573260) (lf 1187857) (lf 1187857)) (node (lf 131404458745999) (lf 8456732726) (lf 131404458745999) (lf 131404458745999)) (node (lf 5973385237) (lf 6936768487716607623190) (lf 5973385237) (lf 5973385237)) (lf 3162371)) (node (node (lf 3825410069) (lf 11677564974) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136297) (lf 1022431474152505358) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389353557) (lf 7010609521500759752752) (lf 8389353557) (lf 8389353557)) (lf 3309881)) (node (node (lf 105014166282391) (lf 119860995244116) (lf 105014166282391) (lf 105014166282391)) (node (lf 12685090993) (lf 1022425979815510078) (lf 12685090993) (lf 12685090993)) (lf 135805324288167) (lf 3473779))) (node (node (node (lf 1384581) (lf 94566925910060) (lf 1384581) (lf 1384581)) (node (lf 1400875) (lf 94566456688684) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 7674638246268285353998) (lf 44535523106831) (lf 44535523106831)) (lf 1859795)) (node (node (lf 11879456909) (lf 1026938371710943318) (lf 11879456909) (lf 11879456909)) (node (lf 11879702673) (lf 102262903799866) (lf 11879702673) (lf 11879702673)) (node (lf 52232775720983) (lf 1044957169407737878) (lf 52232775720983) (lf 52232775720983)) (lf 3260685)) (node (node (lf 1269787) (lf 119858847760436) (lf 1269787) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 1022425977131155478) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967070927) (lf 8191327249606954909756) (lf 14967070927) (lf 14967070927)) (lf 3342661)) (node (node (lf 8191210140627843104910) (lf 14630748250) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1613893) (lf 8191020978444014092300) (lf 1613893) (lf 1613893)) (lf 892971) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 1089590) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 783713205037154334) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 1044942875085275148) (lf 118211393151171) (lf 118211393151171)) (lf 7584194661)) (node (node (lf 13624270987) (lf 98964972896308) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 95665968316462) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434573) (lf 6936768486617095995412) (lf 62127843434573) (lf 62127843434573)) (lf 8121147495)) (node (node (lf 10182836929063844724740) (lf 95668115193886) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 8043744303011894837332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 6789194540624220913696) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3490079)) (node (node (lf 1302559) (lf 116560715481146) (lf 1302559) (lf 1302559)) (node (lf 12685107381) (lf 1022418281489170468) (lf 12685107381) (lf 12685107381)) (lf 843875) (lf 3342681))) (node (node (node (lf 1155205) (lf 14227767303) (lf 1155205) (lf 1155205)) (node (lf 56628540203047) (lf 927828392173748254) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 7674521152677973508110) (lf 14027399367) (lf 14027399367)) (lf 8523735143)) (node (node (lf 81604190059559036492267526) (lf 8926494774) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61027123601455) (lf 8322121782) (lf 61027123601455) (lf 61027123601455)) (node (lf 14295916691) (lf 6789122477532624715798) (lf 14295916691) (lf 14295916691)) (lf 1007707)) (node (node (lf 118208171548823) (lf 102266124582956) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638441930775) (lf 1022405085738827788) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 7010555471708161441828) (lf 1794139) (lf 1794139)) (lf 3440943)) (node (node (lf 52231030431771) (lf 983116) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325103) (lf 127558583975984) (lf 12819325103) (lf 12819325103)) (lf 128108474179749) (lf 3391851))) (node (node (node (lf 335889) (lf 1015815) (lf 335889) (lf 335889)) (node (lf 3825541157) (lf 783720901484331052) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 7305631307199385174030) (lf 14698504387) (lf 14698504387)) (lf 974899)) (node (node (lf 5435957263) (lf 8926462028) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 8043708259921224646714) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134704738771141) (lf 7010591492808599076886) (lf 134704738771141) (lf 134704738771141)) (lf 3416479)) (node (node (lf 5973155865) (lf 119858445107246) (lf 5973155865) (lf 5973155865)) (node (lf 11511308765289616048152) (lf 1022407285298987028) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1826911) (lf 7969840213335401267248) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 87421577519247) (lf 14228095060) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416589985) (lf 127558584139844) (lf 12416589985) (lf 12416589985)) (lf 9076870068535266394278) (lf 3375481))) (node (node (node (lf 1646737) (lf 963864887183458348) (lf 1646737) (lf 1646737)) (node (lf 3959775267) (lf 981880382318624814) (lf 3959775267) (lf 3959775267)) (node (lf 114912858300615) (lf 1044936278149627918) (lf 114912858300615) (lf 114912858300615)) (lf 2007157)) (node (node (lf 7674638256168252850316) (lf 1026940570734198874) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1466419) (lf 113258019799116) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 7010483408616565243930) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211535)) (node (node (lf 50031738707987) (lf 12080611380) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559963) (lf 1022439171270885398) (lf 105016045559963) (lf 105016045559963)) (node (lf 14966972575) (lf 1044953873959813188) (lf 14966972575) (lf 14966972575)) (lf 3260743)) (node (node (lf 1297054836638023696) (lf 15301804132) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 97926090784102505085681668) (lf 7010438364923710062604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 811051) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 12483338298) (lf 1204363) (lf 1204363)) (node (lf 125905692565667) (lf 981871586225602590) (lf 125905692565667) (lf 125905692565667)) (node (lf 7896134315035445444742) (lf 5903624714399380570126) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8389501029)) (node (node (lf 1155085) (lf 98964502642695) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 954862085371232308) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418129) (lf 7010609506107596963860) (lf 62127843418129) (lf 62127843418129)) (lf 8523800663)) (node (node (lf 117110136283283) (lf 10603823134) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025317) (lf 1035944470850093140) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882133) (lf 8191147090228696973344) (lf 66526426882133) (lf 66526426882133)) (lf 3244321)) (node (node (lf 52229017165851) (lf 126456320278586) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916332548268) (lf 127558583877668) (lf 103916332548268) (lf 103916332548268)) (lf 1892579) (lf 3318163))) (node (node (node (lf 1105927) (lf 14630469637) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952419553286) (lf 8486457123895660675102) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270277) (lf 5903651735997144842254) (lf 14564270277) (lf 14564270277)) (lf 8523735087)) (node (node (lf 113811198713999) (lf 954865384510095418) (lf 113811198713999) (lf 113811198713999)) (node (lf 91277957943849737030778894) (lf 981901273039798326) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698569923) (lf 7305631311597431685142) (lf 14698569923) (lf 14698569923)) (lf 14020088513050675347516)) (node (node (lf 963853893275631750) (lf 117659287601196) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 1022431474018287628) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232909840411) (lf 6936768496512700645414) (lf 52232909840411) (lf 52232909840411)) (lf 3244337)) (node (node (lf 52231030431759) (lf 117661569302606) (lf 52231030431759) (lf 52231030431759)) (node (lf 105015844126878) (lf 1022425979412856888) (lf 105015844126878) (lf 105015844126878)) (lf 8707908163813707907236) (lf 3375473))) (node (node (node (lf 598057) (lf 1032199) (lf 598057) (lf 598057)) (node (lf 12416524455) (lf 94566322110508) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 1044923084009897998) (lf 44535388872717) (lf 44535388872717)) (lf 2007267)) (node (node (lf 3288604689) (lf 113258624122958) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688749) (lf 954865383100809274) (lf 62125695688749) (lf 62125695688749)) (node (lf 972894631594852500) (lf 7010609507207108591638) (lf 972894631594852500) (lf 972894631594852500)) (lf 3178761)) (node (node (lf 14563877015) (lf 11677958190) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 1022435872601735188) (lf 1531963) (lf 1531963)) (node (lf 69825364451407) (lf 7969849220534656024624) (lf 69825364451407) (lf 69825364451407)) (lf 3277117)) (node (node (lf 122606218076303) (lf 14362214486) (lf 122606218076303) (lf 122606218076303)) (node (lf 855787295642878112) (lf 127558584238160) (lf 855787295642878112) (lf 855787295642878112)) (lf 128108608659625) (lf 3473785))) (node (node (node (lf 7379454317793767374980) (lf 94566926483500) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 837765196658720814) (lf 11611234443) (lf 11611234443)) (node (lf 114912858267791) (lf 8191237152325639897102) (lf 114912858267791) (lf 114912858267791)) (lf 8121131061)) (node (node (lf 1812127763) (lf 125353251962980) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 981902372551442508) (lf 12550840499) (lf 12550840499)) (node (lf 135804653084887) (lf 8191093043734633545754) (lf 135804653084887) (lf 135804653084887)) (lf 3195157)) (node (node (lf 102815008776339) (lf 13825065014) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150620029098) (lf 1022420479841370138) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 122609976598687) (lf 3490127)) (node (node (lf 1297054836638023696) (lf 15436054630) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 954873085387358340) (lf 6125039685380314759180) (lf 954873085387358340) (lf 954873085387358340)) (lf 1941731) (lf 1105925))))))
set_option maxRecDepth 524288 in
private def p23480 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15121c3c6bd070d152e35d854a8a871aec2a145498d7615223f3c6bb0fcd02a601b80a887db16841f641278072049a092c0390249048e01c81228193012406440cd809203322eec59f0bb904f6025813c827f012c09f41438096050a0a0c04b0281032e02480ca818b012406240c78092031a056c037015904ee025813a825300e409445bd8b3a16f22e0c59d0b81176e2cf85da8bb3167c2ec45d78b3e175a2eac59f0ba9089e01d8226845700ec115422d807608b2200c03d08010ffe01e83fe880b00f42024403807a100a1bfc6bd06fd0e0635e838087071af41c143858d7a0e126cbc6b31b2d16fe2ce85be8b8716742e14e6f809239ba71cc6bb1c7138260268e088d9f1b3c0084097818a025404b86129ceb183414382850cea39ce25d84bd005539c669f8d490672333a6bfc6370b911dfe35a863d08ea1b346bf877e9cdf03ac23c8097018d39b6024804d05a90a463118217052139ae02785129cd339944dc4d159a2a324c1888d249ccf006400d818e9ccb275c2a689ee8dbb1acc36e4e639b021e8a730c5970c761a9411b85c88fe31acc3f84e5f9176154c45f4de78d02187c35fc6b30d7d363e13a8d8e8fe31afc6f387f08efb1f1c3be47518ab61b1236ec6dd0ea11ea635c827507460daa3a2c7a90f8e1d123e6c7dd09521f3272ec24f1761396e3e387a89cb318dc2e346e38faa1b8c03047238f0e07e43b187228e131f8438447cb8fd21f2c32d4e4783f2391c38647918f221bfe3f186fe9caf296c1c68a5c9cab01840508e450dc11e4e3c987d51ca71c7c1004e5181f604c26ecc15f02751bae6ec86ea8e8f1f743a34e4f8fba1f363e6865a9c9b1f543c94e4b8e361bd63f086f49c931e4c723c7d50e3d39163f186ea90db0e3c1c6886c8dcb018437287948e4f012416d44e78faa1c9a0c9c0eb00fd06460c9801f0321095612a821889bf137c33084e687d70fac1f284dc9c871ae41d38e169c6f1a9c71b478d8fba1e323adc7650eb51ec63e387b09bdb1ae41d38dec9c831ae417e83a506d51fc63f887510d8f1ad4363865706d538fe6d487e49c7b1a7431b86c49c7703a40634e398c1619bc2a44e37825a0d12703c40d0b8d35f6220807e9af71af46bd83851afa0c141838e068e2b1f8438a4e358e4238ce37280609af71af43088285050e35ea3a5c7d50e9538c613385e88e9f1e7c3a74e2f895e13e270ec5291c3938b62e885e69c5718c436247bb8f7617ea701c6bd0ce60c141838e030a9538a625f802a9c4f133c6b94e258d7a151433983868fcf12cc2a146d78dae1f9a711c4970c991b7636e87e50d7d388635e8283076e0e0a70fc0c309193846708878c9c3b12c428a4e1b8cc619cc2704da38d7a062c22c8da31c311b2e35a86ca9c331af4143818b0709385e35086c89c2b04240a14dfb896a12dc01545198d7a061c6fd45138a32199c2894e138c7e1ad435083b10d8d38463ee87f69c1f1154228802a9c1b1ad434e86370d8d382e2cf8643083a1aa42ee4e098b3e168c12347b59b121b123cdc5fb0fca1fcc3da46d98db21e6a3ccc7e90f31381e22c8e029c0b026c0c48e0388ae00aa6d2cda50f313806013818e9bff1ebc3fb4dfd8b42168c0154dfb897215ec2a54df98d3e15943624df78fce1fa43e047359b021efa15dc61d0576192c39a87f30f7d37d63188df38d6a1b1a6f8c0c305060ef416b4dc58b3a18ac6e2473b9bce1fc236dc6db0e751cde39b87af8fba1eba15dc27105be0aea6f7c7f70d891ede3db85fa9bdb0bf41b54deb816a04b40e24de984ea0bf41b846c58d6a1b126f3c7f30fc91ce63e387389bcb091432282489bc7013412286450015378601b8dd702451b963de86e49bbf0f94210432f8076096c106822a864b0c94331832e814f00dc14e80a69bbb053407e811703f6376e37f8dd98fc61c720bec4b90a8905ee0be800902f5375e08381050ce9375617f837e9ba710dc23e84a689ff19a4339851089f713ec27f86749ba300e40b1807e9b7b174421d8dbc9b9f083411482271b9b1a341944dcb841a08a26e4c329064a1a3413385e69b8f0ca434785b30805371635e827d0c250a7e0b584471b8902ae01b829f015536f60268dbc9b8b013412f807e9b87040c0914dc184b20d526dfc10302c6048a6dec2490052108a6ddc04f087601fa6dcc4b3031d36d601b80a687af01346da400b84b636e2000c00b00020864311821a87a30f1c1eb83d11a9d36e6026820d049136de026825f1b6b092400b807e8ee31f843b84db38d6a1a841d986cc9b63061c6d7c3b91b4136b62598d998d7615bc6cc4dab8c8e12420c2c181030a00aa6c5c4b90d76362c2a58457084136a63f987509b4f1ad417e86a106e2364c3634da58dae1fd26d1c6730a95178e2f1854a9b431af413e83990705367e0fa834707bd16b62ca86890c4616b26cec2ff065916ee2ce85ba9b3705d41b841c1825a07026c8c6bb1b21366622985428af31aec25c857908a6152a6cbc6850c4e0e4435f4d958d6a1b24365864f0bda1afa6c9c7f50ea71fa43a94d918972114c2bc85429b1f0bec1b545ad842e16b26c6c4410bd1362e22984b90a9536262fd87f50f6f1fa43db4d878cf2189435f4d8585fa0dba6c1c305049136063f987f09aff1b643fd4d7d8a9219cc1c24d7b8a92178e25f84c1005517862f0807d0bc5) (q (ReplayFast.packedGroup 6 0x3b2c0624f6589a203ec08d472381c21c8c2504f63860a0a141c2470788520f8c08c870707ed3d860b08124800b00140514f5f8e121cac0978239032e0ab40624f5d805e037436945af888211e42d786128a07173428184229eb70364017804301f63cbe79786de9afb059c0738d7c9eb3017c02d80570f271e4c2924215842a0fe27abc68d0b853d563bc8712891f13441f183f6891312242474f538cba199c27047078ec61c1a7a8c1091bb13d3e1ac83de9e9b09b47764f4b82a203ec27881329e9311fc06445af8b5e10027a3c30306b93d162db84029e87043c33a4f41894a107a191c267004a375c1918f3f8b6a08aa79ec25b04893cee2db85ea9e7313640924f378b9a179a79ac10302493cce07e81189e63023c0544f2f8dfe0462796c5b308013cae04c818e8def020c05c80a31c8a1bda781c1171e0604c23abc3030055135e2d984d708051b1e04680e5018d196635c86550f761d5c3fc86c68cab195432c8f299be63c9e6c9836a9e4b03c40544f2384c608aa11ec20b043608f42d285c50bcd35f601e8d7c9e431e7c3574f1f8dce1f5a32bc65706d53c7606a80d31a393c6e04380b89e33038406b8c4c9e2f10cc5ef4f158c4e1a0c35f4f139ce61452788c69d1c1a37fc3e24f0f8cd219cc28a42bd84ea0af23f4c4350fd13c363cf87f68433082c10c4299853208a2785c16502513c2613e83829e0f0c1c1c24f0582b60502781c6ff0e153c06047818e815b03940564eff835a314a77ec387060e050a76ac4ab1da93bee14183869df3042409e4ef785f20d0277ac2711d913bce34786749de3084c2d54eef8c861aa420e85d49ddb111c2f54eeb842e1a242d54ee987661eaa773c5f906e13b961da8ee48f930e343e44ee58c7e1b2a771c3991d391b563b086d49dc31a5c7274edf871a25ca76ec27905ad3b6e34686749ceb0bfc73a8dd49c2338447174de98d1a37a276cc6a90ce93b5e34685ba9d970edc7654ed5825a147c27c4ed382b204ea768c2250b793b3e6ff8e608fe70bfc1c046418c821fca766c28707053b2e1418e909d9302d432082bc9d8f050c70a810b070138d671a81f69d8b1b8c37c4ec385fa38da760c611054d3afe09686a71c5d3af617e836c9d77057c0a04eb980ee100275bc43508013ad627084df1d671a2c2004eb189621382757c68f06513ab620c802a9d570bfc1944ea987a60b4a753cced0342320a752c15b02753a8e112862b0b853a8632386129d3f1384194851d068e1ac274ec27d06fd3a6e17f86749d3302540664e9784fa3a4274ac2851d270a1c6fd4e91872e37521f4c3e907fd3a3e1db8e3a9d1b1474356473b8e761afa3dcc20f044d1e3e3c787b89d1712c426e4e898276145a743c26104893a161fb876300c13a0e33d85a89d031e243eb4e7f8f961fd273ec28305b539ee1a383269cf3024c0624e77821239660ae813a8e831d043704e5182c6048a71dc28306fd385e04980cc9c0f375c0914d7f8c4235fa6f4c225064d37860498e3a9b9f024c0634dc785de0bb403f4da781d6032a2f2c26b0bc9366e17982f100fd363e084813a9b17144c28884bd027536162b684b90a8535fe1fa85a889ef1e3427b47f384e21eea244c60709111fa61f284228fc7147c35647e1807a371a04bc049012d0aee16f82ba8fbb05846f045e38d76178a3edc03b1b9d1a8e3518e068fab013c6c547d38d72366a3e8c3a71b4d1f3e2cb8d7e8f931ae46c747c7808639423e2c5971cb1095601982548f7b0e8c6f447ab8d6a385a2d4c5950b51045e01881168b8f165c2e3421b8066086a10cc03304310fde01a83f687f300d41fc40a5805e0292050c02f0141028e01780a28267010c0994131808604c2097c043025d046e018811a816f010405b40b9808202e205dc041017508ee022823a847b011411e4239808a08e21fdc03507f508fe022823e823300c408c47a58d723612208c0470821104e0238412881f011c2074415808e1052364c6b50d911cc63f487308ef71fa43bd47a18fd21e92373c7f30dcd1e263f987aa8f0b1fcc3c440118f7a00423b6c7bd0ed91ca63de87288ddf1ef437746fb8f7a1bea3bbc7bd0f091dd63de87768ed71f543b5470d8faa1c32380c7d50e011d963ea87748e931d943a447338eca1cca38cc7650e311e3e3d0878e8e2f1e8438b47bb8f8e1eea3d3c7c70f891e7e3ee87da8e871f743a1476f8fba1e9a3b1c7630edd1e5e3b187968f0f1d8c3c347798ec61de23b0c79f0ec11d063cf87408e5f1e7c39746d18fc61b423b4c7e30ed11b3e3f086ce8e571f84395465b8fa6196a3dcc7d10cb51ba63e7865a8dcf1f2432d45fb8f7217ea030c6e900c11b8637380608dbf1b8403046d38dbe0182008c6d300211b5636a80108da31b4400845c98b2e17221b5c6b906d50dc635c837086db1ae41b6436f8d720dba6c3c6b31b0d1b3635a86cc8a831adc2a045ab8b2a16aa6ecc04b1bb138ee0248e3a9bc7096c6f14de5809a3792053c0ef014d377e0278dde9be3191c6f84e15809638526fcc63d1bf105f635d817c9bab1af46ea4dcb84b6372a6dfc0391b7d36f61308dbc9b8700e46e140ab81e202aa122c04d0489091e026824684930134124424b809a092a211c04f0845109602784248843013c210441f809e107a114c03b0451360e0268d828a8f1aec2a345458d76) (ReplayFast.packedGroup 6 0x3e400f8bb3176a41c47b6868d091e179a839c0c718d541c61848101192e0424680810b01f21974194850d20ab0f6c68c450d82ba016c02b81170dfe1c740fb819f20aa14346ac506f80be016c07c801f091f01dc21d8445088e11046a98d551aae3544268811b0e061db4247845f20db02a4606506b821a00947b6831b1e7d41a612687090ee203e401284f1026610542e28235049234fa832c151004e419407c81190dfe1c7402b8200a0cf06840cd8ccf02123402832c4c309a2418e1ff8d50a0c30f9421a83fea0bf02140514777829a06943bb505d8856103a82dc1470332391c09850598966152282bc2cd1a9d41560cb81990282333a004c0092083160c6ac503b83423cce7b58c6a8eef03ec6ed43e1821204fa004c58d1a32002407083e0801314a42c68d19207641540fc800907c3162c6aa40098e3a1bfc38d86f50a52163468c903b20aa14c429984c307c2354426c8c9702323ccc07c800901f634048208ccf18d6075c09e43e18e421ddc38e8769085e117439183f7209a119c1f0841f1aa540ee0cb819f034a40ea82ac58d1a3214a4299814d028e325c6678101027d40ee667903b1a01414e2598544863b094c1278d49063a34d2828c015003601fa827cdd702490c6e18f831b0ce94136215846d0941412e23180a29c6b010c0cc8e34a0930f9c2005047888611ec27e841ea08b0c6c1155043834a3fb2799c14d1e65410623881a901713d162208f44a07f11bc05c503d835a3c6a797c0311e5d2676018815108663cba4b8c99d12e20e344fc41dd83ba39e279cc1031e710296041845f014940ee0af8ef8a0732484493855f126540de01b80ed00fd11e623c84830c2540d63b48772a06719e435f4e699cd240c48198553135d40ce4e790318a9e15444d542c78afa150a160c2c1058e184a0edc1db1df140be2788130a05b03f418881169e77110479d4e49899e07e47248524a05716d419743558dc21d3c1aa5029828e03fc0cc8e47025d409e07e8151099e04643c8c7910a49409612b833706a9408e242841ea043093c105821aa03f12146e740038eea38cc001840ea03b025416080c89bb707e46ed8118a03711142535019806a10c47195017810e02da80ac4f116f11e862d587a10f59404e0498dfc969f034c5a7501197ae10bc5ef4e5d9cba2e7a807c3130431403601d80370551402e06c808501413c8e2ce85a31e452e660ac810102492d5e5cc8b5b061a2d5a5ccc30f06222e62804cba5061e2d62803c079044604a2802c0d901c22cfa801c7610dc1400600c806301513fc618e8ff09fff02340644ffd85662d4a7fdc6171f0d3fe60b081289fef048c2704ff58206049a7f9cdc300ca3f7a7edc1591fb53fc62ce85a317b53fbe00f80a89fdb051c0984feb8eda1c3a7f4c59d0b46099c1154fe789021b1a407c80f102601fa7f2c43d08013f7e01c8fde9fc72e7c5b08311178d1d063a082e897c30cbc1694bdb84ca08aa5bbcbdb17c213c45bb4fe1845e0b527efc103011e37f27eec6310d2a37ca768c68d1da138b621d8e2c8dcb1b9429247958dc21d3c6e04527885a0f8c26884130a4e1dd43ca4fdb8202048a7ecc6ff02353f5e0af85051fab10e429a4e2d84c238b22e9c5d304913f4e229848c9fa3142428786749f9f1bfc08b4fcd84be09227e5c10102b204fa7e4c0ef1b693f1e12e826b0bb53f16115832f04ce175a743c305050a0dfa2eac5dd1d0e17527e1c5c304ce16ea7e0c18b1d993efe0b28dc283e7012c02481f29f77061c4ab8fba9c5318441428e290a853ef67dc83849f77061c7dc838692af19cc4ab4fb98c220a1414385e29f6f1a846f94f739ee61f5a7dac6a91ce93ece2cf86a91de712c47794fb18e761b124aac95512b51a8e2cb86a29f5f10747778fab0a3617746ec8261004a09127d6c4070926121a7d3c15d02813e863f687a70c91380e039813a92ab25544b049578a961164701495592aa3e9c7d089569b3b08746ce4fa19b5a3e844a94fab883a1aa42884fa79f4e257a3a8c69f0ea13e9e2a8894e92ab25544a84e538dc6394a4aac95f0c322554318895d0d2a3e9c3624fa98c560a9a7d3c7f90f4e192424b894e92ab15942af895512ae12e42ab855f0ad6255c48b81870a893e9628c81870c220e1a7d1c30d0b553e864af8553129d3e7e0c383809f3b1fdc3cf86ac8eaf09ec13f87569f371d6c3fe8df29f3315b40be4f779eee16aa39ec0db05d20284722873c9f2f3ddc3564f959d02171a7c9cdf30bea0daa264c7430f3e393c18b84c90d613e463dd86e89f1f11042004f8d881a37e42b287f90efa11ca7c5c27306d53e2616e864a9f0f18c434a87491be53e1615182a905e602a2749c6731ec63a4c1c241c18766070273dc7f90fee396c3cf85ab0d5e084c73d4f838cd20c9a7bacf750ff13e062b685109b3b0bfc6ce832702c604927bfc5b709c53df6112862b05453dee3d087c09e433c843fb4f798b561abc7bbc7a10fb13bc672d8ef09eeb1e9c3254f739b021b127b8c685071a1afa789c7350d893b463158ed09ceb1af473a47498e6a19221a2ce61046e1ecc3a483448def06b437b4135804a007c09a8f129ec3375c7b04f6f81a6066c0fb4f6d821a042c33a4f6b811a0394054476581ae028c376876508de103a140c281048619141694f69804a07347524f67831a))) (q (ReplayFast.packedGroup 6 0x111c2208d531aae35441918c970fb60c241a4822b0b4a016a191c1ff1a92356c12b8d3504a634fc126802517662ed4191405383fe35246ad82571a6a094c69f824d004a2ecc5da8053064738b4191405383fe35241298d3f049a0094029824880b713441f18f4b1fd60fe2029c02703fe352412b8d351ab61a447a28d51192e094c69f81e5199e016c2e285d11aa6014c6ab87db09e20d4c2934053804e07fc6a482571a6a356c3488f451aa2094c69f85d11aa60f8c012824d0e0e173c2e28f3f192e0794667805700a62ecc5da85cb0a6a05a468c87770cea04443b9477783fe35240f28ccf00ae014c08787739a02066481483491bb9172e0ff8d491ab6095c69a8025049a08ac2d88f3f044e094c69f81e5199e017c02d80f9003e006c00a8bb3176a13a473984130b9619d43bc82a7021e1c4c6808131033234643b6c169206d1c1e01381ff1a92095c69a8d5b0d223d146a88c9704a634fc0f28ccf00be016c02b80f906120c0c6e485c50ba2354c1f187db1aae1c1c27484130ee61bfc269811a8e0f14d40b48d1909a61ddc3838d5908ba16062c08d548d2307fc34883031d5d1a4600d8015004a007c6fd81ff1a92356c12b8d35049a08ac79f85b70012138a2e5c02504f2091210ac5cb0bd107fe6ad801b002a009400f81ff1bf609340138bb3176a1db464b82151aa610ec2e98d3f049e34d4348868f063617342818f7f0bcd1a46348822b1e7e3dfa3b6c11f1bad08560f28ccf049a085418486911aae13c412681ff0986017c02d80570d22355c1ae81670f26346210ac11503fe130c0f28ccf00be016c12680f9003e046c37e8709042a354418e8d5720d240bc23381970eda0d740398167018e34648338c6a8edb006c00a8025003e37ec27dc68f09c10c762208027176a05ac14f84d70d223d1c1968fb30b6e179a10ac0f900b607fc261811b0e061db40f28ccf00be09345da83e30fb60fe46ab85a502d60a7c22386910bce3d1c7d941ff83ca333c02d8057049a03e40138bb3176a07fc6a9821506120c0c6ad831d192e3d341968f451aa21f6c6ab816b053e111c27d84e920a235641048fcf1a313d3618e8c971ab6085418481ff1aa6079466780270d1a14346a887db1e9a355a18ecd5b042a0c0c126802517662ed40838321063a19d469f8e2d8b9e09223edc4f100be016c7b284d10f2116ce7b58edc846b150c73442159ab616cc0ff8d5303ca333c02f824d004a009c3488d5709e208542d287db049234fc1278d351e8a35441f18dd7192e13441fc87670ee21c2420982351e95375e0b1835c8fb707946678d53049a1a446ab84f100be016c02b80f9003e17141ae807302ce34643ed841508ce080438d8709205e065c83390728fb71de4389902f03460f246a7421583ca333c1268025004e2ecc5da822b1a6a093c69f82490b8a173c6eb8c97042a1f6a348c16b06b908561f1805f09e2104c3b986ff0ed208522d9c1ff1aa60794667805f049a00946ad835d02d6058c6ab8c9709e23cfc69a824f1a7e09242e286910b4a16cc6a883e309a2104c81a83f88ba7174412441ff9c5a174c64b81ff20a9174e126802517662ed40b18dd706ba0c742e98d3e83ff093401281ff1a7e09242e88d5a83ff3f646ab81ff09d2017c02d8057004e093c6ad8d351e8a35442688792a05710ec6ad41ff83ca333c02d8057049a080438d871d0e121bfc0ff807b086a0d746a883091ec938b67ec8d5703ca016c02b824d0cc2198c716835d00f601cc0b18167192e044c68c9057205607fe0f28ccf01f207fc6ac84ef208507fe013841f08ce0794667805b00ae093407c8025204631ac833812f03fe1c6c37a80bb055a08c41228d3ea0af198432e81e5199e016c02b84e90a2a40ac3e3819720ce407e80f8c6aa0571c2438d82009c5b198432e8bb3176a0c6c3468d35049e34fc7168d5a9fb30794667805b00ae093407c801b002a05ac21c807f0a6a082427484fd1a3235647e7c1a51c8e410a10ac05f00b63d9426882148fb73544286c4410805123e21d8422853f00240fb4205890a031a0fbc16b088e14d20f2c24d03ca35240ae81f681db03b405441d189d213b40a081d11ab107960808c9703ca01ec0af815b1aae419468c41e59ab6093401282531a7e09242e88d53004e095c69a8bb3176a173c7b6902b0d1e3d146a883e30612171412283470202042c3ed85cb192e017c02d80f9040a355c268811b0dfa1dc420984e909da05046ac81e503c63b72102c02704ae34d46ad8bb3176a093401282531a7e09242e78f6d20561a3c7a28d51088e14d412684e9040a35240fbc1f706b908160808c9700be016c12680f9004a2ecc5da825304ae34fc69a8d5b049217442e785c51aa63db41f1902b08260c247e7877283ef05746ad848f0612040464b81091a02043412680f9003600545d98bb503ee34fc1278d3506361aa40a0906f0a1a01fc1028d1883ef0c240808c970212340402d8057049a03e40128245053e346408b86ff0e3a07dc833819d1afb415c635429f849a05740808d5b091e17446a98025048a17141848c9700be016c07c801f003600541e89071039a039c0638d7d02820a7c2338d5109d2355c20a84d11fb21dca838c2ad0202325c0848d0100b6015c07c8c6b0366405c37c8701022d123e6ad83090202325c02f805b049a) (q (ReplayFast.packedGroup 6 0x9c08c8349019e036406e80d11a3235546358445016201fc6ab815b02ce07dc6a9847f063604d20fbcccf088a1bf4384803101f2007c0138bb3176a40bc7a581f7032e39c41f180c7018a085416485af1aa104d600f801b002a009c23f841f018e075409a4349854203e464b80ab00a6007c00d8015004a009c7978427069214742188d5107fe37ec2704349992e0a8405580f900a63cbc21381190dfa1c240138d570692354400483fe8693109c07c802717662ed4214842f1aa6355428180b1208e3db468c8d59199e0fec82184e9053d0c8e21385a507e60c762008d508637173421042a1992e0a842618c97004e111c155c4d320c50a862678d5684af111c3b641f7885a0c72052c2a10c060aaa02fd02f08ce11bc0fb405b992e016c01384c31e8a134c6a8405b992e016c66782570156017c68c815b014a014c07c801f0036005479780cf00fe11146aa80dd20d9095e5d98bb502a2053c6ab8d4920d60796283829e8157009412b405f80b6333c0868025004e02ac6a88f450b6e017c19140ab992e016c667814d014a014c07c801b002a009405581e51aaa111403f815f1aae134412b8f2f01b2034c14bcf331819095e02380451aa6174c69f41e58156029402d8ccf0212340464b80e104ae355c0af844703c9095e070814d00a603e400f84d11e5e376c0238041032e067c6a9820598d608146ac40ab992e016c66781091a020534052805301f2009c03b8073019e02ac6aa81e51aae13447978ddb008e01040cf8d5318d63564285902283cb325c0a6800900b6333c5d98bb5014a042c64b803100a600947eb85351aa613a42838501008e3db48358d590da63cfc6e4846d0ee2171420a40ab819e053402980f901d631ac02084d31e5d029602d8ccf004e2ecc5da842703ca354c12b8d51086210bc6ab8d5502be14147a0905080b7325c02980f9003e00540138bb3176a04ac0a2805b1aa610ec12b8d51014a10c42178d571aaa411c6ac80b11a320fc46dd816b08221c4439780ab18d611fc21080c90b8a17441568d3f1ce208fa055c1450862355c00a80f9004e10bc6aa90471ab210ec0588d1907e236ec208870f0df61c2c2818059003e00945d98bb506363034055834908ce11dc23e903d0c26340414b8111021e089c76d8228869300546dd843b004e0d2218dc08306350fc60d2842f1aaa01640a280eb01e231ac606808306361c740fc431b80b2391437f80a307e20462058c16901e64142052cbb51766016c6a982571aa210ec64b8145008600c4029801b004a009c058850307f201cc06786d30dc61c24376831b07f6346481b80f301ce30346aa8c6b014a0a2411382290606373218dc01f003600540128bb3176a0a7c739831b06b90fe60a280430062014c00a80271b76104438783f91c6510460b48d1902d60fee21d812b01f2009c1fd8d5909fa108c81185d118d639c4833812e87f704ac0d29043025e13a46de8e7087f305a468c843b01c2034c6aa8c6b08fe0d26297841e81632ed45d9805b1aa6095c6a88c97004a355c0588349044e0fe42d885a509a20514021803100a6007c20883fb0ed21b7c0548c0d054e037406882791aaa3d246354411803e02a42318c0c87f313440a2804300a603e40678f2e86a701cc81b80f3181a117c6aa4349816216d464b8bb51766016c6a982571aa20514021803100a6007c00a8309060608947b283290e0638cc0678dbb1b6a059c60680d91a3102c65da8bb300b6354c12b8d510876325c0a28043025600c402980f9004a08ac18483031eca1bf438187090e5638cc06783491b920ca42e285d10cc234fc7388113026604bc11f84ef032e02c480f8d58869300540678dbb004a08ac21d802717662ed40b38d190bce038406985cd1aaa31ac18d847f097a107a12bc43b003e006c00a8025004e3d142db8dfb04560c0c3478f370ce9016e64b801f00360054012802703ca016c6ab82571aa23d142db8dfb064713ec115431f81ba355212bc4f1028a010c018805301f2007c01283e309a20c747b28309045616941fc87670ed21dc438482570dbd0c76278804300a603e400f86fd0e061dc43848e3304af103c81780cf08ce02cc0fbc19720e5016e0f2805b192e111c02f8d5103ee07fe095801b002a0094067807f02d605a46a48e711a320cdc12280d31af907de1f18447028a010c0188053004a1b4c37187710e3e07dc8288209040234620fbc447025601cc0b58d491ce20cdc12482451a9e1714166841118d6119c23784a71aa9079621684291aae017c6a8405b992e0514021803100a6016c6ab844700be35441f181f709ea35640ff80610ec607942d284d307f1079601281e5045507fe00d8015019e01fc0b48d1901c216020fbc3e3088e010c02980f900360054099870f0eea38cc20780cf08ce01fc0b48d1901c2406c6aa41e58606325c02d8d5700be35441f18447028a03e45d98bb503ca07dc6e485c503fe13d482041ff82663d5420941f78606111c00f801b002a00940fb831f0bce39cc76c41e58606111c5da868f06520a7c7d985e680bf111c01280271e8a16dc1158303063a1f8202dc14501f200940138f4b0e161bfc02d8d511e8a16dc261822b0612046a02dcf4b0e161bfc0a2805b1eca1694184822a80a70094126805f03ca333c0ff8d4904ae34d46ad80530876) (ReplayFast.packedGroup 6 0x1d402980f9003e065c0d6816b035e31ac6a98d4f018a000c166870f03ca04ca030c0b11a32016c03a807d00a603e40138061028a037406b8c0d18d61b1c7ff8197039207540e982ad026234046ac8d4f0e221c2c387872f0dfe1dd40ff8d3f067a08fc11c85c5001e10846a9815188da41720a2c0610086016c0a88145043709846ad41518e161c3c37f803100a6017c71981511aa1051669f80b11a3204ac07c81450265054602d807d01f2009c2158d5b1aa6099c13684211a6a35242ef83110a1a130c08d40618086016c02980f9004e0544394805d00c2017c3858d510dfe356c130826704da34fc69a8d4904160c4410d811b0b4a130c28641ff80b6097c12d8d49205a34d20a8c70f00ba018607c81330f8e119c01880611a02044408781fe80c3065c021805b00ea014c00f81ad02d631ac6a980c5085601840a841ff8f8e03e409981150062010c095805b00a6009c08980f30dc61b4c376877103fe31ac11ec23d181a118404180a2847b01d479841ff832e119c0588d190256016c03a801f018a05446a984851ab206f46a782cd03cb0f447384151825610542e281ff00f201d403e8db7059a0542058c0430256016c03a805301f2009c0a381e51a0204440878103192e00c40588d5501c203cc719870f0f8e04cc0d190671a9e31ac0ee82cd03ff39c408cc26d1ab502c60f28d010206325c0a3805b00fa03e401380b11fda1c2c37f811909860aaa0f2c0f903323fb4384871b028e07ea08ec20b0471017e01a842f1c65016e07c805b020604046808ccf00be34640ff8c6b01a608f408e8d5720b605942748008823b08f402f8d1903fe31ac02d8101199e040c680811d1aa6034c0a3819901f2009c0fc905b0e3613a437a841f08ce3c6a08ec05f1a3207fc63580d303ca355402d8101199e051c0818d010332010c02980f9205e10b43878e33203200bc6a88c0d01e2047211ec05f1a3207fc63580d303ca355402d8101199e051c0818d010332010c02980f9086e110c21e8d531aae354481790190e1d07fe0f28d5501d607fc7b58c0c83ff016c0808ccf00be34640a381031a02066406c81ff03f1081600d801502ca110c03f41ff823a354401a805b0202333c02f8d19028e010c029871f0e421b8c80c84271aae0594828411d83ca355402d8027087a414408e83fe83cb07946ad41f7810e40fa0f2c02700b6041408380f300be34640708101199e051c0818d010332010c02980f903ee1b4c38481e50262354c274902f1aae0594223800883ef016c0128027006a00cc6a88d351e8a16dc08f822a83cb10ec07c805300b6040c6808101199e017c68c8027020a041c07981e5181a03840a381990036009437a8709025e04c427485d3083e39c42338dd1207a039463540f3884e10ac6ad80f31aa5079601780e1028e38d2079cbb3176a10bc2198d5103ee355a02fc05b020e041400d802717662ed40b080f31aaa017c8289037181a079421784330856356c6a88d571aa607de26b85030ce907960818d010202333c0738c6b019e07dc6a9846f03c907de0818d010202333c0d6802f0086014c07c802703ee355c0a586d30dea1c2478d813108ce13a420f41f78202333c0818d010b0a356423881e588c21bda02fc05f1aae111c6ad405f80be40ac6a9416b832e06c40d6820480bf016c0798d5500be35442208d5a81573d74836405f8202333c278814b084e01dc07c801f07c602ac3b8870900be103a055c0350202333c0a5804300a602aa079c05b02c2006c00a80f300fe11146ad405b80b6356a0b4c1b3207d059e07080d301b235546358c0d03c63f9a0afc43708fe107a05dc0bb086e355407080dd01ae34646068c6b090a075436340618ef201820a8cd4f066e35220a2ce71067a0f4202ec0dd00b902ee20f847b2046355406b8c6a8163065c00f81a520ce3564635848101d6031a055c6d31eba017606b829680b7325c00d805d00b605340a88d1904ae355a02dc05d0156016c69a8c970062014c00d80150162355c22382571a3202ec03f8009019e039407884e918d635548338e470f8e333c08485051a02354c043842b1d8a40fa05dc01b04ae346422380ab0062014c07c802502be05ac6678d490622045c37e87030e0a1bd4384872b0e521d3c1fd90251aa6353c0a2816703fe091471982ad059a31ac83380bb08121f1a0b3c0f9022e1bf43848d19207604ba0a2cd3f1ce208f2058cc970156017426780b11fdd04d6222862b0bd502c602980f9019e03c44ce8d5480bb325c0558c0d0542079402e8d5702a205a407c81190e0619740298027028a02c48288d5702a2036406e80d11a323554635815b02ce04d40fb8d5282d3014c07c8427088a0c7c797414581f2054408c87030156014c01380cf016340647968d5080bb02ac02980f900360054013844709ae354402e8ccf028a046437e870902d201fc00480cf09d23cbc214842f1aa6355427e80b11ab2410c68c4169828a014c0b484111a32354c2148f5a8013002429a405d888e02ac02980f9003600540af807f019e017479784291aa608560048fd680bb04246808085002a111c00d815f00fe01740a6814f1a323524058835301ce0a7c6aa8c6b09d214146a983e30ec9079664b8bb3176a08540a28151029e333c6ab8d4903ca3db210acc0d0542325c07c801b002a)))) (q (q (ReplayFast.packedGroup 6 0x10543c4cf7b0c951de6110802a8eef008c70046df877a1b7a3b9cc99099e357a3b6c6990a3e1ac220dc04f083600aa078c0f101611dae7ca86ae8ecf16242a147658f121efa3b1c2a71ed604ca3a7c5b3054d1c76025804903e116ee83085bb08761c723a6c1870ae21cee71286110a8d1cce27f8dd90a351c767e185e90b751c6634b862f0b923a0435747138d6e12b43e54711830e15c47dc8957070d1c362bb80c303dd1c2e2e18fc3044d1c1e3238e1e8e0b0a0c1de83868dff19ec30b85b91fba0b743fc8ef105451bee21d85ea8df319747c146f79cb61e9c2d5828b0c951bbe3228f8905a51b7e1418dd4817b02f424446a5830e3ef2351ce17019a02541c2413d820204f2348cfa70282056419446558c3e1a042d546398a8a151c26085ed88b200aa2f1c4bf08ae150a2efc6171cb61e9c20a845d0c91173e2dc8fdd05c20b8c3fc85cf0e72011402082be8ba71afc71f8e408ba30e3c49e45cf9fba1fe472d84150fee1e7c2dc86950b961ab40ab90190e9a37022e6c5b71ec5172e7908fdc8b7318c430b8f751fb90b262c287e50bea0b222dbc021004a063a2dac02104f63e122d8c6170f4239822d7c3b10b4b14347868fdc85230e4413882df1b2e0a4439987ee8b0b1cec6f945818c321a1434a8fdd0ff21fdc3fa8e5b0f3e1b5c2d586af061a1afa29dcf711c7e1f22293c2fb07163e2a286c34d0d361aba16cc6b505b10b3630c82cc8a1705547244505850e38a218ec6a10639140e07f905a82d3035c0b440618d2a0182086c569021907062b481c08a03054c7b744fd82023b4a27dc63d1f190d16352834489e317c432a44d98d4e3b5215dc6350575135e0188ddc86370bf418d44858c623eda0fbc0d703ed11ee0a5902e8177115c05d424f849e403a0f2c43d03c90996132904488e3059479c442984ce3cea20fc2610ba50b1e22982c6882b185c74144138c721a8a14cc2630531104606b8f1c8807038c78c43fb8d3a1f3a1fcc69d0f890fce35c87bc87e325544a643e782c23cd21e8c0e9203903960728ffe86a71a347514349841a378a191c4351bbd0c8601d8dca863f191c06182da863b0e9c7cd8dec863709cc1d3836a85b3165c6c48e0c85a306840d28c7483ff0c0c0ff42cd8e763eda164cda906d50b062f685ef1e510aae0b181290642413a150c43301c61b4a14fc6471cf10a5e1138ed7045109b62bf851283bf03ac24081df1b9d001e01a876b0dc6001c1fb40ef81de02c212bc6090c22124211fc6eb040108f62fe86090545007600e84008437026c04c8612843303d413582f4842b023c79241ff860200aa0f2c5b9080107461068f3c8393178c0c4802a82d71af474d4167858203a404b4145886e1082099c2d90c120b4208cc7f50ea63af2086c1c10e321ff46d940f38ad203ca083c5a10b3a100a079cee903821c5c3fd40bb8046009c25f818d0a9102c60478db4813b18647b840618cf23ec202ec27f0139016e7138ca080a709d43e840479b0237e2004c3ff20c20f9c243400380b601f403c800909d202ec0018ccf0202325c02984cf008d014e21680b11aa5011e00480610006333c0808c9700b601e402980f900ba354c02384ed1ab23cbc0b381d11a31017602e805b00c2000c6678101192e014c07c8f2f008a041a02ec05b001213a40018ccf00f201746aa80e101ae346463581cd02810176013805b00fa0024274841f08fe03cc635400980c2000c6678101192e016c07c80091aa602c46ad826704da017469a8d491aae0c440868791023504360048d5300ba355c0018ccf0202133c64b40b19ab6009c0018ccf00b201840808c970212340402d807500a603e400f826104ce09b469f8d351a920c4402e8d57099e046c38186ef0e52086481082890646417c058405d8006085466740098006333c02d807900fa009c5d98bb500ba10b42148d571aa2356c26b80090a0e3db202ec05b00ba041e10d8d3e80bb01746a480610006333c0808c970212340402d8d5b04ce34d4816805b1ab6099c69a8003199e040464b805d1a920c440838c6b00ea007c08680c708ce01f401386fd0e061dc4394840f20420f8c2d2831c821b000c66781e30272000c66781091a02356408685450a76276a083c04700c2000c6678101192e00c40848d0100b6014c6ad826704da34d46a480f31c661c0c81640f380b601d400f80d120d901860018ccf0202325c02d814f02323522001c05b00f201f400184e900c2052c05d40618006016c03e84e900f2018405dc0091aad02c66da8c0c815704447a14061800613a4021805b00fa014c01384f109de354c6ac841f0176408c23d8c6b1aaa10cc0308d010206325c01886e30dda08f402d405f8106017a030c00309de35642788d53004e016c03e84e9083e11ec6aa8433204631ac23380bb008604ac02980f9035a3c6c37c870d0dc604bc0198d3504ca096c7384003800602c42c78d1880bf034405140039aaa000c0a48d4900bb046402d40038086016c03a805301f2007c0138061192e040c08281071a0203cc02e8003015604c438787130e12017c71987971eba35440198c0d1b6a34d480384c309b214946ab40ab80b601d400f8197035a41ca001c05d004e018464b8105020e03cc021805b00ea014c07c801f000604c438480aa8007119c0818d0101623464021812b00b6) (q (ReplayFast.packedGroup 6 0x295a2dec71d0b7a2a3c3a78a689223293465e8a0e90d7364458a433f85d61d3c13c83df0bfa0b4c1a3833e85930bf41d38e410ada130c2a989b512723a044d885e31979086e1d3821b0592281443588688a4f0e9c293897690d73f744dc861b10071fe43d386311a010b2634d867d05921ef62a9896684371ef440183a705fa3a040cb856d098627e434685e3197a0e9c7ee87f70c620bf435a8dd11f3236140b786010c0e1f4410d827314d521a66c889c8900728143dec56d074e0bf435a869b0cfa39045b986311d023f743fb85530f3e3e646c285e302de11643e885f71c9e13143588347104e20ac4d8893903fe37a2029c63f00a513e61d984f88f071e0c574478b8a9e2bba0fec1fd134a1e0e2a7899a8e1b1ab4324851d0f05146616f8ef489b30eec38641fd8f163b543de851903fa283477b86b307423b1c7948fc11d0e2174430893313ca00ac26c85e283fb3bdc1d08f291f823a1c1d98925100a200c0fe802b0aae178a28cc7bd07423ca474384b90ada14646eb8913122217b228cc5190ada12e41d08f291d0e0ecc79f886910d617b279fc51907663cf62a9891e8f7b3b543de8f3b9bae283279bc27d1f511ef63de8ef71e6e278c27c89309e6f154c4d684f9123d1ef63de8519877214623decf370d361ef44984f398d5214523dec56d10b221543de8189137212e46c88d850bda27242248305092e15ac747877f016a255279bc56d1b463f743fb879f0ff2396c34d84c30aa61eac413882b1b223e646c28e350bc626c44d481890c02381448f856b0b7a0c1474389671d1e0f241a6894f019a02d463a4519830e146430883829463154c5184ef78772061c2b882070e3a3ca47dd81ed00da04fa76acb7314091c461dc871096e7154c4da478b9ab2269226cc12d0a3e12ac34d867d0aae160c26c8b730f161e143e587d71da937b61a68ef68b7b1a342de44c78f3e19f42ca84c68b0b0b042c24de38fca17d46d48dec9b67167c6d9421b8d76167c6d9821b060606323d5c67d1bc5042e085814285430d44150478d8cfa0fd476d433f845e0cfa27cc4f90ad21e343d542cd8c620b3218ac74306293cce1c684f09e5f01cc17a4c7987b231e2796c41707d93ca6183818907013b861d88e1e9db30bac7704db389723b62278c34d074e0bf434a86b90eaa13c46d9474f85d61d3a6c9c3a705fa150c2a4855702de364c3644e819d023f72792c02503193c7634d87af0f3e172419a86ae83fb12ac76287f70f1a1e7c0fe44f98ad213620fec69b0a3e1db419b84f883f707ec02a81fc9e333db40a14f159aaa0cd42e44ef1898a393a770c2791ef93906139838f1c8238fc1b54edb9f2e105262dc6b904e6112c62d4d939b260dc239bc737057d3b5e11b85c88af7061c2bd89571f493b56198876c9d8b1a547154da59b4a1d423a2c6310ea103b604780ec86331d1418c4eaf876a37ca751c79f0fc53a6e1d5863f04ea3ca2741c2df0c9537be35a8f911c9e14e46f74e818b2a1a5435a867d0ff21fdc72d879f098f131c72747078186191c383861105ad398e1fa82df0f2113de27b87f69c9718241534e498c7e01822f6c5e30bda150a723c63d0ad61b12722ce8d1f550b261d6838d05f60b041648f708f2b09643ca4dd18f3e19f434b8dd1098a1ab2720c38f1e290c8632f859d06420c9a3d5c7f70f55115e308845708b240340154e35830e15ec0be477984e6174a2dec7790b7938b601d80390659196631e844b0cb104f60ac813c9c53107435486430ba9389e68d8cd1034231b269fcfdd1cc634fa712c4ad0cb5388e0c387048cb71ad432d4e1f8c7e37ca12dcd811fb9091e12d82469c0318c430c85849bc7105426686ac8eab1d546f1465b89e2196c727875b1bc71fdc7c944f18bee13c26efc1f103da024c0644ddd831606246fe4ddb89921faa20dc41b0ba91de601e803b0b8516f63bc85bc841b08341524dd78aa626ea2d4c6ad099a16a26e8c5971dc137360278e731fa2044a6e5c60b0ce937260ff86748f07124c2c847698ed21e0a6e0c54f13e136f60c38382891b191c24644c78d5a131c20a4db7809a013c2ee4db58c5e192a6d9c69b05f213224fac22513e936262a789ea8b9318bc34b85c89afb396c69f4d5b8aa625f26acc5531325355e72581f8838b05bc0e24d558d2e1aba15dc22f0575354e229856f0a8d354622987069a9f1a5c2e347e38cfa1f8a3b6c67d0ed935263198d009a7f0fd420a4d358c8e121a3f1c6990fc534ce07085029a4b01ec03c85ea9a3302ec2b885e29a03125c3244cdb8c66185c1fa8497082a1d8e7bd86488e9f09e43b1874f06920a8a37dc5d70df61772264c67d0991331e21f83fe98bf34cc62f81bb198d325e01d8037014916f67ab8c970b79333e0d48c6c997b0d4c7688c9788820ffa643c61b0c2e2c0a63cc3250652098c346822898d7347c67881b11969316e31487ba98ab08741544c518f623982617cc55037632f2606ccc30376316a5dacc51197206ec694494d929a33840d48c2e929b06940d08c7885a30b446928cb70376313a168c2d119b606a461647ef990e324c0dd8c1e8fc330245f481bb17e51f6e13e82ff07360e123e7c6331c451f260d48c2a8f8f08dc38c47c585060e0a3decfb912ae0e123d0c5450a8e19cc30883848f2f185c7bc47939f0a023c15447918c2e) (ReplayFast.packedGroup 6 0x25dc12a89f91db226e44af861b089a3a6c3e683950b32166c36a4255874e3f743fb879f0ff2396c34d82fd0d72165433d85b90b963fec20a86d91c9e038c1a8834f086212bc372423b85120e9c7ee87f50ea61fe472d82c105fa014c1b6837112be17bc13b80bb12ee0e5476c875d13f2139c33d85b904aa16aa0b9c17102e61ff410dc551127105ce0b883a70eae3f743fa87530ff218c417e86b9128e09cc30e87d10fa605e40bb8931040e05cc3dd844d137105ce498885310ae1d5c1d385990b360a520b8c011074e1d5c7ee87f50dae1fe43d38e5b0fee18c4160869b05fa1ae425586790c323dc4256817112de2114420868f0eda279c1a983fd07e505c63ab8011095612b433c83a7059a18647ee87f50dae3dc43fb87470ff21e9c31882c10d361ae41af84b31b5a346410d816f06ce3e6482985490aae15c430084490c22116437f82d90f763e142cc859b02e21a3c10e82251092298c08f845682e30e9c17e880d102225a44b3896d1232125c3e7817102e638dc3bf86d105660944396823a84371d5c00884ab095a0e9c30c8fdd0fea1b5c7b887530ff21e9c72d87f70c620b0434d82fd0d72014c1b8826f0bf21694347876d0d1e0d7c68c8dad09661d1c1d382fd04360bac76c833f192e270c4248a63136224a408f84970ad629943bf85fd0c0202bc16a8d85045e38dc4ee421b929e25644a8821b0f9d16966d6896912ce1e9c68044ad8ffa25041d387fd0c3224e46d6893b10063f72255c011074e1d5c7ee87f90f4e18c44f78dad139226e430d8d00817719fc1d385a480231d5c2e880bb2062004433e89d6802312ac184828913ae0e9c7ee87f50c621a6c17e84ad0e26196c42b8853072a17dc2cc859b0ebe1f440bc8177002112ae4bb867f074e3f744bb84ab0fed02ee2e883a70eae3f743fa86d70ff218c4160869b06be02ec4eb86790c323dc44e7896b0e1a244c4a98ed913a2177c4d5491392461fec38b87f70e8e1fe439c83a705fa0d7c156827500a60efc0b78f991aa627344de8569025a02d4764834103860b746cf470d874e3f743fb879f0ff21e9c318869b0e1917463ab82c106be02ec2e842958d9e1c6c0fd8b8d07960eec14a8b888ba30e9c4eb86790ba20b323abca0512261d5c3fe867905821a6c4a18edf13ea256c53082eb0d1e0b041d3869b096636b44e2863d1be61fdc3a3879f067e299c08f83031d3d299e496835f1a3209e4425884d05fa29942fe86010a9236140c689df01263f8471b4a6585460a9c10e802b08ae023c2a44a6389c21394298840093eb27d4530c9eb14af15444da49f59dc21fe413a84b31b2626d430084490c22116450789f51f0928667738540941f165431087cc92e302d40968c30867f1d1c1d382fd040e0eec19f491385820d7c05d89d28ffb0e3c3ab476d8f3e1db23e6c6b90c7e09d43dd476d8b2a19ec3e687588eb715fc7d54759882a1b641f7851d09b91b6633d86ac8a4f19ec37b450d887e1392278c0c307760bac3238edc863719fc28642c185821b646d683890eae149c34d82fd1d360c6c278875902ea05bc4af84d9141e0e7450c44d9840e13623acc52707121d5c16086d91b5a0c6c278869b05fa0e9c1b6875b0be61ff47ee8e431c1a155c59384b10a523eac555839d14d513c6552839d14cd0c6e1c4831b0eb61ff4721855704e60c7431b863105821b646d6875709e2156c59384b10a523eac59744f187120a243ab84f08db30e2434d87570a4e1d641d386d90c7a37cc3fa87530eda25da3acc3890eae09cc18e86310c7a2c5236cca9d073a29822f9c75b0ffa1d6436c84af0ab61b342f985408edb0e2418d876c9223145435483228edb0e744a342c185820e243b68757164218c418e8273073a298a3e5c49716151d5e34d87568edb0b041c4869b0a4e2a7c3abc6790be1149e33f85268cb312c432c47558ae2414a32cc5291f55149e1c4869b074e0bf43aa84ab8f3e1432160c3890cfa12ac1d3869b05fa0b043ab839d1c4a13c65338b2b04e6149a255c69b0be10b0633e8389074e1a6c17e865b09e212ac2f882c1164e2a8c318839d063a09cc53242c18d360e2433e85f105fa0e9c1608757073a1db45828a6d04e61964435476d874e3f743fa87531d7a05bc7cc47578d360e2433e85f109e225da2f8c2fd074e0b0435f8de30b09149e318831c85933dac16a429b80ea01cc1ae429585be257a0fec2950536184a05dc0bb098639a20c0cd89165502ee0fe83a7030202ec2938fdd0fee1e7c16489e30eda0d344bb4527874e0bf435a869b0cfa149c5568b27069a12ac3b687d90fae1f2c6c085f11be5149e1d382fd0d3619f47998aa109563b7c32d40bb83fa06041d380bb0a4e28147ee87f71d46278a293c3a70d3619f45b986310c323f743fc87f70f4e1e7c293870d8ae216f6103870c8a4f1f8c49240bb830213e44f184f9032e0e9c17e869b0cfa39044ef883b127e20f431886191d023f744ee87f90f4e02ec1f9c5cb0c960d1c16e8de90eae3df210dc2dd1ef906061d382fd043606041648a051d023f743fa87530a4e24c42b68f991b0a178c0b786010c223af44a3900d0f2621644b8821f03090b2679987bc8303086c1d382fd09860b2450286311d023f743fa87530ada3e646c285e302de180422c87d107e609cc4888207030216f41dd8a8f197a))) (q (ReplayFast.packedGroup 6 0xc2433b841509560b3413787cb0a722afc51e8e1309ce20da29cc68f0176105433b8309098a1e3429b84ab059a09bc3e586950abe158c51a8a1d1c26139e3fc87f70f621e7c73087d910190b361d585ce84df105405d85570d1e198c1378abf115622a42738ab10ab60ee41cb8abd0e1a3a44743817f030600ac20b879903ae095a137c4ab082a1e3416684c50c3e02ec2ab86950b2a1a3c70987f90fee1ec43cf8e6104de2b7441f855f0ab62b543af8ada84df18fc35a83b91d2209bc3dd8539139d12ae29b868f12a5105616685370f1a1a3c331877f082a1e3405d85570d2a131434786630cc218fc3e68e131be60eac25547cd8c3e16543fc85450a86061c22487cd132d1dfe347892301761a3c2b5877f1379106e31f8eae859b14dc05d878d0d1e198c562801115c20b3458e872d148615a42b58b191b222c2a166c68f0f1a2b140088ae1072e2a1c1d8863f11da23ac05d85570cc619742af85630ab62c2c5218b1907721c347488e8702fe060c1378609083600ac58f8417059a02bc12b483f958200444cf45379d9620fc29b878c907f1a3c4cb48378ac615ac583480d9636158c51f47d38c8e1a34330865d1f561074777852d0bba09842f547cb8f9628f42ad8a3a8f97158c2b48b1689cf2afc2af8ab889571cb4558445b80222b2220ac72d14f6004453a40bb8fa602ec3c686630e5a20dc20a8aef00222b3220ac8370cc602ec396878d098a1a3c76286170c621fe472d87a7082a192424984e715f62b843e5845b141e12ac54344e78f1a3b143fc8e5b098a20dc33180bb0e5a20342738011156d1f2e3e58afa906f1e34262868f0c3e20dc24988291d8a18c43a448378d1e13143c680bb106e15c41038590906f14743db882996e6274a406c82515dd1906311864081771e3405d880d098a2814412c4cb1d892036262878d0d2a203436480bb09962dca406c0bb0aa62032408c3b50762246a406c91f076625f2401cab31d9629da3fec417090d16a63fc87f71cb61e7c2d447e38cc219747c047d98ae61d7a3e8c011131d02ee3c685370175173e3e8801114ea2b0c13a85ce8a6f0044347898081771e3429b84c501761a3c56f861f1d8a18c43fc8e5b0f4e1054324845d15a11bde1c789968a6f1a3c29b40bb8d1e02ec29bc4c50f1a2c8476286310ff2177c57d40bb898a1e3437b8e9707421a3c3e985370fb2260441b80ba8fb31a3c4e947d38d1e39a237bc68f127a3b2c3c684c50c3e1a54347867712aa18fc36280610ff21bdc4e947d18c6218fc54247cf9d9625523dbc6951d8a3c3436c47ab944a3b2c50a47a984e21eda150c2a113a9195e36586c90bea195a3cec7f91dc91e66330865d0aea146a3c6c68f0edb1db44ea477f8cc23662396c3970e591db61508a088ba709cc1c785d28be31a842f844c58d1a131434789d08ebf19dc3308e448ebb114c2a544c5898a154c34689b08eaf10ec13385ea8e6f190c7d746fb83a2088c37d472d87723e7a386c3970701131634689f886c318f42af86c4808f011c1b084c506ce2b3c346868f0d2a2adc73289f90f1a336c28f886913c5132e3fc87f71cb61e7c38644c586c2011c3468663134a0e5c7478e97099618c426289f907e2398c4a344cb965a2a645678a710c2e18d434d82df0e59131626286310d2a297c30e872d1605131652f82df15010d865048047808e0a862a989b6808f0a842a9866106c2011c2ab85531e7626b47628f0d0fc5011e2a18f3b135a114c3f189a9008e1f5a1b0cd850c223a444c9836712f90cc634a8f211d890a862a789ed0cee1a346e086310d2a18642a786b30612210c4f3883f0b2a1cb415086af0d5a1c340ab8523098a1e8c3b786e71b021f0c7ee86490662038c3ca42a18c321a54318872d0a9e1acc3ef87d90fae396c36b8d81082a195435f8fdd0996133414582a112820d8474b899a8e5b192c3c887c3099a1e7c36c471393360d9c4c2470d8d2a1eaa37fc6310ad21a7c36244398872108a36ac09303191b4634f8e2a8d0f1a54362465b9e1a1d4214ec29d01dd19660c387548bf3414c2c885f782c2370a2e8c307070d16e603981228b4b10643554315862a1faa2cdc2831d410b2616482a6864319c41904169810e05a22ccc5730cb115561ce8ed88a7b1aec6d944e78d0e35fa256c619190d12ae2be8d5084cb188c775420f841e099222bcdbb00fe012424443f38cf639ea1cacddf01d207c21c5c3a50746285a1b6c38b14e10d9e0088f3a85b301ec16c435194a61e34526433f818636aa16cc073094d0b561d18a72859b08dc39b8e6085830bf43d442a18b2a3c7c36c40fb81f63c0a14ac01113e1095613a836a8477186c3e7417987ca10020bbc7530f3228620b9c6310c9105c630d8a5e817719e47ee87f70f3e1fe472d86310d3616e42e58ffb082a1b642ef80e306a20d3c80c879d0aa900461d387571fba1fd436b87f70f3e1fe43d3863105821a6c17e817102e602ec33c82cd0c323dc42a8801102f205dc1b3853d1bde16642cd896704763b644148825129e1b3c324864b0d5a172c17082a0847716544d8401181761d5c1d382fd0d3605c42a886191fba1fd436b8f7102e600443fc8e5b0fee0b0435c805312ce1a3c3b689b11db2253a05dc173051205c400884c3074e1d5c7ee87f905821a6c17e885710a608ec0bc81770176) (q (ReplayFast.packedGroup 6 0x3fcc80440b996d60ce45d240878ebe09d417e835f0b3e168c156824b0f5618ec11b83451cc22ec45d18ba70f5a1ecc1e583cd077e1d4c36d8ba1170e065c1b882bf01be03fc28080870e361bd438480b91fda119c20682c717511d7e2cf8a0085472e543d5860d0ce216742ff865f174a0a8c193875e8fe30e8c3f1c99f046e29fa3d5c60d079218141ec87ab05a61e345d88bb717aa0ac44b047d98f162522164c6050c1a17fc17582c88fa715d427e47cd9fb62de23e5cf1717c51eae2cf85a31f991ea63cc87048f3722e4482823711051e660bf81831bf90b5616a8a9a8f1b167c2ce85e08f17269c1c78a0c8f0716742d1872c8ebf1dfc3af8aae8eff395c1c8838f15351d7e596821714e11cce31a862f15250b1e2cf85a1058d041e21f81068e5b098c11447118212404a386cffd1761110e0238e2d1ce9064e22181928d0f0e4440740098882002231cc63d0d0d06162f181850c7117e631387a88b6b0bfc39644bf934212fc2da8b31164e241c48485690e22294a2dac5f9166111de3f3860b0c2218042949053097211da10fc62b043e16d22fcc5f90ad621aa2fcca53120e0ee452989090af512fe4d085f9140e1c3425f87328ca7012c027851a897f361425f856b0aae114c46e88db0ca62dcc58444bf8aae197402388290fce14a470e868b097e13f426f47338bf224b2386c5f9140e277c3868dad0ad228c4520470d8e1a15a42b28a368e1b29142b58b0c8e1719a4399465389721aec294870b09c2137417f8fb309fa194a385c4b320a61f9c29481890a0a1804305847788ee138426f868b097d17e64d081870aae1cec1dc89a088ef14a435d8fdb1b8617e4289807308ed12fe2948f990972412403d84351b861f8c27044a79bfa1aec0238675097e12cc6ce802a88ef10dc6e984a708ee184a36ec0e70d9b0a6c1ef468f85fe1c32346c15d03b5194e19185128c9f043c0c746418c7e14da2fac3911f6117ce1d28ec28bcf031473c8ecc82ef156c25785f302ee0dc43fa85f50d99108e21b84228bab011c35d860b08b237222e9c6bb1b96152a22ac6270ba5030622a80c10921173e16f823a8b53165430f879b1bcd0dbe36e836e8a73167c2ce85e68a6f1fc429b86531e4d14de6f9864f0fe1139e1d384848997186435f44c5808e0744122825f064d12ae7b183810706198c33483070c061824143870b0baa0f940154285860a0a141c3400380063b4c738443b87fa1392093c1271fea3c1a210c08f00550d46023803b00720caa196c04705fe38b47da42ab808e0c9c155832c84ab17743ab85d6817738fc12a40478d1e011c05d89d8858f10ec210426f8b2a190205dc047141a011c3478553017506061cb83848177375c57e4047858e09bc2a980470956114c05d81810ad626a2163c0bb030215ac023826f0f1a13141a882c70996114c25544cb95b22c541d68d3e8957198402380bb0aae150a163c0bb008e09bc26283510f1a06042b58569095634fc16344ab83020ed41d98ecb14f10d4605d8047030215ac2b48af71b222c02163c86b164d06060c082c70cc6011c396826f0f1a1314255835115a62b6466d8aee86a3011c331835089571e3400882c704de356c3c6801104de131455d8ab719b62b321a8c72d1ab209ba163c661058e011a0c0c1811e7a09ba0c0c18104de1e342628a3306a2336c529435189d212aa0c0c181145a0604523855304dd0606023826f01761e3434686610aca06046cc8a288303147c34a855306a1011e023826f017606042af85630ab6153c255c0bb0aae1e34330865d1472288452380110f560ab470987370ff2314452841818956011c05d85570cc219740c08a4b15922a342b4856b1c262c8c58987f90e6e1ec47308b288303011c137878d0d2a131433b861f0302132c50f88030b52106a265c4c50956011c137878d09ce284c70984cb1491139e262861f0956011c13780bb0aae1e3434a86770cc219742b4856b0766139c5448a830e6e2a2c2d48e0c89cf1e3413780bb0ad615a426285570d2a384c3fc87f70f621e7c7308553099627a4588875f15fd12ae76582ad008e09bc05d85570f1a13140c08a23100615a42b583b315c62b5c3e9899f1c1a132c5734181859a1e32023c1810f1a011c166c01113090606166818088b7153c4ed41818f1a0604023801109ce2ada0c0c78d08b6011e0c0804709562ba47658a8c89cf153413744ab8302011c4d2826f0a9a3b2c540404784de153c255818114fa0eec137804715cd12ae765818107e10b362a7826e830309bc05d8181059a0e843c1855f0ab6153c56c8ae5156a18fc3c686951be61fe43fb87b10f3e39843ec899e859b0604137878304de011c3c5418184de02ec1dc81810ab6011c4f5418189562614255868f0176155c33183b9072e0e040bf8e8703063a443048e97040e1c7416684e704de1e3434a8677076231e41ef83470b960602255c68f01760e5c1dc86631d0e3a5c748838102fe060c30482070aae1c7416684e7055a31e47a783df048a0d1c05d855f04de1e3434a868d0cee153c2a68ab70762384c2e587f7162a12ac3cf87d889cf198432e8b99024a14bc28a44ab965e2b342f082371a8d0b3613789db059a153c5638b25082b3b3c70942cd8176157c156826f0cba17542a788f51d5a2c3a137c78d0a6e02ec34a84c50d1e) (ReplayFast.packedGroup 6 0x5a44e082d58aa227220b4c66f0c1605bc2a484070c0a02bc249848b0856035c306867109421e0437a81f702d20b541c48385132a05d44e042d585aa0f541e18b8e85ab2e2c1e68bc8859316742d0807b08010b1e2ce85a11d6d0b0e5bb82c309da13bc5b742c397b213d45ba411b8096042408d42b7879a0f541bf42af8b3a1684200866f0cbe0a8e21f84e0851b10fc200428b8b3a16847f2424b8aa228f2124c54d0aa6292a11bc6650cde012c027851683c704046fe41dd86ca0cf44bd414f8b3e1684211411b8b46168401b842081ff09741618e0881730b140ee40b78626045a053c08d014d02b63c68bd6810f034c06f8b48810b167c2d180b701fe078c0438085029e092405c806f0696046a042c0ff055a02b4042838906d9021e0f180ff015a02dc0428991010e0e843d586050c1a19c4117833d066a0b6c1458b69045b075c1c341e381fe02b40428991010e0e843d586050c1a0d7c1a281e3045e0cd416983d31771078e05b8085015a0d7c3d5808713220d140a783570c0a03fc30683a105ae0e7c1d083df1772073419b8b6a829f03fc04383a10c0a183415782d281ff168c042859d015a08b44c880870b3e092c0f18b9501fe0d7c1d1814f05a9078e2d180850b3a02b41168991010e1eac19a8b97056e167c3cd80b71322021c1d0860d0ce21fc411b838712061e6207fc59f0b46092c042859d015a08b405b8991010e0e843d5860d0ce22e8c5ca833716ca012c07f83871fb61e645ac8311113903fe16a828d042e2972056c0851322021c1d087ab0ce2167c2d18ee303c6092c16a82a314fe1f8c5d1833716ca03fc0568b95061a0abe1e98ba48547021c4c881e3074602141d086711dc60b5454c838d0b3a0a346f387eb0f3e0c6c54b428d95da0e8c54841e3810e0e8404282ae8237021c1d0808503c626443d5853f153502de2ce8087132202dc08d808507421eac1518a1b144e0e2c0f1828d010e0e840428991016e0a8c513838b055f078c302860d0bfe0aba151c087132202dc04283a10c0a18342ff83a5075e29fc0f182a3055f0bac2d982a48547021c04280b713220e9454d82c90515046e57683a5149d02de4c8808707421834338859d06fe0e6415183af016e046c4fd40b78b4602142ce822d1322021c1d087ab055e02dc15bc14f14e5046e043899105460ebc306867107420e1c04287ab0c0a0adc19b811b05d22284539850116f20d5c38882d6823726440438335066e0a8c1d7860d0ce20e841c385a3010a16741bf8399045a0d34486890f152e29bc10b8b63172a1c441ab811a856f1eac5e342af8c0a183405c8ea88547168c042859d0ce2021c1d0860d06fe0e6411689910f56286c527828d9422085c5cb834d14a9078e302860d0b3e002c79182d281ff2e845998991010e0e843d586650cde19c42ce865f07460ebc15782b7056a2bd45768a27168a075c0f181cd16fa174c5d783df15d60e2407f40ad84262644043859d0b3e1e0c15183a315ea267c5768af10d0216c2042c78d0f56021c2cf85a3010a092c2808990810b264404383a10f56181430686710b3e168c32f82ad0c7639b416982d70492002c05c824d064e0cac1ce82c7015a2edc05b8b8516860214146873c8c77021c1d087ab05d60f4c19045798c9637dc265453f978e3f8c19b87cc851729742ce8aed0f56168c116828b15350c86302860d0ce2197c19083270f060b4a280cbc7066a2ec205bcb97173e0cd405c8b94810f264405b83d3010d0d5e2cf85a304ba09221a5c34b009a181430683bd0e4e0d2e33887a885d30d4444e42c9869a2bca163c0390b46168404981030055046e302860d07860b5a043c087016e0f0c302860d02360b4a043c08712c1053e548821714b1046e5ea80b98b3e168c1308248816f021c1638bc90ce20b243d58bb9017219c432f863b16d6046c1a8832909fa04040cb81cf03c237f45c58b4b0102054c0698d57016d046e1a5863b16d61eac5dc8a7315360eec27e8a1b16b6053c1e58bb30236037c06a80db17162d2c59e815b1e0a1b1c29f810916fe15e4280411b8f562ee41a58a730c762dac1e58bb304b20eec50d8aaf0b3a2aa430f86811536046c39f877905d1046e3d58bb914e60f2c5d98259077613f45ad814f113e226c3a587010dc60d5c5e6842706ce14e408d807901f214fa31dc7ab1772167c2d183390c750d2e2cf85a3069618ee5d2824904c22f321a5c7ab17720d2c184859d0b460ce45b5863b0a7e01e40ac822b16ad18ee18487ab177204045ab8fe9179914fe09d819703b2073c0f08b7f17162d2c06983719aae405a05cc04b009a02e2163c2c7010e19c44b08e8f06e225e2280c175154d0dc6506838d134d0db633883451d1e25521a2c77f15ea0db455742c7810e19c416389a705933a3c4b042c7858e28341c78948858f167c32f87ab0ce20c9c00582c912c10a8e2ce859f05ba0bac5488a99152a187c39987890ca90a2e10b8b9681ff14fc2d44087810e167c2d182ad049616743af8237174e0f2c1e180ff15da2bd41518681042616c457840ff974a2e843068671070a0b1c07f8b39051e252207fcba50f562e8c338859d0b46197c07f8345065208b452d828b17290d167ef806301610b1e338860d070a1eac5d185ff054e03fc338860d070a1eac32f89791d5621847ef40ff8612))))) (q (q (q (ReplayFast.packedGroup 6 0x154448041778aa2241a08ec0b910ba213c01c803d023a18c4310867b0d2a00dc3db86d91db6156c3ef87a70c92154422f88f50a52306205cc8d710ba02e4469868b11b2235433c86310d2a00e401e84df015a139428e88cd09661ab432d88d0817319ec2ca885d0d2a05dc28e852901721f5c36c40b9919a217435a8d810f0a37e44658dad11a202e42578e2f0d921b9c19d88a482f322dc0088ecb119104be33d8039007a1fdc3cf812e82ef00e401e84de82d301b400a841d0eb63a220b1c01110dd04c645e8011114d04be356811d8a3a137a08dc4af0f1e3afa08bc4b309c903fe33180fe82270e6405b4107836a06b4662410198ba06c461340ff8ce6139207dc65d0cce139207cccf71dfe32ea077c0c304ae0c7a072c8af11220d3447d40d7914e237c1a6888a819f22dc44c834d121502e6466855b11a102de1758c96815b00e401e852909bd029e1d682fb071a1612046cd8711a1022e21a817881133c2c023904e810f135426d867480af1f4450440558c62187c34a8e2b0ff201841988e5b1f45000606c80870002401406b8b428003021c07080cf0b3a168c01b82990002074c0538b9d0092023407f8bcb175601540448b8100ae04040838b5d17a20c4c0ce84d68113168c2ce8299173a3f7c5ae824f051203ba02bc0e100022dc40438bdf03a603fc5d58049006e02346fe80a71796033c337860d0ce22e041c2811300ae07745e8405784d6023401b86650cde167c2d082c5018a03940f3848f1b76059428a405581c200042d180870b3a0a645ce81d301fe2eac1058049006e02346fe80f9014e015402b80cf0e4a1ca4381808b16e23d7c044833917a20f145e0408b979600dc08080b716b9022602a8057019e0cf47af4001810e035c0698b530002021623f80508003021c000829d00923f7c08d816f01ae168c2ce829901a601545bc8b9f015a2d845e68bdd034a13d418980fa80b31a8417e817680a3167c2d081448003021c04680cf0002032416282ad0172012401b8dfd01f203fc06b85a30b3a0a6402a805716f22ec45cf8bd502022d8409781170dfa1cac08e83d90a01000605c8049006e02346fe80f9010e03fc06b85a30b3a0a64028805500b2015c0678033006a164c233848108fe2f945ee8b7917622e145cf8b3507c60404083819f04162d845ea80850d821b0c09781170dfa1c0c3b887150d9e1ca4207808b0112000481084f30ab61eec2d3817b06d21ba2097cb610b46167414c8b9f06263f8c1e78bcc820f078416280c481af111406b40b98172065c0cc81a50d8e12045c140b9810e023402480371bfa03e407f805500b2033c01981630192119c240847f020e2ebc5d483e309ea02e409841078cde19c4095811301f2021c02a80cf020e3fb409782c3067208141348bc509ea2efa0b1c087011a012401b8dfd0cde19c40958113058a041c07c808701fe012402a80cf1fda04bc274814f02d20cf419c8bcf177611ec134816303262f4a0b4c0f9174e2ea419b847b17462eb41348204820f1c2438d81fa81731c3c3ba840e810f07e47b58086815b2e145a981df17c900ce056828d0065028e07480b8806702b414580ad0b3a1684200844117c6028c0b480ad0b3a16842008427080a130c0aa80330a4a393438f80e1040100ce051815502d202b42ce85a10066100421a8441084e0a8c2cf84e917ba032c083813d1366065c206872282d302b42ce85a1080211045ef4033814602b414580331ed6074a019c0ad054600cc8008fde806705a45c281d51fe205a401941018096078a019c0ad05161f2c051803d0b4616845f181cd02aa012c0808033005602345a941d5815a0a2c0b487cb014600f42ce859f0b4616840fb82af009604045c2802b011a2d4c0ea8033055a0a645db82470e190abe5c281cd814602b42cf8b79039a140c27487e883f3037c06c8b3a820f041c5ef41f782aa054c5e140338082028c056859f033607540fc82ad0e361c8437a8f1b08ce0c8c1578e3300662e740fb8b9a855f09347048e5c83ab066c1b841d381c22d3a072c6050c16039406281e7090d07365c28bdf16f234cc065cbe3202a2f72051c0ad055e028c2c683d50592039c302860b0b3a16840e683cd0b1e16241ee83db01963adc24340cb8c1a17fc36380cb018e0a9c190801f02460a8a0e6c3d50cca19bc2cf81d3039a075428a87e9010a0b0c338860d06fe0cae4f082e9930600444cc40a382d2028c5a942d588b6278a157c0ad0b3a16847c78b928147028c056859d0b420abc200859f08ce0c8c22082d485b7094414782b30e790b565ef846f17b90a362ce85a105190b1e41188510022206a157c28b0159028e05180ad055e05a60b480ac855f0b1c5ee40a3815a028c0b4828b17bd05a62ce85a11f1d035e2ce859f0bc9028e203842b015a05a406b80a2854719bc2ce85a10cbe1014151840081af182c2038605015e124c24580ad0b3a168406b840113521104083c4611685035e30584070c0a02bc249848b0cde035c2a489c105aa26a206bc60b080e1814057848b10661994337811b1fbe035c28b89bf0b120b0a06bc0ad055e041a051c60b0c0a02bc249848b0b3a16845bd80a310663f7c1468b550cde197c2708b91099e26f2051c0d7166e020c23080a30de61e1c25041698cde182c0b78549080e181405784930916) (q (ReplayFast.packedGroup 6 0x33e33680ce84031af42cd412f835604ba063c0eb018d02b617f80ac83f312ec79641f7808e3aaa0b5c04702d5079e023832683c7011c19441e1808e0fca0eec0470d210756354873683a719ec3cb41cd8d2a172a0c9c67f0b5d05ee0e384fc82f30e444bc41778dae1d4c17d8f710bde0daa0b4c0131bba38e20b1c1a70372330209cc65d0cc2145a098c15502a61ac2059c44b093202cc23a412f8092012c08ec1a7034630ea08bc1091c0639e2043c165010e0222089ca09136e15444f640c788fe031a072c6bd05fe3eca06bc0c30c8e0ef473e40c18026191c354841d0bba0cfc06082431c1e39cc09c851a819f059426a8088817312dc6dc40b785d63b740998349047902b6023839b064d029e0a381531859023600986690ce6194c796802a80e308fc805406f85060b4a036c3c91dc501ae31a8e82807b0d34501403b834e06e465a4039875e04b466883d919ad00de1888d12802721740098854802f0e3400b4013904e004c2a98834802f0eac01b4013904e004c036806b00de01c400b8677008e1a2c2a880ad108236b4407882f1076211c427856500a9005e05385511081004e00b88e9002602b447940138026220400b88e911aa1ad434f855111f2029c6d6868b11b623fc08b844b1bf221f413787f8806f09d4320402d871e14da00bc553104d0056318864a802721740098855109e19e401b8015002e22a400888bf1d9622346cb8391042e0d3417c8314802f005c0678854802f21744278011002e3b2c40f401790aa213c42e8695002a165435a8037002e154c44440179b2e0e441a682f91bb5005601b885d10aa213c33c869500261ad4036803d00de00e43f5879f005a0d7400a88e51162224c1a6839101721ac200ac015109e023442e4015805a00e43f28d810fd61e7c3a3801510ba21544278679002600ec01e80170b8216fc32e86610cc617f405b80d7110a221c44b88891fba0ecc2a688631c46224206bc0390fd61e7c42e8855109e19e434a80d70d620d3406740d790aa00dc1c8806f00da00b41ae80390fd6217442786790d2a1ad401e80b9019f154c45240b98e860d3417c84c9062e13445de40b78d2a22a4473888d11d2175c1a682f91d8a08bc35885570686147409584ef0a2a238200bc02d00721fac3cf885d10aa213c33c869500261ab400b851f11520c6c446401780721fac3cf8855109e19e442e86950d5a147435787e51b021fb43d38015006e189c0368017016e0d3445188b3115a0a0c1db86450d5222d4318864b1d8a1bbc16e8557083e0b5c27f8513045a362a05bc0390fd61e7c42a884f0cf2217434a86ad0a3a00b43f28d810fda1e9c00a80370c4e005c4428895110e223c3228283076e225c318864b1d8a3f7437782dd0aae0ecc20f82d710c613fc28981d70e0900b601c87eb0f3e1fb43d38855006e189c42e884f0cf21a54009803b007a01bc0388309008e3b2c05b85c10bd21abc35683470a3a0d443348673005a22fc46388bb0a3e18c432488c1092e05a445e402d82ae00b400888a9100222d429186310c960b9c3ca40b791ca22c41b388c48073215401b8627109e19e400980b6802b215401b862710ba213c33c869500261ad401c803b0b2e00543fc87f70fea1ec43cf86d71b2e1afc1c483fb0d5e1ab41a38325110a22341998ef0802b215401b8627109e19e40098015016f1afc1c780b71d96397a05bc855109e19e401b86270d7e01b4035806f00e21a1a00ac7eb0f3e1fb43d387b110ba21544278e0d1c7a18dc01b86270cf21a5435783f907f6005419a846d0c9222d200ac7eb0f3e1fb43d8885d10aa213c70683a11c7a155c035806f00da01c42e283d70cf21a5400a86af0d5a0fe41fd851d080e13b419a88ad114e144c077813a806f213c009885d006e21d408988bf002222a201bc0370226201a01bc84f10ba00dc1c480b7017100de42a884f0cf200dc01d80cf10e209e417588c7054a132c31587ed117635f446240cf90ba215442786790d2a1ad401b803b002221bc13c80b705d622d41ce82a50996221431587ed0fd60bec4588e5b098d02e60b18870811b004440b401390aa004c05c8629011a19dc023885d109e035c09787e51b021fac3cf868b0d2a00e401e84df015a147406786b1023a36b4072412f9b2e1afc1c78886823b217414486b5023a18f42258df9118223bc139886d0b510476098885c81af033c42e884f011a011c33b86630172004c3148695007200f474783890d7e1fac3f2879f1b0221046d68e2309be02b428e86b101ae37e47238864819f154405c408d909e023409788990cfe0234427812f014e23f408e88f510ba156c0678331120d04be0bc885c811b029c009884f017219e42a8812f1b2e0234448838f1d96230a097c0a710ba213c34a8039007a1fac3cf86ad0d5e14741a384e30ce60d44072411d807200f4258852909c5045e6fc87f90f4e159405386770c7a18947d88389192e0b7411d884a802702e401d803d00261a2c2e1862b10fe029c2a88878814f00e401e8116802721744278695023a004c43c887b1b5a04bc43980ad1bf221da009c85d006e00ec13c811305d602dc152839d0c02004c05384b30ae2150a053c85d1186004445740138d2a0054009818d20b223dc47e88f911862244433867b0c62029a08ec06f00e217ac05c8177023a) (ReplayFast.packedGroup 6 0x36942a0454b830e09ba2a4c27b00550aae10e82aa8a7f32846b383111a7914de62e81b91989149e2938a0a81e7280c4d080f3131514d63e88a0c8a4f27644d383671321118e019846308ba2cfa292cca91886068467945238092013c244451b8d6a1a7473f8e3c8a1b008479244039396271c4ca801112fd0e2e1358d34820f041c62b8cbf035a33e2083c107188e068465741078336066461a4101820e04041c581a5080511460848f00887724bc499891d0022246a162c94d1769041e0b7810680b30e9c02c406b8c3a01aa0ebc4b50875045e0eb8116819f199c06741f988a207e20d1c2250df5009601282c480ab19fc02a403b9c4e00ec61581a3189914166b08ccf1a35090612082d28a07251449b8011126914066108c690622318227ac7630b5513ce42d881500222072163c2c710c10fce27983f3138215944ed44f393ca27c42ac89ca89df37d439a8014832b040c7df82ff0329139e789864c89cb2fec5f981b11811138e0758e7888f712cc2a5446d88da317a208c6190c3626e21d4c41108f503461d480d0882310443e48cd481ab035463544d798ee068466e446f860a00aa16ac2d513990ea606f846e800f0ea400344c9899211ce26b819b08e5135e6248199186d092e269845d135509261248a43049628aa124c249145e09242a78a32883f107c26b819b033230aa26bcc4d035a32d2264ccc118b206b467d44ab82d612aa236c46d099230f226ac5e30eed116e743817f08b507fe0ff81e289a3059479a44c9834a3212263c07700e614d2017c035005e305a06ac0d5034a066468244bb8c023b02250c5fd1c95093e12784a08957059470343e187c207c2253c6170cf63ddc36c443b8d1610ea250c68b087600aa245c26b09151266015824f07d900de64880371a2d05c630c861d02e1125630c8fa1091f1a1426540f9888e38c2069c0d301f1104e0d181a118f50016231800481a7037c06940f981a6038c06d8c0681bb037407c40438086104a201c1a91849058e61b816319c90ea606f840281f303e41d48c3f03723292003c00708050356653819f19a900360cc81a3034a343a003c0e301a900160038005006a1b8c37684632096003474240058dda0012209c045008230a21abcc73034630b21a1c357180103761d48413034e068c612401d89ca0d0c00e807e81a7034c06c80e1181d034e60080dd1a3903460698c4d01a23002240cc5902c634aa208c1a1034a31c2201c411080631ba23dcc4d196a06ec68f40d381b2034c5f544778c3219e42bc40d581aa3162239c1a1196111be06a80db17d111b60d481a119dd119e0d481a119150c4e0d08bf883b3076427e425d861e0c4c69c405780ae2692122c25d0489117e3b0839288b73b34015403d807a25ca105c3070415004e1c08383002619a43048db6802738846d0801288833a1c1dc85cc882732b467b81a118890ea61d481b3033a06bc61343a981f2066c0cc8c30820f04040838199033e30ea080c3a9020e04021d4cc3f194a06ec67e431f89a6118c4d540f38022281a059c2ff134a0bfc4c982ff0aa6265c4bd89a70d422074410882302ea0c0418186730cd20bdc4d186790aa2266c17c8dad088234642ab856d132a247418f86c9133218f4225812d0a921fe43fb816f0efa1d1c3cf80f3016638dc1a0813104a6394c24a840908e505d61d482ff02ea26944118301060619cc22083cf0aa2264a1d4c3a9074e28340ba886106020c0c17f86730826154422083ce88af0e743a744438d3e260a1d4c98f103605d418083030ce60ea44c284418ae20be21d4c2ff0aa2104a0bac17507520eb41d2c3a513210ea649983a712350e8e1d183a9074a252a1d1c9170746246a0bac2ff123a25ec1d989a680b305d402c443f84f216743158612886b15444d8402d84e600b218ec273071e0c72213c1031e01108e331867309b90266049809905ad00f601e898a820f066c083442180f23cba20fcc4119e20684653441392fa26ec1d38992862f0e8c4c842039a0e323c1888cfe817b02f418b416d840605b2207cbef18220c44605440d809a098403f4405894a128c03f43fba072158c2b589c087e7156c2af89be87af0ec41f843cf93e2266c1d38984878b01dc03e82f4871732cc0d08c4a85970b2c737861286e31a141c685f086db34ec6b18311193d0da612c8e5286cb19d426e83ef00650d762be831482330464273435797ea06845f5417f860e05fc1c043518cf61dbc3cf85ab0d5e084c1a381e686970d3434d86b0868b0edc3a743438a1a13820bbc38d02ed0cfe31887510bbe1fe211ec3970479098e13181e6867b0a0c1db82d6867710cc19bc15706a90cd6047818c86530b642c84327882637fc6fc4319863216b2191c62b04fa0e6c3ed82250f25004e00984aa8643004c253431f802617520c2c01303090c5e0098456862b004c7dd42f9802617b2164c0130af50b160098dcc855f004c35241ff802607fa0e4c01303910a9600985048547004c74a429d80263a4a14cc01312ad0a360098dc68517004c6cd426f802635ea135c0131c1d095e0098e04849f004c6fd402b802600aa03fc01300fd091e33786670cda198478c40e981d21b7211fc6230a4d01c606c807081130594044423d85fe110a11dc6b30bf108b62b68476841719cc38542059b822832060c57f0181))) (q (ReplayFast.packedGroup 6 0x252c008895c8b43189c35f44f78d3e1d442ad84af09ed113e22781688a9315644f2869914150fe634b83f884ff09fc2a4457b8af6324c60f81b5191915ee2bd8c230336323a2bdc1a9033e307221ccfd30912190c21c44bd8e8e167a18bc29113cd0b0e1218961062e269a121c3d712f60eac4a5400d8af60b0c006414f897a090c0a7415982de05622cfc69b1bd9134e269899288fb0b646c742cf9b4e0b3c16541fd88fa07f21f0c0eb1b9d000600083e08547000415142ab80020aaa165c00105950806000820083fb00040fe40cf8002033a043c001010d0226000808882cf00040b34025800200920b5c00102d511e6000847881570004055459d80023bca2c9c0011ed914960008f60812f000404b452380021f7228dc0010ce9145630c817282db04dc090835b02d9142e1ac835b080913b64ec8345868a2752269c97d002226da246c0e10bb90f5e1d383d6890b24ac2b189e888c71a54350898c88bb0e2c1b2893284530ff41144443872e07da21fc3b3090910960d38cd6867331cc632833918610fde2b48df912410d961b289250ab6249a0c1ce8703050fd634b832087c7000435e816b1c0d0e962d187ee87170d944f2855d13e10d962b1856913b50d164c08011132d0cd64d183a713190c8631785c685f70bec60681a9034a30e217dcea71a610b6e0498f6685ab114c24640cb8b4e067c0d28caa801b15ec06582db001a32b2161c1ab05b5093631f8df31c26110a125c69f0d06380211bc56b0ad226fa11ac3a5134d0776318863d138905a62ad851a82b30e3417d415582de10fa0a7c5230715046e08581dc8197067c2d440858732164a028c6a7023500d617f8320805b189c016403387320d12000c0010b1a19ac1b285b90003000401a858b006500d62f68000806719ac1b28236800300d42c580350b3e1684000843902d210ba000c78d17261e3402880850986000401980cb08ba2f7a065c03307de40445ef803317ba2f941f1904d0ed20fda042c23500a3160c01ac0330cca19bc2ce859f0bc2092c06585870586053c028808509d214540ac840517262f8c1268001086213340aa80348587032c2c3824b0cca19bc288860b0a8619ac1b28b9905860b52065c66b06ca032c73481698c1619bc2cf85a11b0a366421240cb8b22092c33583650c1639a45cc8e391b0a05a42b8833508c6167c2ce85e1019626b2125c59f0b3a17845c984d317c62d84125858717ca0fd401984310002053c04284e916a606a428543f597ca182c337854317c619ac1b286650a222f742768af9162e154458c424b8b3e16742f0866b06ca2d84019824b17bd08de025804f0a4a08dc06583f4806b00cc01a8be316a6010437245ed80c600640548463105516e6305866f0ece39a2269c4d3006508d6305866f0469134e26684d316bd0fd6019859d119e238c1fa88f08a731f4c7e5453580360194092452580d2019c29c414982a6052226bc4a1014a12ec6e2822a829305240ab8cc2835b149426b8c4f035a32da26bc19b033230b20a5c4d71a4d051e0a581470a6a348a22dc5b901510cd608183348307116c0c1802a87c3136c1f041299fb63fd4785812900f617b2048c0730121084664c8d4b062234da106c2110419179e34a86a10bcd17b625c85130a2a1aa43ea439f87860e7a2f5c65d0cc214522f3c69d15951796345808a885f14a4734430d885e0c346bc442f886610ba0a5c155029510be2178d76861b10c46ba425d84ba32541868c9a84bf097c6f245dd88661b922ebc5291c35175625984e0869719fc1a545418d6a18fc13887b4862b0ee418a44f58c2e13d228dc4af0a81035e1dc8df101ae0f4c1768d831c750abe1dc874c8533061c14c82ae89370bcc36644958b2e146a234c6790d59102e34b862f0b92171c117840701dd09de249849484a3165c35986190cf21a5c26584770fda1fac3d887a70f3e17242e386491aaa1ab4128840b093611a40ab86e10f761b94397827504ee0d9c11c45d385ba36d22e6c5651f61172e3b28db48b8b3b5c3b2806a85473a44151816a8b7f1d9432445b38aae0e8418ac18703e60c522d8c3b91d2d0d96332836487f3186433c863109963ec43f687eb0f621e7c1fc84ed0d5912ae1dc868e88f71a9c17e8e4e87c31af4255412b8256384215cc3e103dd024679880a9012211ea15ac2b50572350224cc26b09310e7e1c3839e8b4f33d40d88cb88af715ec2d38d2c85b716a467b81bd1949020e04182da86cb197c338866f06c916be3e285e6887f16bc2d681af187510f621f827917c10fa621e83e88b5f06cc2d6457b8b4e15ea2d6cc7d1a1e06b467445ab9ae633b40d78d10853f121c14f848882bf031c011815e8b4f169c0068cb3035632b22d4c1b1036e32ea2d3c19d033233a22d1c46718450c4e604831317d9166e63e8ce9034234b22c9c6bd076e0bac74783df014a12ec250843f041d16163fb879f0ff2396c0f086730eb115f633d86311d8a0cc43fc83470f4e3e241ef436f9d723cc217dc68505f60dba0a5c14b02ae32da0a3c153028e33622bdccfd035e33122bcc66709b90ebe1d983ad12f50e8e1d183f110220eba2acc69f0d42260a0bcca0d02f2252229ac14919850ebe49983af132110de37b893c87db10f421b83ec8857269429a8a0886ab10ac1aa454d8d2a3dcc35745418c62) (q (ReplayFast.packedGroup 6 0xc861d6802c85f312c41b48fdb03a902661cc8098859315cc1518faa827b3f6c2838f5280f725944cc859d132d009e09e8ebb0286050412384e109be009c03d8eb2858f12bc2ad8494853b062c070427b84f63152119c5cb1add02f604f82a8802f1a741d58e1f0ff21e9c3d88619002e19e400883f50b9236d405e81cd04660b8c146c42d066d01360268f3b00fd013614e8695051a10bc2b682af04d60b1c502841105921f7c3eb87b10f4e3604723841b13920fc400484530c8e01344ff42c98d2a01fc33e8e8c858f0a3421782af04d60a7403f851d1b221a5416387d71b02154c72389a8858f1a5433e86ac854b153c38989ec854715cc004428d851a0a76294876c851b0a344d2807f05330d9c4c7428d80fe356403f827f86ce356a03fc52913b214a44ea89d700fe14744e98679017901fe29489d50d2a14bc296851d04fe26041a283d7055e01fc6f88ecb139e26f44b583611e1a0d2a13fc26b07662602004c41d0011025e304860301d6025a135c931126624b413587e51b021fac3cf892f1d8a3f742ab827f124a0d941fb84530fce248c28f891b074610ec1a58ecb123109fe499892d126209ac3f28d81125e3f741d0827f12561fac3cf86a9123610ec11e831b12310a2e3f687a700d509fe499892d126209ac3f28d810fd6383449786791e3a246a137c3b71d9602de17580b71ed610f2135c92d04d63cf4491426b926609fc14589291bce0e241378dad20a61f9c2f189210136001c146892b053224942b2826a85331aec7d9822c851b36b4490891f092e1f9c224893309f60a34492804704590a2e345827f051624ac137828d926636b44908327124a14a475884fd06d10a2e30c8933125e19e435f83890d2a1a2c13f826f20a61f9c6d6828b123e248433486a9092e10ec49280631d1e159410f83f100360b7c48a428b8d76178c82987e70966146c04d800684ff24cc2ab892d0c3209fc49286d10ff21e9c48f8551124e15bc6a4892084ff15b4137c9270aa2247a135c92f1266187c34a8055104a3b1448c8923008e1612087c2fd06d5001e003810e84af001c13f423d800e08f2127c0070a15060e00381828463001c24541ff800e0a620f9c0070545072600384988387001c2a5418d800e07fa0c2c007049d058e003835c8293001c20240c1800e030201ac007006904e60038184825f001c196410d800e0be2083c0070591038600381c881bb001c15240a7800e0a7203fc007051901a6003828a80cf001c1374065800e09aa031c00704ad00ae003802a809f001c03f404d8c5e0c847d6864880973e848194049837232ca01fc1a518a5006e31884e6800f001c42c40198c2e15f2003c81b00ce001c40583b7058d001e003806700d2018c402804d0092012c15683bf003220f40968c3b19960f341e582b30751006643086a1000e2134318806900ce0e8436587f70f3e16e4428851d0a5219e41a586b10a6a204c1a38442800f2184426863100d2019c1d086cb0ff21ce4031880500ca013c00d804b000e0edc40d83f1003200fc41e856d0ae62114419854f0a3220e4404852909621f6c09c8ff6807f00fc419856f077500fe031880500ce001c40d812d07420edc1f8801910c2213431880690d961fec38b87ff009e013401f8049009602d461481c3186a08c41e48587014e11cc07084091ca50066430884d0c6201a436587fb0e2e018c402816f1cce15bc2b688331bd620f2003c861109a18c4034806707421b2c3fa882302ee006c0318019031a20143ff803f0092012c06e810707960f242c18587083e001c0d68851099209640a4801106a903761e6806780ce01a6031880510c2158c2b4856b108a20f46c8883280cf018c40280490096019c034859b025e14da034c04900c62014025806702aa2184426863103ea206c086883d0b1a16e2033c58900c62014024804b01ba399c426856f0b0e20cc0b184971055018e430884d00c605bc03380691046061c42282070e3a15d42bb883d089e20ca034c06700c605bc430884d0c62012440d8371063a014c409880910160e7405b406780c605bc1a9886080c7218442686310c320194031806700d2206c35082c7077212ac6d781f3101e20242ab86850be90eee422855110550d4e1dc83bb10460fc4029881a820f013c024804b020d07567a98eb109be1794288410f821e11bc0c640bf985e06a40d28c32817b1a547ce8fdc80133bbc2238e0b04c21aa43218db70b3214bc7768405017a01fc24384890012180405f81d503a219842e1427f84fe0d4a2f6c67b13f11676059859c8bbb0e7476883531bd20d646c64593930a15444be44758ad618f405a8474890334bc63f81a119d50da628985eb0962244474540df82a6037c1b44413836e06c466f41638902104c0b1433d8c8e0cf22bdc2590c9509fe1fe827e8337346c636819b1a050c0e67081991a51078e08084fd0af5073e2c985071d7502ee05d86be82d311340b4415b82b6073c27e813b0606078a2bcc65d0af1158621981570dc10fee1fd903913e215844e5443d814a128425d843c881b111420641c78212071c75245cb9ad20c3c65145bf8c6a16fc76b45938b2637622e3c5cb1dad02667108e8f05d60edc04c864e8b73012c73545a98b26050a23ac4750efa1e722d3c6790d2a38022d1c69503c23f721f8c96107e2) (ReplayFast.packedGroup 6 0x12ec79b80a5024e029c6e1807909ae1f9c22040a7824e3d8c1c280a70456198c03c83e2810b00f425d84a11e6e029435e8e970fb608740428ecb077213f40d185e1008e02ac0c78093079a11b413540e19d960742042cda30bc6038201ec0a51e6e128410781f7065e095401e83cd040e3c2474e84d50cc619cc106807194c639a201ecf370bc2029410781f7065e0a241ef808507420ee4135823b07e201c401e8083131a282c20a89fc81070d344c789910b02261a038cd271a86304c6a68d6b1aca32740a68071010606946848c77022e3372107c27d1e6e029410783c906fd09e6214808b0bb109be3f78467183606941d241059b7e3944082838084db3a1c286425d89a626ea0e0c26b07460fc44c881c11395096e13e8ee31d2236846e18e1a84af01ac1f8425186362642126c57f00131074004826c847725dc11d896f0aa2259a11dc977047636b43de896a847725cc0198966845b26e40198a04845335146b082b318f9089635c847a80271fcc009406380c60a720b6c52b02d900060678000812f183c04b40518d6e0142046c0650119009600f8024843f25ec4c7838f126908664bd8963071a263a0ecc1c703b1083674e8da11f82001a0ffc367132507661c083071d49075612e836c838302d419c41b18066134a0d7c1b119c234340d78d6c8363104c68581bd195505ee294836882c3120c165809708f104c635d854520a6199c292412981ce05843478123003e0c1c77d80c4823f001c7474029805208a208cc4b103a90396081845a817b02f407281a503522fdc7b58c3081cb166c7b58c14817b34b465d8c0503763dac629407f8b5a016e02d81b5036230c202dcc45037632b2019c13102f600cc02d807f0aa227b44c2801113361af405e8941073209bc4c283f1068a384a05ec03302f604c402d807f0aa227b44c28011133618cc30d8e69017a3b2c1f88e130e6a173a05ec96f072201842ab83f3009a0be203fc13102f600cc02d807b8aa227c202dca0d13de186c3198a090d2a1d241b04033806601ec506817b0262186c504805700b61964135405b8d2a18cc3a48e46806701ec5068a090d2a05ec22586330262186c4eb8cdb13f200cc4a38057131e07fc15783f104d63b2c1db856b09f20ecc4f1856d009a04a402d40338c562834019842a80f705ec09880bd00f603941a2807e806736c4019811e80ff01fc34a86330c723f746fc8e470aae09ac19682e9074201341038591048636147cc8139042a09e417586010c0e0834169407f8d2a04640e086391bf2391c2ab807f065507063fc87f50f4e1b5c2a98d87127a0e4421b85cf0f9e25aa08cc3450d2a3f7472383a104d6041c08c87ed0aa610dc6c341198d2a391c1358fdd0742041c121861b0c661e9c32682dd0d2a391c1358fdd0742041c2b684e904320a0409c40e5854201ee05e817b0c6604c403d80e5128a04640e0822d03b1070605e807b01ca25140bd844b026207043ed818704d611d43e741c1817a01ec0728945023205ec09881c10c6607662a483450d8907064d184b30a5215b47cc8d85131a07541b4816f0c02014c0ec845707e104660bd85570ad60d2c3f3905304d608b4300861108b205bc0c38139131a0cd44d1821d02320e247c240e580f612cc05e86bb02f618cc09881c1008e039428d8693043e155c2b5834b02fa09ac0c3898d063a268a10fc6330c361b1400d87f90fea0b7c36b83f11d96268c1c78c5b0ca2132a0e0c07b017a05ec4ba8d970fca36046fc822d13c101ee0bd80bd00f6089203fc31504d501ee03f80bd02f618cc09881c109d201ec10c86950c3605cc3df8e351b02391c13542198cf2186c2798503043225ec4cf81730f861efc78e825a843318cc008838f1312206412840e582ea00b4059407b8d7613a4023830909861aa429e80e500f605d40168502838302f4098834502f60d2c31c407f817a05ec098823b00fe09341a28df880ff07041c48219008e130c2ab856b04d601fc3f390530bc604e47458601043e0dbc13d41c19b0e07043f6423b817a05ec112c131045a0d2c10cc3450c71047e135847507e102f62a989d9141605ec22586330262186c6a487c30f821dec36b8d87071202f44a481790f16196476582ff04d60fc435180b505be08ec5a88b4704322d3205ec3890f3e1dbc2598a0b0c36264434d831b08d225e428e80470baa13743ac811f07de27ec12b84650c56089405e43538ad6159c4f2434b82f6155c2b2856b07e6414c195818704d507fe16f864d00361efc2ab8d81062a07fa0bdc9c91396271c0bd855702623b141a2c7f903831e9c28a417b939625fc20181c102f507fe20d826a8383271c3e087bf0dae36046c38551087e0e244e081ff04d505ee4e585150263125c4e58345008e070424b8131137e124c2a9855100fe26f44e0856d1d6205f42c8817b06d10d160e08497026226fc2a98551137a08b44e041c1892e2722098c3450ff61c5c3fb879f092e15444e0834b0aa626f434f8831105a127c24e89c70cf2361c1c4897f08061964033826b02de07040988e53069e1aba1a5c7e51b020d1624b86310aa2270434f86c507ee0abc201432d9be616cc36242e98656279205bc3b71d961af41cc80b6830705fc0c140359c3200d2126c39d13c215244c182e91d960bfc19183f107ae2774126861703c1)))) (q (q (ReplayFast.packedGroup 6 0x266a077c1a313f501ee03d89ba813302644d2829913ad026604c803303fe0a7a04cc0ef04fe39a435d80ef02ae0ba434c838f0822026411d8389127a34646cc8cbd0ce6199c4e8828503c204e44ec86ff04d5055e6c88e6881df03bc4c9409988560e344c9809901df154c4cb40998066012e2a88dad1335005e4ff804b0fa2269400b826b01de0fc47658099047627242b58331069a263a04cc7d1134a005c04c84531d960edc3238201047618540a887df0636263a0a8c7b10f4e17246da822f05ba01ba04cc26b0d2a18c44f785630d8a1fe43d887a70b9208bc04c83f101df10544c74099876e191c04c806f02e2174a00bc7d1134a1a5431883b902a2278c08389ef131e005c20a823b07e20d342a6876b0e32155c2af8407045e03bc4e441518fa226941dc8631064e27240b1857713de1d4416387f905ee1ec43d38ee30816095c4a3404b93fe19fc11d8017931e10ac20a87ce801f0d7c30c86310d2a004440a88191312054400784ef08ee0e2410c821f02ea17741a88986801f19e43cf8d55068e1a5423481570c621ebc6a7842d0b92094c30c801700220b74007874101c63e1c02583a1075a0e241ef820704d5054630c86310cf2004440c8815002e0fc42cb86b50f861fac3fb8db50a2a1afc7ee8ec505ba124c1d083ad06c6155c13585fb0e0e11ac4bf400f85ca0b9c14685150cf21a54318861d0f5e1e7c2e48d4f08d2355421681570ac20cdc369872f07221dc411c806107f2003c0a8428d8cf21a5431887c30f821ebc3cf86d71a9e11a46aa8d9705190ac614487d9141a269c33c85a10fca36a41608990854716d4079427b82ee1fd41c686571c7e365210dc9410436251a0d0c9b7006628240898dad0541066e0cd82df07e1066e1f88a0b131a187423183b109dd00c60cb81a10076066c68d8c6d0b0e160c29c8e15008235746af8773193213a47ac803084c727ac130ca571409094673b85d11cb1066e0cd826319e2066c13181b3189908de1288a0a8347281c0d18527044703dc0ddcdad0469068e505839d06120a24506861f0d02217c42d835f1d960bfc4c883f100da1a6c31a81e706a2084c3e187eb094e074c27a864b0996055c2bd843301c6400c1c9414f829e068a0a6c6d90bbe1f7a018c14d0062123201fc1bb007d067e1418e98817f02fc240403585fe00d2065c0cb0606343209cc571027106662728199033e088a0cccbf903322ff206dc0db1ca904c6183802a810f08dc1a989ca800f001c0988ce9032e1634043851306d212c41648d91080e02e47888484817327c40d88a0c810f0d4c1c58dad046e272a003c13119d22db40cb800d197613540d48c31012602e4003808707c2128c2c58eb4810f02f4674813119ca1644230852904f5001e26a8093000e040c0c7802b1b5a05ec1f08de11c2e164414086ab010d04c60988ce9032e3224130800d017a32ec26a81a918620a8c1f084a3063e0ffc67142a38b220c7c6638ce284c33224674858d19ce133c4ec85690ac6273409a89ce826309847fc83e7008e04c4734426199d2065c0068cbb1e6a040c7fa81a900e60b6c618400980120a8c7058eef026e1644130814880d314cc2988068829f0b24705841d0ae6053a155c9a900662712153c2170d120c620b0c161059d0a1618082aa82430a14090838683730aec7054119823232dc62781b91a410a7e4e9803313550a7601989b6852f41841ff83e900ee0a7a143c12d097a1fda13dc9bb0ad226b213cc3dd010904d609a81458ada05f402681550ada36442f182790b2211f40a2427982aa062c2b685e3000e062406e82b6826b03cc09a86011b0904d67cc8279026a15b425c858d1b223ce42f5851306d216ec01980f7136226ec4d489ab136e061c412856b04d509e609a856d1b22178c02681458ada12e479c8513028a16420ffc97d03fe26da09ac155026908a63d083c10e7505566c88e3501ed04d62b68d911f32071c7a883291b1d012e30c804a80ff04d4114404982aa01fc0248c4a84d3111c222859084c7069c0ce8c4084ab27cc3c889fc834314140d081bf035631320d0cc71034e347a08cc35703421092013c4fd0232009a11ac42b046a09262a8825c846b266c08982cd13e1088e0d28bf0843b01342c8420f935e00cc4f540f781ee0384079420d98ea308c1888c6283cb0c3c7ed8ca0836315444dd41a38ae6059620e82a31c5212242898f690b21013e1ad8359009d00162668004826b0ad463382b118e10496014829682430a1c015411784d2098a07bc1b101e5038601989ba81570ebc11a400588620012053c4fd1d61016e02d81bd037e06dc612408584fa02141e68382810b03b401e4075935e26ec4d4844f136901c603a84d6807b029403880e1041e07dc13e803d0cd20dfc1c283b9094212ec10e81031d9602141538f37079a199c25d8543014d02160498e1709c6021401585a5090d029e27e80a50446199c32e84a1015609e435480a7024213742c5853101ee013a053c1170b2204d4053411782ca3bb47ea85d8815713f435580ab02ca14a409240ab8bc2144c0458579014f11b412440858126385c27187fd005501c613e803d0cd20dfc05282a7077201c433483850bee049c7df84d50af207942c8407184fa00f4334837f07720e14333865d09763cdc2a1877700e100f6042803d04fa) (q (ReplayFast.packedGroup 6 0x28a01ac03300ea26b2001c02904fa0e6c6ea87db0006062401a86671b320bfc1d08323005f00cc25680430539000e2d8826b04fa0e6c6ea83cb1d960e8417f83230fb60c241af82890882131403683cd03ee02b427e8103084e063c01480f90942020404985830b0e0114017834301ea02840298002805f0fc425682ff03420b8401782310066010e4d885a3137500be0a380430eae022c186802f1ca6036c60180430686096406f874117d20acc5ff413f84d6396408e83c90b35047608e8536817b0e64095400d801a07b4135409f813e02f209ec03f035606fc613413998da06dc620413187aa33f2095c011026a08d202bc135002100b613583b9002a0ee41d080570c62140c016804a824b0fc416f8946822f0c140984037842200dc0d38500817705040a180730175041e16f821a81f30e5c01e40f58b26263a01fc1bd007d00d61cd803481e719e42f6405987320162032c19703c501462ae8050805309844f5806501e60d7c25f86591b5a280c014898b04d6277c4e2812d140e0ecc77487f70ff61d1c38b859f04763b2c1cb83f100ce02d40e240f380520042032ced513a500a609a89ea803b126c00ccf310079000600082230271000600083dd027201a41e5818302fe12d474383d9009a15d42c8801907ca0ff427f85110a261cb40f3813c803312d40fc82d902ad000601481390796060c25a8023020e05fc743800107e20bbc17687c51c76198c0ca81850a660072000c06907963a1c0c1817f020e00a4032807b0a9201a4156842102720f2c743818302fe041c014851d00460f640f0863f04c6066c00c89af041e05344f381d707fa000409181c90cd2375437c8419022e180c07c8124803301a409c81e10a9200a42c183cb1d0e060c0bf810700ca14741ee819b0aa226b400c855b0ea204ac1ca4019804626b42ad84f70032101c4d883fd039101960118fc905ba278c5028a0d045a251c4dc89ef0ab605c434f801b00ca11341f885410b0611845a0402982720f2c0c184b5020e05fc743806907b203cc1f8842102ae0ff401483e50e5a05240918f531f8e03d40ac8a0c81eb08ec09f8941062e27aa014c3cb030604e40bf84b500d210840ab83f1020e0f641ee82f501ea16442bb820f005208b20abc57909be05ac091402980520ff409f81498df207ca09fc23b0436098c148843481e701a408381390796060c25a817f1d0e38ec36f866305ee08ec03284e109ba0454107822d07de0ff410d843507220a9a032c0d70c8e030c03284190aee1242034c13900d20bac1f882f107ba04fc008804b058603cc21585750c32164429d823b02da052407b413f827201a417583f105e60bc41e582dd1d0e060c0838ee31e1216c413e825b048a12d433186691c36108c7ed83eb07de0ff479885171a4a08ac2ed82a90c2a04fc4c8898b130626144c3898d067e25f209fc263022618d42e38254820f0f2c083813e82ab08144ec413f879605fc1ee8db102c636f40c383d1050607a4210813e827304e400881c31cd104e60aa8e68821f110c1df40ef858a0b44187826e81d30bfc0f340d383aa0c9411d40a3814600f2064c20701ce3a9405dc01f018902be135885f0766206204ece15048e1d7204cc0e90191017e106840f1a2a017c37581fa810b180c2fe824080b30ee41ee808503963682029c45f0de1011606981df01a1010605284a11e6e3f12018c4f91269004600882e8802b282c506801105d2012c33c801512921f6413982b10b420fc43f687eb0fca1ec43cf8da91322043c78a8a01027203da00ac0ef141a19e430c8031009500460088a0d141619e40ab804b140e186400a81a313f600c62aa83f113220b0c17e80ba802b00445038011141a012c11d809d0fd61e7c11b4011809601641f8842b002200544c6805302de00c44f68755054100c6124842a802b10ac025805907e20eac04c80f2802300540ab804b00b20fc41d5869f0c7e37cc3fa842b02ee08ec1ce87f70f3e1d1c3fc87a70e7209d4274826b02360efc2b480f30c3200c417082e300820afc02280af131a00440b940af85fa04b41a08007068e16241ef401180960044279867908d20cec0e6404180b20fc402583ab0d3e18fc6f987f5085605dc00a83bf01e61fe439c826b0ad200c417182e10c321fdc3cf87470f4e010415985f3131a205433c8469039a0cec0b94031857a3584057858900610056025805907e20eac34f863f1be610ac3fc87a705ba03cc30c801480b310ac0ab805909e203da02cc157009605d4135856904f608ec2aa869f0d921fdc07981bb002201644fb89ed0d02165411284a91b3203da0ddc98d013302642d3417582ae012c1d6826b09e20e9c34f81dd01e610ac19a897f0c32026433c85cc82b3281400bc0171411055e0ab89b902ae28140ba81bb0065055e0ab817503c2012c0ff821902b207746d6826282b3078431382730642154413589eb05461d540ac823a843305d40f089b503ff055c0258631063a00b44be8175006615446d683ce83c3251c4a18939006615446d6894082eb10ac276855304b9055e025894904e61f645068a0b0cf20ac42d083f10fca36a44c884550f4a09ac0b784d901ed02ee04c80ba809726946ac815713262694025899682af264c01989a082730304055826a813303dc215809904ba15446d68985052a) (ReplayFast.packedGroup 6 0xea4162810101e20074147803312710086005802303d5002e0108e15001900160128d530ade178c002800b07aa09b4031812a801700142b78dad004a178c6a9800b026a009c2c88439098e39e2013c26b09c6385400c40058ade114c6d680250bc6354c6cc82970cce002c13586bb07960f241e6802701122e642c88147042a138c06883a905a2007417d80bf04b20012013c3c3079a0f240058135004a09ac6a98dad0ade043c095818b013a010427180c5098e1642005c56f026a009404e86471b5a354c22985e31b32198433984c1052e009c04986d50056000c10083b71d1e18b41e983d5050201bc042800b0b8209a42f440278ade009413582d50b1e00641db8010804b354c011c18700ad00861578010803f15d40b2824d1dde382c2528137081900763f08313034a06a45f34019803e0062006c029025600341ee802304d600940da8229004e368401a8139003a008414183f105be25242b18940806b009c006820907aa16ba012c00d079a00342c7803d09fa00d40118025194235c4219902709d23c12012c00d0b1e00f41ee84fd006a008c13581b307b600946388c8101c631d4611825901fa133c057899c804b0094135403d84d6009c01e803f035d00f6006826b004e007407383890b5e04aa01ac00d04d6163401a83cd0b5500d60068035078e00342c684fd006a0f041198043047500d6006858d004609ac6b981b31906009601e80aa8047009c006826b008e00740118129006a08d2011c049008e00d4013800d0b1a008c22e83fb1e1e17ac2898417004a0484095404984d6009c023801d001a08240fa8d0f026216bc0554047801a009c09583d503b100fe1ea800c807b03241418020806b009c39d812a804f0f34006c00d00471af4095400d8046003413581011cd215140be82468047008c135800d004e0402011c00d04d604040268eba801b00d401184fd001a000c1e1826b004613f400683cb01aa00d47b581990f42015406540358022008c27e8135009a1644289847f02f600d2011c023025500d621582a509d9008e01e80470046003402683b70a2611fc6d34023808e00f40be826b0006008c18382ff041604ec72c823b08fe01e46d383fb0f720edc29f8d15033a080a011c0030046142428780c702d602541cf8384804700d4011803e808f087401ecf6b04d6011c0958049001a066402987a101960f2c06a803d00ab0a3c10d4053817a04ac006837306ea0e7a024c0491d761642024c12b02be008c0248053076e02ea029ce6f0a8e04ac135800304360f2c1db80d507e20b7c01440499dfa0032023c0470b22004417f8049001a058430181808093004476580ba808f012400887db008e3dac13581cf001a06641e5821b01aa0a3c1cb80ca809300441cb806680870f1c1e0815a807f0f0c1c2403584160e1c011c6090c22067c1418097090d007e09e803f186206a465d401d80b6012200cc11d0b35000e00e80030032155c05e802307720f2c01e83c9006a09f400f8f6b04d6010470a814508a10106077823a806b00741dc80190aae02f41e5803d1ed609ac011827d00ca04041c287a11ec6045408583070416175c83083fb00a6023200ec01d004702f400c855704f10076011801d016e0e8c6d08ee3003a00642ab84d5022e026c18380bd1d0e19cc086826b016e000c24d8e79007e0f7c35e80071fb638547a883fb01a6082c0fe85908047007405b826b1b4202f400c8557000609f414d83d904a20f6c73c803d027a027a00ec0bd1b4200642ab800300b201a400e4021838e1744752401f824e370c0488426803302f400c80b7006a0f2c00f80230082033402180210ade1102020c023006a0f2c00c80bd000608ec0208029007a029479b80550ade11041158bdb016e000c1e6805c80ab00cc116829d137601544d8405d874609ac11d807904ce363c0a58083053a15bc08940418046007c01a8019008201741e6800301ca00a40a28e15016e0fc413580bd000608ec077856f00660aac14e897d135a02d41a6812d185901761bd806c808302f4001801904d6007c011877708a2109c0c78111047602a40768077053603bc2c18eb51cd1008e00f80350796006405b80bd00063d8c010802301520a6c0404023817a09f41c283071ec6019c001803d09ae01e4091805d1cd100860018f6b00e2031200fc0350796006405b80bd000609f40118021003e0104033838500a63dac26b8f3700fa01e4200812301fe39a2029c0bd016e01041e580530792020605e827d070a019c00186bd0cd2198c135823b01ea39a4089834d0102175c70d85a90b1a06b2040cfdb0a4606b202ec5831c35014e25d805c8083007c010802307960fc405e80030476062c047802909ae029479b807d00f2084c200812301ea39a4089834d0d3603ec07981d300821f1c4f94035803202dc13580bd000608ec6d08ee30cc619cc01a80531f82024c2c48583010201d4734810509c1020670a80a71cd101d608c80f5069a044a029c029060e063c2b78099028a3b1c1d183f104d600cc155897d12e226b201acee3060e19cc05e8e871b42006401a810d031d00d600c80b7074602f46b68ee3060e368413580030476024c13c813f0b3607946b34019817a000c1dc80591b5e01a424d8019005236bc0b78db10aea15dc01a4045896e3ad2021c3771ed6))) (q (q (ReplayFast.packedGroup 5 0x1f946c0800907e20084709893500120fc411d801300460a2c24740098012008601180e1000a01ea004c6310476004c011848f0fd61e7c3f687a70d0a05c409580090d2a01842ab800b004200942ab800b076e191c06b8151090900862ab800b091e1fac3cf87ed0f4e1a14013802b08ba081c0618020805709dc0a740278aae002c012c5bd07f5002611d80130046123c3f28d81001209ac21f898c8013008c012823b0026123c3f28d810256081c157846313da38ac3a283610aae278400489c6804b08ec009848f0fca3604095898d0bce10fc13582af01ae27b41b089c6804708ec504867f0256283400b802500460f4c4c7834d039a0ecc1358df10459009611d8a0d07e2064c4c74013804e00ac0bc8025002500ae001812a804f04ac11d8013026a000c1c8821a804b08ec1c883890256000c4a2893f03c224f42a78941038600c413540138256000c0bc86310d6a08ec5048017128e1a5433f802513c6004c4fc8595047e085c13287f903a6129c3d186c5061613ac373402582f21a541c4894700460fc4012826b003e08b2012c41b076a1fe40dc87390a322722009c12b000605e400b8a090d2a08ec00983a1077237d41358287131d004e1c4812b002605bc01289ef000a08b2012c1691371008e0958e8f1c4219cc0b7822d1372001416489ef02d2278a010c011077a00841e9833d00160fcc00883bd03de07c41418003032e0ae47e5807302ba02c40118e3b005200cc76583d304760b5c099834900bd008e1de837900430a0c0008e8705ae04cc12f83de803b00143bb826b005200440018583003a0df41418f2b07e2042408180231cd20f14022401d8022000c002802902e2152400e83f100420e8401282df09de02e2012c0110006086a010c3f10b6e09ac008800302e2155c748823b0042008c27e868d03b60f7c03c8389044e00dc09281a105be39244a44023820e00ea010c0111d2208ec135800307b2108477c8074803b09ac00883b7067a3b2c1ec823b1c2a01d200cc0570321002e02b82af00ae00340c58189001600642f1811680170f34005401980160f5406e837e801704d4014801900160034002801d0022385c049800d0bc6047a00ec00500160e241358087006608b420882ab137618cc03089b68017002c0028023002200cc82981ed0f4226b44dc89ab13760e841c4824a80330084135800b0032040400e8377002100762f1801d001600641d0810100520014008837b00c6009406784d11f7e11c426d85430c0200bc11085c2804b002c08085e30022062c012818d0081009600583c9003100760058019005200142c883c3079600740018010803b) (ReplayFast.packedGroup 4 0x252416f80051d221a3c1368039000e334430186090c2213141a3858902ce00740e04005800200440048ecb07e2000c4a482df000a282c33c800d132209ac4f2812d10be216c1cb811b0c320f341e483cb196a03a46668b67042607441a78cc90666003c0288cd313e2160c005400f82a609c416f852100d6394c3e080d90e620a4a006c001001a004400485b513e206c4002400d800200440048ecb07e216d42d8800d1c261fe43d3806b043500362c980048003001400680150002012c00983350486003c06080f6802701340068575040e1644249801508c618c400283451be5000600a800d00120bfc2ba8135040e01342c88ecb072e0ee400983f1000211046ea81830cce0f7c262861107da013c12780eb006601fc107855f135100560068575032e001430c8009002a000c505802d1322081c02685911d960e5c24983f1025e16fc5004013877208f2006c009026a003402580b30d7a000c76583f10026282c4c889490b8a28047d9815480270fc409a826b08c6106c3fc87a704ae086a006c35f003200342b980f6800b10ac1168a0d0006004c09281711412005c002869513de0084249801b0ac6156c135801f13c500865068003045a00144f78017002604940b88631029e278c7ba874480273b2c004c12b0006004c11d8023091e)) (q (ReplayFast.packedGroup 1 0xfc4002855908361fe43d3806b0022000c4a2893503c224fc27c893c800b0034004800100223b2c1d183f1072e046c13582ff0d7a27944c8812d0006) (ReplayFast.packedGroup 0 0x14800d04d6000400880091d96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23480 : (runProg 6 (evenMask 217) (s23480,get4 s23480 0) p23480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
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
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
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
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h46 h52 h64 h78 h91 h96 h102 h112 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have u120 := (R u128 (R u112 (R u96 Z3310 96) 112) 128)
  have good : Claims4 f s23480 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3915 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z4897 u14 14) u78 78) u127 127),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R Z1761 u102 102),Z6781,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u117 Z2740 117)⟩,⟨⟨Z175,(R Z4238 u120 120),Z175,Z175⟩,⟨(R u117 Z1062 117),(R (R Z5256 u102 102) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2012,Z7024,Z2012,Z2012⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z415 65),(R Z4686 u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R (R Z5678 u102 102) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,Z7333,Z2222,Z2222⟩,Z3415⟩,⟨⟨Z638,(R (R (R Z4803 u14 14) u78 78) u91 91),Z638,Z638⟩,⟨Z1496,Z6270,Z1496,Z1496⟩,(R u112 Z2485 112),Z3689⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3995 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z899,(R (R Z4964 u91 91) u126 126),Z899,Z899⟩,⟨Z1814,Z6889,Z1814,Z1814⟩,(R u53 Z2759 53)⟩,⟨⟨(R Z249 u14 14),(R Z4312 u127 127),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1123,(R Z5386 u120 120),Z1123,Z1123⟩,⟨(R Z2052 u48 48),Z7142,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z3012 57)⟩,⟨⟨Z482,(R (R Z4740 u14 14) u78 78),Z482,Z482⟩,⟨Z1330,(R (R Z5784 u120 120) u126 126),Z1330,Z1330⟩,⟨Z2250,Z7435,Z2250,Z2250⟩,Z3472⟩,⟨⟨Z710,(R (R (R Z4822 u14 14) u78 78) u120 120),Z710,Z710⟩,⟨Z1553,Z6402,Z1553,Z1553⟩,(R u121 (R u117 Z2550 117) 121),Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4018 u14 14) u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z944,(R Z5017 u120 120),Z944,Z944⟩,⟨(R u68 Z1860 68),Z6920,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2822 53)⟩,⟨⟨Z322,Z4386,Z322,Z322⟩,⟨Z1158,(R Z5468 u91 91),Z1158,Z1158⟩,⟨(R u121 Z2128 121),Z7196,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3230⟩,⟨⟨(R Z544 u91 91),(R (R Z4760 u14 14) u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1364,Z6017,Z1364,Z1364⟩,⟨Z2321,Z7575,Z2321,Z2321⟩,Z3550⟩,⟨⟨Z728,(R (R Z4851 u14 14) u78 78),Z728,Z728⟩,⟨(R u96 Z1635 96),Z6510,(R u96 Z1635 96),(R u96 Z1635 96)⟩,Z2610,Z3827⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4048 u14 14) u78 78) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1006 68),(R Z5146 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u46 Z1939 46),Z6947,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z352 4),Z4554,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1189,(R Z5549 u126 126),Z1189,Z1189⟩,⟨(R Z2185 u110 110),Z7254,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3352⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4783 u14 14) u78 78) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1448,(R Z6162 u52 52),Z1448,Z1448⟩,⟨Z2416,Z7657,Z2416,Z2416⟩,Z3603⟩,⟨⟨Z748,(R (R (R Z4873 u14 14) u78 78) u124 124),Z748,Z748⟩,⟨Z1659,Z6678,Z1659,Z1659⟩,(R (R Z2713 u120 120) u124 124),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3980 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u112 (R u96 Z804 96) 112),(R (R (R (R Z4901 u14 14) u78 78) u124 124) u126 126),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1770,Z6790,Z1770,Z1770⟩,(R u117 Z2745 117)⟩,⟨⟨(R u1 Z192 1),(R Z4266 u102 102),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1076,Z5277,Z1076,Z1076⟩,⟨Z2025,Z7044,Z2025,Z2025⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4716 u120 120) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,(R Z5713 u120 120),Z1288,Z1288⟩,⟨Z2230,(R Z7351 u52 52),Z2230,Z2230⟩,Z3422⟩,⟨⟨Z644,(R (R (R Z4808 u14 14) u78 78) u91 91),Z644,Z644⟩,⟨Z1500,Z6301,Z1500,Z1500⟩,(R u128 (R u112 Z2490 112) 128),Z3716⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4003 u14 14) u78 78) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,(R Z4991 u102 102),Z913,Z913⟩,⟨(R u4 Z1822 4),Z6904,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2763 53)⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4330 u91 91),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1127,(R Z5407 u127 127),Z1127,Z1127⟩,⟨Z2083,Z7177,Z2083,Z2083⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z492 u78 78),(R (R Z4745 u14 14) u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1337,(R Z5830 u126 126),Z1337,Z1337⟩,⟨(R u112 Z2269 112),Z7450,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3493⟩,⟨⟨Z714,(R (R (R Z4838 u14 14) u78 78) u102 102),Z714,Z714⟩,⟨Z1567,Z6422,Z1567,Z1567⟩,(R Z2581 u52 52),Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4028 u14 14) u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z967 u91 91),(R Z5032 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,Z6926,Z1871,Z1871⟩,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z330,(R Z4414 u126 126),Z330,Z330⟩,⟨Z1167,(R (R Z5486 u91 91) u126 126),Z1167,Z1167⟩,⟨Z2140,Z7215,Z2140,Z2140⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4767 u14 14) u78 78) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1396,Z6054,Z1396,Z1396⟩,⟨(R Z2346 u110 110),Z7633,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3579⟩,⟨⟨Z733,(R (R (R Z4857 u14 14) u78 78) u126 126),Z733,Z733⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6534,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,(R Z2635 u52 52),Z3833⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4114 u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1013 68),(R Z5181 u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1978,Z6971,Z1978,Z1978⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z366 68),(R Z4574 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1203 u32 32),(R Z5564 u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2189,Z7262,Z2189,Z2189⟩,Z3359⟩,⟨⟨(R u68 Z590 68),(R (R Z4788 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1459,Z6190,Z1459,Z1459⟩,⟨Z2420,Z7724,Z2420,Z2420⟩,Z3633⟩,⟨⟨Z752,(R (R Z4878 u14 14) u78 78),Z752,Z752⟩,⟨(R u65 Z1694 65),Z6716,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2717 u120 120) u124 124),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3987 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z4920 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z6836,Z1788,Z1788⟩,(R u117 Z2751 117)⟩,⟨⟨(R u65 Z208 65),Z4282,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1098,(R Z5302 u127 127),Z1098,Z1098⟩,⟨Z2029,Z7070,Z2029,Z2029⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z4730 u126 126) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1302,(R Z5728 u120 120),Z1302,Z1302⟩,⟨Z2236,Z7389,Z2236,Z2236⟩,Z3428⟩,⟨⟨(R Z648 u78 78),(R (R (R (R Z4812 u14 14) u78 78) u91 91) u127 127),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1518,Z6330,Z1518,Z1518⟩,(R u112 (R Z2502 u110 110) 112),Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4007 u14 14) u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z922,(R (R Z4998 u102 102) u120 120),Z922,Z922⟩,⟨(R u4 Z1833 4),Z6908,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2808 53)⟩,⟨⟨Z289,(R Z4346 u91 91),Z289,Z289⟩,⟨Z1134,(R Z5421 u91 91),Z1134,Z1134⟩,⟨(R u121 Z2112 121),Z7182,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3075 u64 64)⟩,⟨⟨Z515,(R (R (R Z4749 u14 14) u78 78) u126 126),Z515,Z515⟩,⟨Z1342,(R (R (R Z5871 u120 120) u126 126) u127 127),Z1342,Z1342⟩,⟨(R u112 Z2279 112),Z7480,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3528⟩,⟨⟨Z718,(R (R (R Z4843 u14 14) u78 78) u102 102),Z718,Z718⟩,⟨Z1571,(R Z6442 u52 52),Z1571,Z1571⟩,Z2599,Z3789⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z976 4),(R Z5049 u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),Z6936,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z335 4),(R Z4482 u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1176,(R Z5522 u102 102),Z1176,Z1176⟩,⟨Z2151,Z7229,Z2151,Z2151⟩,Z3319⟩,⟨⟨(R u4 Z561 4),(R (R Z4773 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1404,(R Z6093 u52 52),Z1404,Z1404⟩,⟨(R u46 Z2356 46),Z7644,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3589⟩,⟨⟨Z738,(R (R Z4862 u14 14) u78 78),Z738,Z738⟩,⟨(R u96 Z1644 96),Z6578,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2649,Z3840⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4134,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1027 53),(R (R Z5192 u126 126) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1986,Z6979,Z1986,Z1986⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z373 68),Z4600,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1219 96),(R (R Z5583 u120 120) u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2198,Z7295,Z2198,Z2198⟩,Z3378⟩,⟨⟨Z611,(R (R Z4793 u14 14) u78 78),Z611,Z611⟩,⟨Z1473,Z6210,Z1473,Z1473⟩,⟨(R u112 Z2431 112),Z7784,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3642⟩,⟨⟨Z756,(R (R (R Z4882 u14 14) u78 78) u127 127),Z756,Z756⟩,⟨Z1723,Z6748,Z1723,Z1723⟩,(R u53 Z2726 53),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z885,(R Z4950 u126 126),Z885,Z885⟩,⟨Z1803,(R Z6876 u52 52),Z1803,Z1803⟩,(R u53 Z2755 53)⟩,⟨⟨(R u65 Z218 65),(R Z4306 u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1114,(R (R Z5312 u126 126) u127 127),Z1114,Z1114⟩,⟨Z2034,Z7109,Z2034,Z2034⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z462 u14 14),(R (R Z4735 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1313,(R Z5759 u126 126),Z1313,Z1313⟩,⟨Z2240,Z7424,Z2240,Z2240⟩,Z3467⟩,⟨⟨Z706,(R (R Z4817 u14 14) u78 78),Z706,Z706⟩,⟨(R u96 Z1528 96),Z6362,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u57 (R u53 Z2524 53) 57),Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4012 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z938,(R Z5010 u126 126),Z938,Z938⟩,⟨(R u68 Z1853 68),Z6912,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2818 53)⟩,⟨⟨Z303,(R (R Z4368 u91 91) u127 127),Z303,Z303⟩,⟨Z1146,(R Z5454 u91 91),Z1146,Z1146⟩,⟨(R u121 Z2121 121),Z7192,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z532,(R (R (R Z4756 u14 14) u78 78) u102 102),Z532,Z532⟩,⟨Z1349,Z5978,Z1349,Z1349⟩,⟨(R u46 Z2297 46),Z7513,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3540⟩,⟨⟨Z722,(R (R (R (R Z4847 u14 14) u78 78) u102 102) u126 126),Z722,Z722⟩,⟨(R u96 Z1582 96),Z6494,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2605,Z3805⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4044 u14 14) u78 78) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z987 4),(R Z5072 u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1917 117),Z6940,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z345 4),(R (R Z4506 u102 102) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1180,(R Z5540 u126 126),Z1180,Z1180⟩,⟨Z2177,Z7243,Z2177,Z2177⟩,Z3337⟩,⟨⟨(R u68 Z574 68),(R (R Z4778 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1431 96),Z6118,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2412,Z7649,Z2412,Z2412⟩,Z3595⟩,⟨⟨Z743,(R (R (R Z4867 u14 14) u78 78) u127 127),Z743,Z743⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6634,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,Z2662,Z3859⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4158,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1053 117),(R (R Z5220 u91 91) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2007,Z6998,Z2007,Z2007⟩,(R u57 Z2947 57)⟩,⟨⟨Z387,(R Z4634 u120 120),Z387,Z387⟩,⟨(R u57 Z1239 57),(R Z5663 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z7300,Z2212,Z2212⟩,Z3385⟩,⟨⟨Z619,(R (R (R Z4798 u14 14) u78 78) u127 127),Z619,Z619⟩,⟨Z1479,(R Z6226 u52 52),Z1479,Z1479⟩,⟨Z2438,(R Z7835 u52 52),Z2438,Z2438⟩,Z3651⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R (R Z4892 u14 14) u78 78) u126 126),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1736,Z6761,Z1736,Z1736⟩,(R u53 Z2735 53),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3974 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z790 96),(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1762,Z6782,Z1762,Z1762⟩,(R u117 Z2741 117)⟩,⟨⟨(R u1 Z176 1),(R Z4252 u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1064 117),Z5260,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2013,Z7028,Z2013,Z2013⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z418 65),(R Z4706 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R (R Z5696 u102 102) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,Z7334,Z2223,Z2223⟩,Z3417⟩,⟨⟨Z639,(R (R (R Z4804 u14 14) u78 78) u91 91),Z639,Z639⟩,⟨Z1497,Z6282,Z1497,Z1497⟩,(R u128 (R u112 Z2486 112) 128),Z3690⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3996 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z901,Z4971,Z901,Z901⟩,⟨Z1815,Z6898,Z1815,Z1815⟩,(R u53 Z2760 53)⟩,⟨⟨(R Z250 u14 14),(R Z4314 u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1124,(R Z5388 u126 126),Z1124,Z1124⟩,⟨(R u112 Z2061 112),Z7164,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z487 u78 78),(R (R Z4741 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1334,(R Z5794 u126 126),Z1334,Z1334⟩,⟨Z2256,Z7439,Z2256,Z2256⟩,Z3475⟩,⟨⟨Z711,(R (R (R Z4823 u14 14) u78 78) u124 124),Z711,Z711⟩,⟨Z1564,Z6406,Z1564,Z1564⟩,(R u121 (R u117 Z2551 117) 121),Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4019 u14 14) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z956,(R Z5019 u126 126),Z956,Z956⟩,⟨(R u68 Z1862 68),Z6921,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2844 117)⟩,⟨⟨Z327,Z4390,Z327,Z327⟩,⟨Z1161,(R (R Z5469 u91 91) u120 120),Z1161,Z1161⟩,⟨Z2136,Z7197,Z2136,Z2136⟩,Z3231⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4764 u14 14) u78 78) u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1365,(R Z6022 u52 52),Z1365,Z1365⟩,⟨(R Z2342 u110 110),(R Z7586 u52 52),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3566⟩,⟨⟨Z730,(R (R Z4853 u14 14) u78 78),Z730,Z730⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6514,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,Z2611,Z3828⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4058,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1008 68),(R Z5155 u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u46 Z1942 46),Z6956,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z353 4),Z4556,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1192,Z5551,Z1192,Z1192⟩,⟨Z2186,Z7257,Z2186,Z2186⟩,Z3353⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1449,Z6178,Z1449,Z1449⟩,⟨Z2417,Z7688,Z2417,Z2417⟩,Z3613⟩,⟨⟨Z749,(R (R (R Z4874 u14 14) u78 78) u126 126),Z749,Z749⟩,⟨(R u1 Z1663 1),(R Z6682 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2714 u120 120) u124 124),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3984 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R (R (R (R Z4902 u14 14) u78 78) u124 124) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,Z6803,Z1771,Z1771⟩,(R u117 Z2747 117)⟩,⟨⟨(R u1 Z193 1),Z4270,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1087,Z5287,Z1087,Z1087⟩,⟨Z2026,Z7050,Z2026,Z2026⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4722 u124 124) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1289,(R Z5715 u126 126),Z1289,Z1289⟩,⟨Z2233,Z7353,Z2233,Z2233⟩,Z3424⟩,⟨⟨Z645,(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),Z645,Z645⟩,⟨Z1505,Z6310,Z1505,Z1505⟩,(R u128 (R u112 Z2497 112) 128),Z3718⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4004 u14 14) u78 78) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z914,(R Z4992 u102 102),Z914,Z914⟩,⟨(R u4 Z1825 4),Z6905,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2786 117)⟩,⟨⟨(R Z277 u102 102),(R Z4332 u91 91),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1128,(R Z5410 u126 126),Z1128,Z1128⟩,⟨(R u57 Z2086 57),Z7178,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨⟨Z493,(R (R Z4746 u14 14) u78 78),Z493,Z493⟩,⟨Z1338,(R (R Z5833 u120 120) u126 126),Z1338,Z1338⟩,⟨Z2272,Z7455,Z2272,Z2272⟩,Z3498⟩,⟨⟨Z715,(R (R (R Z4839 u14 14) u78 78) u102 102),Z715,Z715⟩,⟨Z1568,Z6426,Z1568,Z1568⟩,(R Z2582 u52 52),Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z969 u91 91),(R Z5034 u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1874 53),Z6929,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z332,(R Z4470 u102 102),Z332,Z332⟩,⟨Z1169,(R (R Z5500 u91 91) u124 124),Z1169,Z1169⟩,⟨(R u46 Z2141 46),Z7224,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1397,Z6062,Z1397,Z1397⟩,⟨Z2347,Z7634,Z2347,Z2347⟩,Z3583⟩,⟨⟨Z735,(R (R (R Z4858 u14 14) u78 78) u127 127),Z735,Z735⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6546,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,Z2646,Z3835⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4116 u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1015 68),(R Z5185 u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1979,Z6972,Z1979,Z1979⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z367 68),(R Z4582 u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1210 96),(R Z5565 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2190,Z7269,Z2190,Z2190⟩,Z3373⟩,⟨⟨(R u68 Z592 68),(R (R Z4789 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1469,Z6194,Z1469,Z1469⟩,⟨Z2421,(R Z7730 u52 52),Z2421,Z2421⟩,Z3635⟩,⟨⟨Z753,(R (R (R Z4879 u14 14) u78 78) u120 120),Z753,Z753⟩,⟨(R u65 Z1700 65),Z6719,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2718 u120 120) u124 124),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3988 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,Z4929,Z864,Z864⟩,⟨Z1789,(R Z6837 u52 52),Z1789,Z1789⟩,(R u117 Z2752 117)⟩,⟨⟨(R u65 Z212 65),Z4290,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1099,(R Z5306 u127 127),Z1099,Z1099⟩,⟨Z2030,Z7079,Z2030,Z2030⟩,Z2999⟩,⟨⟨Z436,(R (R Z4732 u126 126) u127 127),Z436,Z436⟩,⟨Z1305,(R Z5730 u126 126),Z1305,Z1305⟩,⟨Z2237,Z7399,Z2237,Z2237⟩,Z3430⟩,⟨⟨(R Z649 u78 78),(R (R (R Z4814 u14 14) u78 78) u102 102),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6342 u52 52),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,Z2507,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4008 u14 14) u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z924,(R (R Z5000 u102 102) u126 126),Z924,Z924⟩,⟨(R u4 Z1836 4),Z6909,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2809 53)⟩,⟨⟨Z290,(R Z4350 u91 91),Z290,Z290⟩,⟨Z1135,(R Z5423 u91 91),Z1135,Z1135⟩,⟨(R u121 Z2115 121),Z7185,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z517,(R (R (R Z4750 u14 14) u78 78) u127 127),Z517,Z517⟩,⟨Z1343,Z5903,Z1343,Z1343⟩,⟨(R u112 Z2281 112),(R Z7486 u52 52),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3534⟩,⟨⟨Z719,(R (R (R Z4844 u14 14) u78 78) u102 102),Z719,Z719⟩,⟨Z1572,Z6454,Z1572,Z1572⟩,Z2600,Z3792⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R (R Z4041 u14 14) u78 78) u126 126),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u4 Z978 4),(R (R Z5052 u120 120) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1911 117),Z6937,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z339 4),(R Z4490 u102 102),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1177,(R (R Z5530 u102 102) u126 126),Z1177,Z1177⟩,⟨(R u46 Z2154 46),Z7233,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3323⟩,⟨⟨(R u4 Z563 4),(R (R Z4774 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1409,(R Z6094 u52 52),Z1409,Z1409⟩,⟨(R u46 Z2365 46),Z7645,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3591⟩,⟨⟨Z739,(R (R (R Z4864 u14 14) u78 78) u120 120),Z739,Z739⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6582,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,Z2659,Z3841⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4146,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1032 53),(R Z5207 u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1998,Z6983,Z1998,Z1998⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z378 68),(R Z4606 u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1222 96),(R (R Z5585 u124 124) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2200,Z7296,Z2200,Z2200⟩,Z3380⟩,⟨⟨Z613,(R (R (R Z4795 u14 14) u78 78) u120 120),Z613,Z613⟩,⟨Z1474,Z6213,Z1474,Z1474⟩,⟨(R u112 Z2432 112),Z7788,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3644⟩,⟨⟨Z757,(R (R Z4889 u14 14) u78 78),Z757,Z757⟩,⟨Z1724,Z6749,Z1724,Z1724⟩,(R u53 Z2728 53),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z888,(R Z4951 u127 127),Z888,Z888⟩,⟨Z1805,Z6884,Z1805,Z1805⟩,(R u53 Z2756 53)⟩,⟨⟨(R u65 Z219 65),(R Z4309 u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1115,(R Z5339 u127 127),Z1115,Z1115⟩,⟨Z2040,Z7119,Z2040,Z2040⟩,(R u57 Z3003 57)⟩,⟨⟨Z464,(R (R (R Z4736 u14 14) u78 78) u91 91),Z464,Z464⟩,⟨Z1316,Z5763,Z1316,Z1316⟩,⟨Z2241,Z7425,Z2241,Z2241⟩,Z3469⟩,⟨⟨Z707,(R (R Z4818 u14 14) u78 78),Z707,Z707⟩,⟨Z1531,Z6374,Z1531,Z1531⟩,(R u57 (R u53 Z2525 53) 57),Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4014 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z940,Z5012,Z940,Z940⟩,⟨(R u68 Z1854 68),Z6914,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2819 53)⟩,⟨⟨Z306,(R Z4374 u102 102),Z306,Z306⟩,⟨Z1151,(R (R Z5462 u91 91) u126 126),Z1151,Z1151⟩,⟨(R u121 Z2123 121),Z7193,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z540 u91 91),(R (R Z4757 u14 14) u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1353,Z5982,Z1353,Z1353⟩,⟨(R u46 Z2299 46),Z7522,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3543⟩,⟨⟨Z723,(R (R (R (R Z4848 u14 14) u78 78) u102 102) u127 127),Z723,Z723⟩,⟨(R u96 Z1587 96),Z6498,(R u96 Z1587 96),(R u96 Z1587 96)⟩,Z2607,Z3806⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4045 u14 14) u78 78) u127 127),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z999 68),(R Z5087 u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1925,Z6941,Z1925,Z1925⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z346 4),(R Z4538 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1181,Z5542,Z1181,Z1181⟩,⟨Z2178,Z7245,Z2178,Z2178⟩,Z3339⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4780 u14 14) u78 78) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1432 96),Z6130,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2413,(R Z7650 u52 52),Z2413,Z2413⟩,Z3596⟩,⟨⟨Z744,(R (R Z4868 u14 14) u78 78),Z744,Z744⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6642,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,Z2663,Z3860⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4166,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),Z5225,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2008,Z7003,Z2008,Z2008⟩,(R u57 Z2948 57)⟩,⟨⟨(R u1 Z389 1),(R Z4638 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R (R Z5670 u102 102) u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,Z7301,Z2216,Z2216⟩,Z3386⟩,⟨⟨(R Z622 u14 14),(R (R (R Z4799 u14 14) u78 78) u91 91),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1485,Z6234,Z1485,Z1485⟩,Z2440,Z3672⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z4893 u14 14) u78 78) u127 127),(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨Z1738,Z6764,Z1738,Z1738⟩,(R u53 Z2736 53),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3976 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u96 Z792 96),(R (R (R (R Z4899 u14 14) u78 78) u120 120) u126 126),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R Z1763 u102 102),Z6784,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u117 Z2742 117)⟩,⟨⟨(R u1 Z180 1),(R Z4254 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1067 117),(R Z5273 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2021,(R Z7034 u52 52),Z2021,Z2021⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z421 65),(R Z4708 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5703 u102 102) u120 120) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z7340,Z2224,Z2224⟩,Z3418⟩,⟨⟨Z640,(R (R (R Z4805 u14 14) u78 78) u91 91),Z640,Z640⟩,⟨Z1498,(R Z6286 u52 52),Z1498,Z1498⟩,(R u112 Z2487 112),Z3692⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4001 u14 14) u78 78) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R Z4977 u126 126),Z908,Z908⟩,⟨Z1817,Z6901,Z1817,Z1817⟩,(R u53 Z2761 53)⟩,⟨⟨Z251,(R (R Z4322 u91 91) u102 102),Z251,Z251⟩,⟨Z1125,(R Z5395 u126 126),Z1125,Z1125⟩,⟨(R u112 Z2065 112),Z7173,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z488 u78 78),(R (R Z4742 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1335,(R Z5809 u126 126),Z1335,Z1335⟩,⟨(R Z2264 u48 48),Z7441,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3488⟩,⟨⟨Z712,(R (R (R Z4824 u14 14) u78 78) u126 126),Z712,Z712⟩,⟨Z1565,Z6410,Z1565,Z1565⟩,Z2560,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4020 u14 14) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z964 u91 91),(R Z5025 u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),Z6923,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2845 117)⟩,⟨⟨Z328,Z4398,Z328,Z328⟩,⟨Z1163,(R (R Z5471 u91 91) u126 126),Z1163,Z1163⟩,⟨(R u46 Z2137 46),Z7199,(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1367,Z6050,Z1367,Z1367⟩,⟨(R Z2344 u110 110),Z7602,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3568⟩,⟨⟨Z731,(R (R (R Z4855 u14 14) u78 78) u120 120),Z731,Z731⟩,⟨(R u96 Z1637 96),Z6522,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2613,Z3829⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4086,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1010 68),(R Z5163 u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1947,Z6962,Z1947,Z1947⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z361 68),Z4566,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1195,(R Z5557 u126 126),Z1195,Z1195⟩,⟨(R Z2187 u110 110),Z7259,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3355⟩,⟨⟨(R u68 Z587 68),(R (R Z4785 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1450,Z6182,Z1450,Z1450⟩,⟨Z2418,(R Z7695 u52 52),Z2418,Z2418⟩,Z3620⟩,⟨⟨Z750,(R (R (R Z4875 u14 14) u78 78) u127 127),Z750,Z750⟩,⟨(R u65 Z1689 65),(R Z6702 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2715 u120 120),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3985 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R (R (R Z4903 u14 14) u78 78) u126 126) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,Z6819,Z1782,Z1782⟩,(R u117 Z2748 117)⟩,⟨⟨(R u65 Z202 65),Z4274,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1088,(R Z5290 u126 126),Z1088,Z1088⟩,⟨Z2027,Z7053,Z2027,Z2027⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z4726 u124 124) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1299,(R Z5721 u120 120),Z1299,Z1299⟩,⟨Z2234,Z7359,Z2234,Z2234⟩,Z3425⟩,⟨⟨(R Z646 u78 78),(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1507,Z6313,Z1507,Z1507⟩,(R u128 (R u112 Z2499 112) 128),Z3719⟩⟩,⟨⟨⟨Z35,(R (R Z4005 u14 14) u78 78),Z35,Z35⟩,⟨Z915,(R Z4993 u102 102),Z915,Z915⟩,⟨(R u4 Z1827 4),Z6906,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R (R (R Z2805 u102 102) u120 120) u126 126)⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4334 u91 91),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1129,(R (R Z5413 u120 120) u126 126),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z7179,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3073 u52 52) u64 64)⟩,⟨⟨Z512,(R (R (R Z4747 u14 14) u78 78) u120 120),Z512,Z512⟩,⟨Z1339,(R (R Z5862 u126 126) u127 127),Z1339,Z1339⟩,⟨(R u112 Z2273 112),Z7458,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3500⟩,⟨⟨Z716,(R (R (R Z4840 u14 14) u78 78) u102 102),Z716,Z716⟩,⟨Z1569,Z6430,Z1569,Z1569⟩,Z2585,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4036 u14 14) u78 78) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z970,(R Z5045 u126 126),Z970,Z970⟩,⟨(R u53 Z1879 53),Z6934,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z2883 u64 64)⟩,⟨⟨Z333,(R Z4478 u102 102),Z333,Z333⟩,⟨Z1172,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1172,Z1172⟩,⟨(R u46 Z2147 46),Z7227,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3237⟩,⟨⟨(R u4 Z557 4),(R (R Z4770 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1398,Z6077,Z1398,Z1398⟩,⟨(R u46 Z2353 46),(R Z7641 u52 52),(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3585⟩,⟨⟨Z736,(R (R Z4859 u14 14) u78 78),Z736,Z736⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z6562 u52 52),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,Z2647,Z3837⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4126,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1016 68),(R (R Z5188 u120 120) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1982,Z6973,Z1982,Z1982⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z371 68),(R Z4584 u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1213 96),(R Z5576 u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2194,Z7284,Z2194,Z2194⟩,Z3375⟩,⟨⟨Z595,(R (R Z4790 u14 14) u78 78),Z595,Z595⟩,⟨Z1470,Z6200,Z1470,Z1470⟩,⟨(R u112 Z2428 112),Z7738,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3637⟩,⟨⟨Z754,(R (R (R Z4880 u14 14) u78 78) u124 124),Z754,Z754⟩,⟨Z1706,Z6728,Z1706,Z1706⟩,(R u53 Z2721 53),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3989 u14 14) u78 78) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z879,(R Z4935 u126 126),Z879,Z879⟩,⟨Z1790,Z6853,Z1790,Z1790⟩,Z2753⟩,⟨⟨(R u65 Z213 65),Z4294,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1103,(R (R Z5309 u120 120) u127 127),Z1103,Z1103⟩,⟨Z2031,Z7086,Z2031,Z2031⟩,(R u57 Z3000 57)⟩,⟨⟨Z440,(R (R Z4733 u14 14) u78 78),Z440,Z440⟩,⟨Z1310,(R (R Z5748 u120 120) u126 126),Z1310,Z1310⟩,⟨Z2238,Z7408,Z2238,Z2238⟩,Z3441⟩,⟨⟨(R Z650 u78 78),(R (R Z4815 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6350,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4010 u14 14) u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z926,Z5002,Z926,Z926⟩,⟨(R u68 Z1848 68),Z6910,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2810 53)⟩,⟨⟨Z301,(R (R Z4354 u91 91) u120 120),Z301,Z301⟩,⟨Z1137,(R (R Z5429 u91 91) u126 126),Z1137,Z1137⟩,⟨(R u121 Z2117 121),Z7190,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z523,(R (R (R Z4753 u14 14) u78 78) u91 91),Z523,Z523⟩,⟨Z1346,(R Z5947 u52 52),Z1346,Z1346⟩,⟨(R Z2292 u124 124),Z7502,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3536⟩,⟨⟨Z720,(R (R (R (R Z4845 u14 14) u78 78) u102 102) u120 120),Z720,Z720⟩,⟨Z1573,Z6456,Z1573,Z1573⟩,Z2601,Z3801⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4042 u14 14) u78 78) u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z982 4),(R (R Z5055 u124 124) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1913 117),Z6938,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z4498 u102 102) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1178,Z5532,Z1178,Z1178⟩,⟨Z2166,Z7235,Z2166,Z2166⟩,Z3325⟩,⟨⟨(R u4 Z564 4),(R (R Z4775 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1415 u32 32),Z6110,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R u46 (R Z2370 u14 14) 46) u48 48),Z7646,(R (R u46 (R Z2370 u14 14) 46) u48 48),(R (R u46 (R Z2370 u14 14) 46) u48 48)⟩,Z3593⟩,⟨⟨Z740,(R (R (R Z4865 u14 14) u78 78) u124 124),Z740,Z740⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z6594 u52 52),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,Z2660,Z3854⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4150,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1038 53),(R Z5212 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2001,Z6989,Z2001,Z2001⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z379 68),(R Z4614 u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1231 u120 120),(R (R Z5586 u126 126) u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2207,Z7297,Z2207,Z2207⟩,Z3382⟩,⟨⟨Z615,(R (R (R Z4796 u14 14) u78 78) u124 124),Z615,Z615⟩,⟨Z1475,Z6214,Z1475,Z1475⟩,⟨(R u112 Z2434 112),(R Z7806 u52 52),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3645⟩,⟨⟨Z758,(R (R (R Z4890 u14 14) u78 78) u120 120),Z758,Z758⟩,⟨Z1729,Z6752,Z1729,Z1729⟩,(R u53 Z2729 53),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3993 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,(R Z4956 u91 91),Z895,Z895⟩,⟨Z1808,Z6885,Z1808,Z1808⟩,(R u53 Z2757 53)⟩,⟨⟨Z225,(R Z4310 u127 127),Z225,Z225⟩,⟨Z1116,(R Z5371 u126 126),Z1116,Z1116⟩,⟨Z2042,(R Z7126 u52 52),Z2042,Z2042⟩,(R u57 Z3010 57)⟩,⟨⟨Z470,(R (R Z4737 u14 14) u78 78),Z470,Z470⟩,⟨Z1328,(R Z5766 u126 126),Z1328,Z1328⟩,⟨Z2242,Z7428,Z2242,Z2242⟩,Z3470⟩,⟨⟨Z708,(R (R Z4820 u14 14) u78 78),Z708,Z708⟩,⟨(R u96 Z1537 96),Z6378,(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u121 (R u117 Z2538 117) 121),Z3746⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4016 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z941,Z5013,Z941,Z941⟩,⟨(R u68 Z1857 68),(R Z6915 u52 52),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2820 53)⟩,⟨⟨Z316,Z4378,Z316,Z316⟩,⟨Z1153,(R Z5464 u91 91),Z1153,Z1153⟩,⟨(R u121 Z2125 121),Z7194,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z541,(R (R Z4758 u14 14) u78 78),Z541,Z541⟩,⟨Z1358,Z5990,Z1358,Z1358⟩,⟨(R u46 Z2302 46),Z7536,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3546⟩,⟨⟨Z724,(R (R Z4849 u14 14) u78 78),Z724,Z724⟩,⟨Z1593,Z6501,Z1593,Z1593⟩,Z2608,Z3823⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4046 u14 14) u78 78) u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1002 68),(R Z5114 u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u46 Z1935 46),Z6943,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z347 4),(R Z4540 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1182,Z5543,Z1182,Z1182⟩,⟨(R Z2183 u110 110),(R Z7246 u52 52),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3341⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6146,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2414,Z7654,Z2414,Z2414⟩,Z3601⟩,⟨⟨Z745,(R (R Z4870 u14 14) u78 78),Z745,Z745⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z6646 u52 52),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,Z2665,Z3861⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4174 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),Z5227,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2009,Z7006,Z2009,Z2009⟩,(R u57 Z2949 57)⟩,⟨⟨(R u1 Z392 1),(R Z4642 u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z5671 u102 102) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,Z7304,Z2220,Z2220⟩,Z3412⟩,⟨⟨(R Z623 u14 14),(R (R (R (R Z4801 u14 14) u78 78) u91 91) u102 102),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1487,Z6242,Z1487,Z1487⟩,Z2442,Z3684⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z4895 u14 14) u78 78) u124 124),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1746,Z6776,Z1746,Z1746⟩,(R u117 Z2737 117),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3978 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u112 (R u96 Z794 96) 112),(R (R (R (R Z4900 u14 14) u78 78) u120 120) u127 127),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨Z1765,Z6787,Z1765,Z1765⟩,(R u117 Z2744 117)⟩,⟨⟨(R u1 Z186 1),Z4258,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1069 117),(R Z5275 u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2024,Z7038,Z2024,Z2024⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z4714 u120 120) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5709,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z7350,Z2225,Z2225⟩,Z3420⟩,⟨⟨Z641,(R (R (R Z4807 u14 14) u78 78) u91 91),Z641,Z641⟩,⟨Z1499,Z6298,Z1499,Z1499⟩,(R u128 (R u112 Z2488 112) 128),Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4002 u14 14) u78 78) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,(R Z4978 u127 127),Z911,Z911⟩,⟨Z1818,Z6902,Z1818,Z1818⟩,(R u53 Z2762 53)⟩,⟨⟨(R Z275 u78 78),(R Z4326 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1126,(R Z5396 u127 127),Z1126,Z1126⟩,⟨(R (R Z2079 u102 102) u120 120),Z7176,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z491 u78 78),(R (R Z4743 u14 14) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1336,(R (R Z5812 u120 120) u126 126),Z1336,Z1336⟩,⟨Z2266,(R Z7442 u52 52),Z2266,Z2266⟩,Z3491⟩,⟨⟨Z713,(R (R (R Z4825 u14 14) u78 78) u127 127),Z713,Z713⟩,⟨Z1566,Z6414,Z1566,Z1566⟩,Z2580,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4026 u14 14) u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z966,(R Z5027 u126 126),Z966,Z966⟩,⟨(R u68 Z1864 68),Z6925,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2848 117)⟩,⟨⟨Z329,(R Z4406 u120 120),Z329,Z329⟩,⟨Z1165,(R (R Z5479 u91 91) u126 126),Z1165,Z1165⟩,⟨Z2138,(R Z7200 u52 52),Z2138,Z2138⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4766 u14 14) u78 78) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,Z6053,Z1394,Z1394⟩,⟨(R Z2345 u110 110),(R Z7603 u52 52),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3575⟩,⟨⟨Z732,(R (R (R Z4856 u14 14) u78 78) u124 124),Z732,Z732⟩,⟨(R u96 Z1638 96),(R Z6526 u52 52),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R Z2634 u52 52),Z3830⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4090,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1012 68),(R Z5170 u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1977,Z6968,Z1977,Z1977⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z365 68),Z4570,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1198,(R Z5562 u120 120),Z1198,Z1198⟩,⟨(R Z2188 u110 110),Z7260,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3357⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4787 u14 14) u78 78) u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1455,Z6185,Z1455,Z1455⟩,⟨Z2419,Z7702,Z2419,Z2419⟩,Z3632⟩,⟨⟨Z751,(R (R Z4877 u14 14) u78 78),Z751,Z751⟩,⟨(R u65 Z1692 65),Z6714,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2716 u124 124),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3986 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z4919 u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z6823,Z1787,Z1787⟩,(R u117 Z2750 117)⟩,⟨⟨(R u65 Z206 65),Z4278,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1090,(R Z5301 u126 126),Z1090,Z1090⟩,⟨Z2028,Z7065,Z2028,Z2028⟩,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4728 u124 124) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1300,(R Z5723 u126 126),Z1300,Z1300⟩,⟨Z2235,Z7367,Z2235,Z2235⟩,Z3427⟩,⟨⟨(R Z647 u78 78),(R (R (R (R Z4811 u14 14) u78 78) u91 91) u126 126),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1509,Z6314,Z1509,Z1509⟩,(R u128 (R u112 Z2500 112) 128),Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4006 u14 14) u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,(R Z4994 u102 102),Z917,Z917⟩,⟨(R u4 Z1831 4),Z6907,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2807 53)⟩,⟨⟨Z281,(R Z4338 u91 91),Z281,Z281⟩,⟨Z1131,(R (R Z5417 u126 126) u127 127),Z1131,Z1131⟩,⟨(R u57 Z2095 57),Z7181,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3074 u52 52) u64 64)⟩,⟨⟨Z514,(R (R (R Z4748 u14 14) u78 78) u124 124),Z514,Z514⟩,⟨Z1340,(R (R Z5864 u120 120) u126 126),Z1340,Z1340⟩,⟨(R u112 Z2275 112),Z7465,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3505⟩,⟨⟨Z717,(R (R (R Z4841 u14 14) u78 78) u102 102),Z717,Z717⟩,⟨Z1570,Z6438,Z1570,Z1570⟩,Z2598,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4038 u14 14) u78 78) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z973 4),(R Z5046 u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),Z6935,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2914 57)⟩,⟨⟨Z334,(R Z4480 u102 102),Z334,Z334⟩,⟨Z1175,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1175,Z1175⟩,⟨(R u46 Z2149 46),Z7228,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3317⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4772 u14 14) u78 78) u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1403,Z6078,Z1403,Z1403⟩,⟨(R u46 Z2354 46),Z7643,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3586⟩,⟨⟨Z737,(R (R Z4860 u14 14) u78 78),Z737,Z737⟩,⟨(R u96 Z1643 96),Z6574,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2648,Z3839⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4130 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1023,(R (R Z5191 u124 124) u127 127),Z1023,Z1023⟩,⟨Z1984,Z6976,Z1984,Z1984⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z372 68),Z4598,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1216 96),(R (R Z5582 u120 120) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2196,(R Z7290 u52 52),Z2196,Z2196⟩,Z3376⟩,⟨⟨Z599,(R (R Z4791 u14 14) u78 78),Z599,Z599⟩,⟨Z1472,Z6206,Z1472,Z1472⟩,⟨(R u112 Z2429 112),Z7760,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3641⟩,⟨⟨Z755,(R (R (R Z4881 u14 14) u78 78) u126 126),Z755,Z755⟩,⟨Z1712,Z6745,Z1712,Z1712⟩,(R u53 Z2725 53),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R Z4936 u127 127),Z882,Z882⟩,⟨Z1802,(R Z6861 u52 52),Z1802,Z1802⟩,(R u53 Z2754 53)⟩,⟨⟨(R u65 Z214 65),(R Z4298 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1108,(R (R Z5311 u124 124) u127 127),Z1108,Z1108⟩,⟨Z2033,Z7108,Z2033,Z2033⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z461 u14 14),(R (R Z4734 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1311,Z5753,Z1311,Z1311⟩,⟨Z2239,Z7423,Z2239,Z2239⟩,Z3465⟩,⟨⟨Z705,(R (R Z4816 u14 14) u78 78),Z705,Z705⟩,⟨(R u96 Z1527 96),Z6358,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4011 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z935,(R Z5008 u120 120),Z935,Z935⟩,⟨(R u68 Z1851 68),Z6911,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2817 53)⟩,⟨⟨Z302,(R (R Z4362 u91 91) u126 126),Z302,Z302⟩,⟨Z1138,(R (R (R Z5452 u91 91) u102 102) u126 126),Z1138,Z1138⟩,⟨(R u121 Z2119 121),Z7191,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z526,(R (R Z4754 u14 14) u78 78),Z526,Z526⟩,⟨Z1347,Z5970,Z1347,Z1347⟩,⟨Z2295,Z7503,Z2295,Z2295⟩,Z3539⟩,⟨⟨Z721,(R (R (R (R Z4846 u14 14) u78 78) u102 102) u124 124),Z721,Z721⟩,⟨(R u96 Z1581 96),(R Z6486 u52 52),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2602,Z3803⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4043 u14 14) u78 78) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z984 4),(R Z5071 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),Z6939,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z341 4),(R (R Z4502 u102 102) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1179,Z5534,Z1179,Z1179⟩,⟨Z2176,Z7239,Z2176,Z2176⟩,Z3331⟩,⟨⟨(R u4 Z566 4),(R (R Z4776 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1420 u32 32),Z6114,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2401,Z7647,Z2401,Z2401⟩,Z3594⟩,⟨⟨Z742,(R (R (R Z4866 u14 14) u78 78) u126 126),Z742,Z742⟩,⟨(R u96 Z1649 96),(R Z6622 u52 52),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2661,Z3858⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4154,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1041 53),(R Z5214 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2004,(R Z6990 u52 52),Z2004,Z2004⟩,Z2946⟩,⟨⟨Z384,Z4626,Z384,Z384⟩,⟨Z1235,(R (R Z5661 u102 102) u126 126),Z1235,Z1235⟩,⟨Z2210,Z7298,Z2210,Z2210⟩,Z3384⟩,⟨⟨Z618,(R (R (R Z4797 u14 14) u78 78) u126 126),Z618,Z618⟩,⟨Z1476,Z6222,Z1476,Z1476⟩,⟨(R u112 Z2436 112),(R Z7810 u52 52),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3647⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R Z4891 u14 14) u78 78) u124 124),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1734,Z6755,Z1734,Z1734⟩,(R u53 Z2732 53),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3994 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z897,(R Z4958 u91 91),Z897,Z897⟩,⟨Z1813,Z6886,Z1813,Z1813⟩,(R u53 Z2758 53)⟩,⟨⟨Z228,(R Z4311 u127 127),Z228,Z228⟩,⟨Z1121,(R Z5380 u126 126),Z1121,Z1121⟩,⟨Z2046,Z7128,Z2046,Z2046⟩,(R u57 Z3011 57)⟩,⟨⟨Z476,(R (R (R Z4739 u14 14) u78 78) u102 102),Z476,Z476⟩,⟨Z1329,(R Z5781 u126 126),Z1329,Z1329⟩,⟨Z2245,Z7431,Z2245,Z2245⟩,Z3471⟩,⟨⟨Z709,(R (R Z4821 u14 14) u78 78),Z709,Z709⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z6394 u52 52),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,(R u121 (R u117 Z2544 117) 121),Z3756⟩⟩,⟨⟨⟨Z88,(R (R Z4017 u14 14) u78 78),Z88,Z88⟩,⟨Z942,Z5016,Z942,Z942⟩,⟨(R u68 Z1859 68),Z6917,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2821 53)⟩,⟨⟨Z317,Z4382,Z317,Z317⟩,⟨Z1155,(R Z5465 u91 91),Z1155,Z1155⟩,⟨(R u121 Z2126 121),Z7195,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z543 u91 91),(R (R Z4759 u14 14) u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1363,Z6006,Z1363,Z1363⟩,⟨Z2310,Z7568,Z2310,Z2310⟩,Z3547⟩,⟨⟨Z725,(R (R Z4850 u14 14) u78 78),Z725,Z725⟩,⟨(R (R Z1605 u91 91) u127 127),Z6506,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,Z2609,Z3826⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4047 u14 14) u78 78) u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1004 68),(R (R Z5136 u102 102) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,(R Z6944 u52 52),Z1937,Z1937⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z351 4),(R Z4542 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1186,(R Z5547 u120 120),Z1186,Z1186⟩,⟨(R Z2184 u110 110),Z7248,(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3351⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4782 u14 14) u78 78) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,Z6150,Z1447,Z1447⟩,⟨Z2415,Z7655,Z2415,Z2415⟩,Z3602⟩,⟨⟨Z746,(R (R (R Z4872 u14 14) u78 78) u120 120),Z746,Z746⟩,⟨(R u96 Z1653 96),(R Z6666 u52 52),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2696,Z3862⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4182 u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),(R Z5234 u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2010,Z7013,Z2010,Z2010⟩,(R u57 Z2950 57)⟩,⟨⟨(R u1 Z398 1),(R Z4678 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),(R Z5672 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2221,Z7317,Z2221,Z2221⟩,Z3413⟩,⟨⟨Z637,(R (R (R Z4802 u14 14) u78 78) u91 91),Z637,Z637⟩,⟨Z1495,Z6254,Z1495,Z1495⟩,Z2445,Z3686⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R (R Z4896 u14 14) u78 78) u126 126),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R Z1760 u102 102),Z6780,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u117 Z2738 117),(R (R Z3894 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23480 ok23480)
