import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s25557 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 1035920284480454790) (lf 1135039059036340268) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 7010555459613533536270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908905) (lf 7674737350748855124028) (lf 1908905) (lf 1908905))) (node (node (lf 1646761) (lf 139648581034110) (lf 1646761) (lf 1646761)) (node (lf 1450033) (lf 139654889193526) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 7674539171474529533974) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507057856721)) (node (node (lf 10403111059) (lf 927853682484691020) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 138554572144726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974708232082422267924) (lf 828752495148040224) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1148555360443678942)) (node (node (lf 12684845205) (lf 139648580960302) (lf 12684845205) (lf 12684845205)) (node (lf 34638576148527) (lf 7231799293808627335180) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980353229) (lf 7305703377987562766374) (lf 16980353229) (lf 16980353229)) (lf 3457325))) (node (node (node (lf 1597575) (lf 3359083) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 138552155930670) (lf 12416524455) (lf 12416524455)) (node (lf 7047094345) (lf 7969669061156398088212) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 8560181070686570725444) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 8926183470) (lf 1155085) (lf 1155085)) (node (lf 132504104607913) (lf 918839882871832640) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609573945487) (lf 8191102048734865047574) (lf 122609573945487) (lf 122609573945487)) (lf 974899)) (node (node (lf 10256632912558071889926) (lf 1035944469373550597) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 864792845361676440) (lf 846761398985261082) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 48934106488855) (lf 936845484885409824) (lf 48934106488855) (lf 48934106488855)) (lf 3383707)) (node (node (lf 122606218076311) (lf 1144016570537721914) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738356228129) (lf 7231916387398939181068) (lf 35738356228129) (lf 35738356228129)) (node (lf 14967087321) (lf 8191183127821809025072) (lf 14967087321) (lf 14967087321)) (lf 3522871))) (node (node (node (lf 122887) (lf 3473779) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 8043618184630142189620) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 6494001592850987663380) (lf 13758980291) (lf 13758980291)) (node (lf 1941709) (lf 8560289170271767347292) (lf 1941709) (lf 1941709))) (node (node (lf 113810124972175) (lf 131948911968263) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550824083) (lf 1144052856703139904) (lf 12550824083) (lf 12550824083)) (node (lf 12396716465226540187664) (lf 8117450180428713984022) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8523800631)) (node (node (lf 5972959257) (lf 138553900974085) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029082) (lf 999895880944042032) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777817) (lf 936853181466918944) (lf 1777817) (lf 1777817)) (lf 3178773)) (node (node (lf 158333969637392) (lf 981897979068366926) (lf 158333969637392) (lf 158333969637392)) (node (lf 106115691421873) (lf 8117450174931155845132) (lf 106115691421873) (lf 106115691421873)) (node (lf 15839592644) (lf 7674737344151785357360) (lf 15839592644) (lf 15839592644)) (lf 3162439))) (node (node (node (lf 598033) (lf 16912539653) (lf 598033) (lf 598033)) (node (lf 103915728511117) (lf 927847081589604406) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947140) (lf 8117423157731438084116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16175194343)) (node (node (lf 5436219409) (lf 138550948454458) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 1135033563759820878) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 7010555466210603302938) (lf 5839167571) (lf 5839167571)) (lf 1007707)) (node (node (lf 12550660251) (lf 927836091842150444) (lf 12550660251) (lf 12550660251)) (node (lf 106115557138605) (lf 999920070199853148) (lf 106115557138605) (lf 106115557138605)) (node (lf 51133398294605) (lf 1044953867785797664) (lf 51133398294605) (lf 51133398294605)) (lf 3277089)) (node (node (lf 99517145063587) (lf 139654889455742) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161633475) (lf 8117243010447808053262) (lf 14161633475) (lf 14161633475)) (node (lf 1108013067185733798) (lf 7674701319752812838968) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3375445)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 105557411676206) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 7674692289463813898254) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909411) (lf 8191345264005464424508) (lf 909411) (lf 909411))) (node (node (lf 1812045835) (lf 918828887084204039) (lf 1812045835) (lf 1812045835)) (node (lf 62126769446959) (lf 8043708259921224646714) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232238784583) (lf 828744798566613014) (lf 52232238784583) (lf 52232238784583)) (lf 1085498367919587504)) (node (node (lf 14161240211) (lf 138552156397644) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558581) (lf 1135039062123348058) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510330785989) (lf 1044925280483049504) (lf 121510330785989) (lf 121510330785989)) (lf 9408965512754617893054)) (node (node (lf 14832607387) (lf 1144013272002838580) (lf 14832607387) (lf 14832607387)) (node (lf 106115691405471) (lf 8559964867118130970636) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364451407) (lf 7305766428382346068006) (lf 69825364451407) (lf 69825364451407)) (lf 3408175))) (node (node (node (lf 1335443) (lf 3506539) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 981901273039798318) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 6789095454835348815892) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 8117540277710028996676) (lf 2056395) (lf 2056395))) (node (node (lf 9887797121270329483268) (lf 131950455947310) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1080961228892078224) (lf 8043708263219759530048) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609439662223) (lf 8117360108436166410262) (lf 122609439662223) (lf 122609439662223)) (lf 111830139851395718072385586)) (node (node (lf 83573018345606) (lf 119855827861590) (lf 83573018345606) (lf 83573018345606)) (node (lf 94905178124558541550665754) (lf 103360737280032) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215052822) (lf 846777889042399264) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3260681)) (node (node (lf 105014031999119) (lf 105563720171584) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592289) (lf 8191147079233580695564) (lf 4362592289) (lf 4362592289)) (node (lf 122060556402896) (lf 7674692308155511570480) (lf 122060556402896) (lf 122060556402896)) (lf 3391803))) (node (node (node (lf 1171591) (lf 3187075) (lf 1171591) (lf 1171591)) (node (lf 33538124898317) (lf 1135019268363616308) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698537163) (lf 7010555462912068419604) (lf 14698537163) (lf 14698537163)) (lf 15906480301)) (node (node (lf 927828394321764486) (lf 16912539702) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 33538930286629) (lf 1080976068271849548) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027448521) (lf 8191246163922941165590) (lf 14027448521) (lf 14027448521)) (lf 2089207)) (node (node (lf 14563877015) (lf 138554572316784) (lf 14563877015) (lf 14563877015)) (node (lf 1548349) (lf 882808887701962812) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961242) (lf 891820483057057824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326229)) (node (node (lf 11208532131) (lf 981901277603250260) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305118384) (lf 8117504218126684389388) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15839297700) (lf 8191291214212866113584) (lf 15839297700) (lf 15839297700)) (lf 3375437))) (node (node (node (lf 1187975) (lf 105563720572992) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 138551350526006) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939107644646129676) (lf 8117450179329202356244) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16040911055)) (node (node (lf 11879456909) (lf 954868683179196480) (lf 11879456909) (lf 11879456909)) (node (lf 103915996881045) (lf 138552692883540) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916739) (lf 7674674281662374150170) (lf 14295916739) (lf 14295916739)) (lf 2056411)) (node (node (lf 12550627467) (lf 138550009118764) (lf 12550627467) (lf 12550627467)) (node (lf 12685058221) (lf 7674485122781442850828) (lf 12685058221) (lf 12685058221)) (node (lf 1810651) (lf 8191102056431446442020) (lf 1810651) (lf 1810651)) (lf 3195173)) (node (node (lf 11611218085) (lf 1144008871808253996) (lf 11611218085) (lf 11611218085)) (node (lf 11953832472922519257092) (lf 828740400520101902) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13282160193960348811304) (lf 7674728341350577111096) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3490133)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1080966172666970158) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 7674728318260832927758) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 8191291221909447508030) (lf 811083) (lf 811083))) (node (node (lf 11476770955) (lf 138550008184837) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446929) (lf 1135023666812846138) (lf 62126769446929) (lf 62126769446929)) (node (lf 100949364644900102929465414) (lf 990874387567869974) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1085497268139327664)) (node (node (lf 10182981059645284720644) (lf 981897977524863054) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11511056563710617518104) (lf 1144052859253276774) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 121510330671253) (lf 990883183660941344) (lf 121510330671253) (lf 121510330671253)) (lf 3162371)) (node (node (lf 14832607373) (lf 113260301500470) (lf 14832607373) (lf 14832607373)) (node (lf 105565935583390) (lf 882782497342226444) (lf 105565935583390) (lf 105565935583390)) (node (lf 14967070879) (lf 7674737338654227218470) (lf 14967070879) (lf 14967070879)) (lf 3309873))) (node (node (node (lf 106501) (lf 3408241) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 138553095569454) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 828743699054985236) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 8560226107782356140102) (lf 7584194637) (lf 7584194637))) (node (node (lf 11611021453) (lf 139647037456430) (lf 11611021453) (lf 11611021453)) (node (lf 1466419) (lf 1135023667215499328) (lf 1466419) (lf 1466419)) (node (lf 8781587041621250719886) (lf 7674674279463350894614) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2056403)) (node (node (lf 1677910037) (lf 16912523350) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559987) (lf 846766896543399972) (lf 105016045559987) (lf 105016045559987)) (node (lf 1549287205854937112) (lf 990893079265738784) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3244301)) (node (node (lf 855771350710796430) (lf 1144019869072605248) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738221944865) (lf 8117396131735627300876) (lf 35738221944865) (lf 35738221944865)) (node (lf 14899937488) (lf 7674701315354766327856) (lf 14899937488) (lf 14899937488)) (lf 3522875))) (node (node (node (lf 139271) (lf 3383707) (lf 139271) (lf 139271)) (node (lf 90673421184014633310388236) (lf 1135026964945125428) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8043708269824413548682) (lf 8117360107336654782484) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7584211023)) (node (node (lf 2214731791) (lf 927843786880041018) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337380) (lf 9371927886321861476428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178595473) (lf 8117540252421261557782) (lf 132505178595473) (lf 132505178595473)) (lf 16577667257)) (node (node (lf 972878684850667668) (lf 1144046255808168048) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35738221977645) (lf 972880880249536572) (lf 35738221977645) (lf 35738221977645)) (node (lf 122610379350171) (lf 972886377069330464) (lf 122610379350171) (lf 122610379350171)) (lf 3277079)) (node (node (lf 12013887651) (lf 16912728150) (lf 12013887651) (lf 12013887651)) (node (lf 106115490054320) (lf 5534689832924518449166) (lf 106115490054320) (lf 106115490054320)) (node (lf 108203214782563847118798886) (lf 8560280138883256778800) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490125))) (node (node (node (lf 1187973) (lf 119857371734106) (lf 1187973) (lf 1187973)) (node (lf 34637904994343) (lf 981901273039798326) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301381) (lf 8560226080294565445652) (lf 121510062301381) (lf 121510062301381)) (lf 7584194609)) (node (node (lf 1204243) (lf 1080969472611582016) (lf 1204243) (lf 1204243)) (node (lf 846776247694688404) (lf 9371927890719907987540) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 981901281160872082) (lf 7674728324857902694426) (lf 981901281160872082) (lf 981901281160872082)) (lf 139104999932092)) (node (node (lf 120407194820755) (lf 105563719991342) (lf 120407194820755) (lf 120407194820755)) (node (lf 9298023808194401697964) (lf 6493920523659648335884) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 14832804045) (lf 8117396144929766834212) (lf 14832804045) (lf 14832804045)) (lf 3162407)) (node (node (lf 1368103) (lf 864785692227010604) (lf 1368103) (lf 1368103)) (node (lf 14295802051) (lf 990869989521358862) (lf 14295802051) (lf 14295802051)) (node (lf 16175145191) (lf 8117504242315940200504) (lf 16175145191) (lf 16175145191)) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 927847081589604398) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 8560226076996030562318) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 8560289153779092930622) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624270987) (lf 102263641554990) (lf 13624270987) (lf 13624270987)) (node (lf 132503030833321) (lf 1135033562417643578) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858300559) (lf 8191093041535610290198) (lf 114912858300559) (lf 114912858300559)) (lf 958515)) (node (node (lf 14295441557) (lf 138552290164741) (lf 14295441557) (lf 14295441557)) (node (lf 12416622761) (lf 846754801915494414) (lf 12416622761) (lf 12416622761)) (node (lf 990909030104334484) (lf 846773490995822624) (lf 990909030104334484) (lf 990909030104334484)) (lf 3293443)) (node (node (lf 120958896783500) (lf 864793393640243258) (lf 120958896783500) (lf 120958896783500)) (node (lf 139650863194270) (lf 990868890009731084) (lf 139650863194270) (lf 139650863194270)) (node (lf 122610245034143) (lf 7231952435987167510576) (lf 122610245034143) (lf 122610245034143)) (lf 3359031))) (node (node (node (lf 1155205) (lf 3539313) (lf 1155205) (lf 1155205)) (node (lf 11611234467) (lf 138554572144686) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 990873288056242196) (lf 5302231115) (lf 5302231115)) (node (lf 16980517101) (lf 8560289158177139441734) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171471) (lf 138550545784884) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 1135026965750431808) (lf 12550840499) (lf 12550840499)) (node (lf 1712209) (lf 7674701301061115166742) (lf 1712209) (lf 1712209)) (lf 7852433461)) (node (node (lf 2214797333) (lf 138553095569413) (lf 2214797333) (lf 2214797333)) (node (lf 105015911276699) (lf 846773493613166640) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777877) (lf 891816085010481184) (lf 1777877) (lf 1777877)) (lf 3211535)) (node (node (lf 999903581552427150) (lf 138552156602444) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362543153) (lf 8117423153333391573004) (lf 4362543153) (lf 4362543153)) (node (lf 811043) (lf 7305793455477668479024) (lf 811043) (lf 811043)) (lf 3195205))) (node (node (node (lf 335877) (lf 3506559) (lf 335877) (lf 335877)) (node (lf 95119232770189) (lf 864793387331960886) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132727140421) (lf 7674674278363839266836) (lf 51132727140421) (lf 51132727140421)) (lf 7449927727)) (node (node (lf 3288473613) (lf 1080966172666970119) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 8043735292514105196622) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948553) (lf 792718200034033690) (lf 16174948553) (lf 16174948553)) (lf 16510550200)) (node (node (lf 1270046982567772170) (lf 139654889267326) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 103916399665325) (lf 1130531062436134972) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224371956933029609626) (lf 990906273405468704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277083)) (node (node (lf 10773096719422698307588) (lf 138553901432934) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13624713411) (lf 8559955861018387841038) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 7674692312553558081592) (lf 131407143297191) (lf 131407143297191)) (lf 3211601))) (node (node (node (lf 1384593) (lf 16912728069) (lf 1384593) (lf 1384593)) (node (lf 34637770711055) (lf 16912138294) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 8560280123490093989908) (lf 130305886822541) (lf 130305886822541)) (lf 7583965233)) (node (node (lf 10134659219) (lf 138551351091264) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930775) (lf 1144052858045317204) (lf 34638441930775) (lf 34638441930775)) (node (lf 48933972254741) (lf 8560226083593100328986) (lf 48933972254741) (lf 48933972254741)) (lf 8523604031)) (node (node (lf 120409073868947) (lf 119857371365422) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956091) (lf 8191020978444014092300) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810637) (lf 7674737337554715590692) (lf 1810637) (lf 1810637)) (lf 3309863)) (node (node (lf 88859811084653856798556166) (lf 1135023665873322028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 6494001589552452780046) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257865) (lf 8560289150480558047288) (lf 15638257865) (lf 15638257865)) (lf 3227993))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (node (lf 126455112851590) (lf 1144052855360962604) (lf 126455112851590) (lf 126455112851590)) (node (lf 98531217785703672605851654) (lf 7674638246268285353998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175145161) (lf 8117504244514963456060) (lf 16175145161) (lf 16175145161))) (node (node (lf 7379454317793767374980) (lf 94566925844524) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 35737416622125) (lf 1135012671696404538) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854107422429315212) (lf 8117261029244364079126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507057660081)) (node (node (lf 12013723795) (lf 1035940071326973957) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1144046255204073558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726246480931749908) (lf 846766893925957664) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1148555360443678910)) (node (node (lf 14832328853) (lf 98966650142772) (lf 14832328853) (lf 14832328853)) (node (lf 69823216705591) (lf 7674521151578461880332) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 7674638259462424887334) (lf 1826911) (lf 1826911)) (lf 3506477))) (node (node (node (lf 1204363) (lf 3391851) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 1035941170838618158) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 8117243013746342936596) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 8117504248913009967172) (lf 2056431) (lf 2056431))) (node (node (lf 9887652990688889487364) (lf 126452763508782) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132504104607889) (lf 8855355995265201438784) (lf 132504104607889) (lf 132504104607889)) (node (lf 131405666967695) (lf 6789194535126662774806) (lf 131405666967695) (lf 131405666967695)) (lf 811091)) (node (node (lf 10256777027746147745798) (lf 138552692867077) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1531963) (lf 990876587061379098) (lf 1531963) (lf 1531963)) (node (lf 52232641372183) (lf 990888681219162144) (lf 52232641372183) (lf 52232641372183)) (lf 3178761)) (node (node (lf 105014032031887) (lf 918839887703670848) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592313) (lf 7305703363693911605260) (lf 4362592313) (lf 4362592313)) (node (lf 14967087313) (lf 8560118009296671146032) (lf 14967087313) (lf 14967087313)) (lf 3227961))) (node (node (node (lf 188423) (lf 3539315) (lf 188423) (lf 188423)) (node (lf 837764100167843978) (lf 1135009372758818868) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698520779) (lf 8560036929110215540756) (lf 14698520779) (lf 14698520779)) (lf 1941677)) (node (node (lf 711647915559436422) (lf 131950455947318) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 837768498751226002) (lf 1135020369485873228) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12396716465226405969936) (lf 8191237156723686408214) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 7986798679)) (node (node (lf 5973155865) (lf 138553901228134) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150619963546) (lf 846777891659677752) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794139) (lf 990896377800671264) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 1297071879269580816) (lf 1035941174596911182) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 106115691389105) (lf 7674737324360576057356) (lf 106115691389105) (lf 106115691389105)) (node (lf 15839592612) (lf 8117459201921619902512) (lf 15839592612) (lf 15839592612)) (lf 3227975))) (node (node (node (lf 598041) (lf 10604306478) (lf 598041) (lf 598041)) (node (lf 6936768500368374268044) (lf 105558888153142) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344237589254090412032012) (lf 8191210134026410508308) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17114734831)) (node (node (lf 9731956877) (lf 1144016568994218042) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447589) (lf 1135039061318041678) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107603027) (lf 7674638252865355120666) (lf 6107603027) (lf 6107603027)) (lf 1007675)) (node (node (lf 14698143899) (lf 94568603893804) (lf 14698143899) (lf 14698143899)) (node (lf 12953559221) (lf 5460875833932270125068) (lf 12953559221) (lf 12953559221)) (node (lf 14832853205) (lf 999920069864292384) (lf 14832853205) (lf 14832853205)) (lf 3293473)) (node (node (lf 11342749859) (lf 138550008201260) (lf 11342749859) (lf 11342749859)) (node (lf 945866985711370435) (lf 8191029986742780477454) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1108016365720617126) (lf 8117423177522647384120) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391829)))) (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 16911876142) (lf 3288670247) (lf 3288670247)) (node (lf 1035937878814244998) (lf 8117423154432903200782) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1007727) (lf 8191237178713918963774) (lf 1007727) (lf 1007727))) (node (node (lf 1812062219) (lf 981879285827190828) (lf 1812062219) (lf 1812062219)) (node (lf 62126769446957) (lf 8855364999165921312826) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535523106831) (lf 891795194289324054) (lf 44535523106831) (lf 44535523106831)) (lf 8892402629997261095088)) (node (node (lf 1220629) (lf 138552156414028) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 1144052858447970394) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510599237829) (lf 792724797103849504) (lf 121510599237829) (lf 121510599237829)) (lf 8523751489)) (node (node (lf 12684796045) (lf 102265185058870) (lf 12684796045) (lf 12684796045)) (node (lf 140200686117051) (lf 792710503452639244) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825364418639) (lf 7674701309857208188966) (lf 69825364418639) (lf 69825364418639)) (lf 3440943))) (node (node (node (lf 1597587) (lf 3539307) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 138552692867118) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 8559982885914686996500) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 8191345268403510935620) (lf 1663147) (lf 1663147))) (node (node (lf 11610988683) (lf 16911810565) (lf 11610988683) (lf 11610988683)) (node (lf 1080969475564863632) (lf 1135020368680566848) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 131405532684431) (lf 8191147084731138834454) (lf 131405532684431) (lf 131405532684431)) (lf 2056439)) (node (node (lf 86871620378758) (lf 131948912230407) (lf 86871620378758) (lf 86871620378758)) (node (lf 94905178124558541550600218) (lf 120952923586592) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 855785088431357984) (lf 1777753) (lf 1777753)) (lf 3293449)) (node (node (lf 122606218043535) (lf 981890282486972480) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222010417) (lf 8560081960708442816524) (lf 35738222010417) (lf 35738222010417)) (node (lf 122060556402896) (lf 8117414165925346115632) (lf 122060556402896) (lf 122060556402896)) (lf 3440955))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 1135020367875260468) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 7231916391796985692180) (lf 13893197963) (lf 13893197963)) (lf 1957999)) (node (node (lf 927828394254614662) (lf 139647037456438) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 33538930286613) (lf 138552156012620) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178595529) (lf 8117504223624242528278) (lf 132505178595529) (lf 132505178595529)) (lf 2023655)) (node (node (lf 12416393365) (lf 138554572333168) (lf 12416393365) (lf 12416393365)) (node (lf 35738222026805) (lf 891816086956720188) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584825608357357895706) (lf 936856480001851424) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162391)) (node (node (lf 11476967587) (lf 138552693473364) (lf 11476967587) (lf 11476967587)) (node (lf 106115624304824) (lf 8560226075896518934540) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 8560226095687728234544) (lf 1892455) (lf 1892455)) (lf 3391821))) (node (node (node (lf 1253511) (lf 112160790339660) (lf 1253511) (lf 1253511)) (node (lf 8707709974640019669132) (lf 1144019866924613686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 7674737328758622568468) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17114718415)) (node (node (lf 14026940557) (lf 105562176667712) (lf 14026940557) (lf 14026940557)) (node (lf 846777897163571364) (lf 8486484175180238897236) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14295916691) (lf 8117423161029972967450) (lf 14295916691) (lf 14295916691)) (lf 2056379)) (node (node (lf 14698111115) (lf 98966650126382) (lf 14698111115) (lf 14698111115)) (node (lf 139100905971885) (lf 8117206980551277395980) (lf 139100905971885) (lf 139100905971885)) (node (lf 14832853205) (lf 6789194542823244169252) (lf 14832853205) (lf 14832853205)) (lf 3227941)) (node (node (lf 12148088997) (lf 1135009372221947948) (lf 12148088997) (lf 12148088997)) (node (lf 11953868501719538221060) (lf 846754799298019342) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1621353597059530792) (lf 8117450199120411656248) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 138550947823662) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 8117450176030667472910) (lf 5436416071) (lf 5436416071)) (node (lf 811051) (lf 8117540274411494113342) (lf 811051) (lf 811051))) (node (node (lf 13624254603) (lf 138550008913964) (lf 13624254603) (lf 13624254603)) (node (lf 91880723694654925561987088) (lf 1080966172667199546) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100949364644900102929465358) (lf 999881586956828694) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 974965)) (node (node (lf 12147925139) (lf 1035941173053407310) (lf 12147925139) (lf 12147925139)) (node (lf 11511056563710483300376) (lf 1144052859924365424) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 990910679573217476) (lf 999890383049900064) (lf 990910679573217476) (lf 990910679573217476)) (lf 3195139)) (node (node (lf 103364428988556) (lf 131951999451190) (lf 103364428988556) (lf 103364428988556)) (node (lf 139650863194298) (lf 891789696731185164) (lf 139650863194298) (lf 139650863194298)) (node (lf 17114587343) (lf 8117504232420335550502) (lf 17114587343) (lf 17114587343)) (lf 3424565))) (node (node (node (lf 172037) (lf 3441009) (lf 172037) (lf 172037)) (node (lf 3154485291) (lf 1080990361923141678) (lf 3154485291) (lf 3154485291)) (node (lf 14564335817) (lf 846758097832902676) (lf 14564335817) (lf 14564335817)) (node (lf 7584194605) (lf 8117540278809540624454) (lf 7584194605) (lf 7584194605))) (node (node (lf 13758505101) (lf 981883683873701940) (lf 13758505101) (lf 13758505101)) (node (lf 3691421747) (lf 981890277923536960) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092566125297806) (lf 8117396137233185439766) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2056371)) (node (node (lf 2214797335) (lf 16912138247) (lf 2214797335) (lf 2214797335)) (node (lf 105016045559979) (lf 846767996055027750) (lf 105016045559979) (lf 105016045559979)) (node (lf 1549287205854838808) (lf 999900278654697504) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3260685)) (node (node (lf 999886538786652302) (lf 954875281792467020) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575921) (lf 8191183108030599725068) (lf 4362575921) (lf 4362575921)) (node (lf 14765719760) (lf 8117423173124600873008) (lf 14765719760) (lf 14765719760)) (lf 3350935))) (node (node (node (lf 204807) (lf 3408255) (lf 204807) (lf 204807)) (node (lf 90673421238059478307651596) (lf 1135033562014990388) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 8191147083631627206676) (lf 1679437) (lf 1679437)) (lf 7584210991)) (node (node (lf 3288473615) (lf 954865384644313146) (lf 3288473615) (lf 3288473615)) (node (lf 93091568007182266614972436) (lf 1135033563625603148) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14027432137) (lf 8191345243114743496726) (lf 14027432137) (lf 14027432137)) (lf 15638143161)) (node (node (lf 1269787) (lf 139654889193477) (lf 1269787) (lf 1269787)) (node (lf 106115557187765) (lf 990895278759051324) (lf 106115557187765) (lf 106115557187765)) (node (lf 122610245066907) (lf 990900775847247904) (lf 122610245066907) (lf 122610245066907)) (lf 3293463)) (node (node (lf 801734203301724323) (lf 139648580960342) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1597507) (lf 6493920524759159963662) (lf 1597507) (lf 1597507)) (node (lf 108203214782563297027211302) (lf 8560289146082511536176) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408207))) (node (node (node (lf 1384581) (lf 126454441500774) (lf 1384581) (lf 1384581)) (node (lf 26941189316623) (lf 138552692867126) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 8117540251321749930004) (lf 114912724033677) (lf 114912724033677)) (lf 7584161873)) (node (node (lf 1543675923) (lf 1080969471201902599) (lf 1543675923) (lf 1543675923)) (node (lf 846777897163456660) (lf 1135033564162474068) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1744981) (lf 8191237158922709663770) (lf 1744981) (lf 1744981)) (lf 1139548160517701820)) (node (node (lf 102815008776331) (lf 112160789856302) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564735) (lf 7231790286609372577804) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 7674701308757696561188) (lf 16980353237) (lf 16980353237)) (lf 3211559)) (node (node (lf 30239724216359) (lf 1135012670756880428) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758963909) (lf 999877188910317582) (lf 13758963909) (lf 13758963909)) (node (lf 1908967) (lf 8191291218610912624696) (lf 1908967) (lf 1908967)) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3260777) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 138551350525998) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 8191345238716696985614) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 7674737355146901635140) (lf 1958125) (lf 1958125))) (node (node (lf 11476885643) (lf 105562042269742) (lf 11476885643) (lf 11476885643)) (node (lf 106114751766673) (lf 1135039059975864378) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609573945543) (lf 8560027923010472411158) (lf 122609573945543) (lf 122609573945543)) (lf 1007735)) (node (node (lf 14295670933) (lf 138552290615374) (lf 14295670933) (lf 14295670933)) (node (lf 12416622745) (lf 846758100450377748) (lf 12416622745) (lf 12416622745)) (node (lf 990910679573102740) (lf 855780690384781344) (lf 990910679573102740) (lf 990910679573102740)) (lf 3416479)) (node (node (lf 120958896734348) (lf 918836589168787514) (lf 120958896734348) (lf 120958896734348)) (node (lf 139650796044446) (lf 1044912086343483404) (lf 139650796044446) (lf 139650796044446)) (node (lf 140202699612319) (lf 7305739412282139934768) (lf 140202699612319) (lf 140202699612319)) (lf 3408183))) (node (node (node (lf 1220741) (lf 3359091) (lf 1220741) (lf 1220741)) (node (lf 12550774955) (lf 139654889193518) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 1044916484389994516) (lf 6107537483) (lf 6107537483)) (node (lf 16175177933) (lf 8560280156475442823248) (lf 16175177933) (lf 16175177933))) (node (node (lf 9961448974183116652550) (lf 138550545801268) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170915) (lf 9371927879724791709760) (lf 12148170915) (lf 12148170915)) (node (lf 62127843434573) (lf 8117423158830949711894) (lf 62127843434573) (lf 62127843434573)) (lf 2023543)) (node (node (lf 3825410069) (lf 138553095921754) (lf 3825410069) (lf 3825410069)) (node (lf 105015911211163) (lf 855780692867924016) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 936852081955274784) (lf 14564368537) (lf 14564368537)) (lf 3244303)) (node (node (lf 1297071879269580816) (lf 1144026466142371916) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 4362543137) (lf 8191210129628363997196) (lf 4362543137) (lf 4362543137)) (node (lf 15906709701) (lf 7674728336952530599984) (lf 15906709701) (lf 15906709701)) (lf 3227973))) (node (node (node (lf 598021) (lf 3539327) (lf 598021) (lf 598021)) (node (lf 103915728511141) (lf 981886979388424246) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 8191183112428646236180) (lf 44535388872717) (lf 44535388872717)) (lf 8523735119)) (node (node (lf 5435957261) (lf 1080966174210916410) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740181) (lf 1135023668155023438) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948497) (lf 936833390257373210) (lf 16174948497) (lf 16174948497)) (lf 135255501242552)) (node (node (lf 1270064574753816586) (lf 94568603566124) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12685107381) (lf 990896378270679102) (lf 12685107381) (lf 12685107381)) (node (lf 9224362949183415074970) (lf 999913472794427424) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178785)) (node (node (lf 10773132748219717271556) (lf 1144040759793533030) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14161584323) (lf 675618011578810382) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 8117414170323392626744) (lf 135805189808295) (lf 135805189808295)) (lf 3244369))) (node (node (node (lf 1646737) (lf 16912728197) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 138553095569462) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132676) (lf 8560289130689348747284) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 111225344864161882050265136)) (node (node (lf 10403094675) (lf 138551350525959) (lf 10403094675) (lf 10403094675)) (node (lf 31339772698647) (lf 138553095569494) (lf 31339772698647) (lf 31339772698647)) (node (lf 51132995510293) (lf 8191345245313766752282) (lf 51132995510293) (lf 51132995510293)) (lf 115457101795695841518534718)) (node (node (lf 120409073868939) (lf 126454441230382) (lf 120409073868939) (lf 120409073868939)) (node (lf 35738356211759) (lf 8559955859918876213260) (lf 35738356211759) (lf 35738356211759)) (node (lf 2072797) (lf 8117504231320823922724) (lf 2072797) (lf 2072797)) (lf 3326247)) (node (node (lf 88859811120682653817520134) (lf 138550008528940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 7010510423617259749390) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 8191210156016643063868) (lf 15638257833) (lf 15638257833)) (lf 3277145))))) (node (node (node (node (node (lf 90119) (lf 3440987) (lf 90119) (lf 90119)) (node (lf 126455045701766) (lf 138550545121326) (lf 126455045701766) (lf 126455045701766)) (node (lf 98531217821732469624815622) (lf 8117360104038119899150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145129) (lf 8191291220809935880252) (lf 16175145129) (lf 16175145129))) (node (node (lf 1138699) (lf 94567060062252) (lf 1138699) (lf 1138699)) (node (lf 62125695688749) (lf 9371810782835944980538) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898083468) (lf 738672804677025814) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132506789224625)) (node (node (lf 14161207443) (lf 1080976068271767559) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 139654889193558) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400518164) (lf 972867685371379744) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1148555360443547838)) (node (node (lf 12684845197) (lf 1080962877219536948) (lf 12684845197) (lf 12684845197)) (node (lf 69823216705583) (lf 8117243009348296425484) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909938767) (lf 8117360117232259432486) (lf 52232909938767) (lf 52232909938767)) (lf 3522861))) (node (node (node (lf 1335435) (lf 3441003) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 138552290164782) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 8559964871516177481748) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 8191291225207982391364) (lf 1958091) (lf 1958091))) (node (node (lf 9887797105876965343236) (lf 131950321729582) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 864788446778294416) (lf 1135019269168922688) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 113813078204559) (lf 6936768487716607623190) (lf 113813078204559) (lf 113813078204559)) (lf 811059)) (node (node (lf 10256777044238889312262) (lf 138552693268564) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 32439015923739) (lf 96763667415072) (lf 32439015923739) (lf 32439015923739)) (node (lf 103367511432038939215151174) (lf 999895880608120864) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211529)) (node (node (lf 122606218076303) (lf 927847086958428224) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738356162593) (lf 7674638245168773726220) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967054545) (lf 7010609521500759752752) (lf 14967054545) (lf 14967054545)) (lf 3309881))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 7600923348458071916596) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 6789194534027151147028) (lf 13758980235) (lf 13758980235)) (lf 16980484301)) (node (node (lf 7600770206283894702214) (lf 16911876101) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1482805) (lf 1135023668020805708) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 7674737329858134196246) (lf 14027448525) (lf 14027448525)) (lf 7986798647)) (node (node (lf 10268893333) (lf 138553901244518) (lf 10268893333) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 855785090914435128) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 51133398212635) (lf 999903577189629984) (lf 51133398212635) (lf 51133398212635)) (lf 3277077)) (node (node (lf 1297071879269580816) (lf 138552290820174) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 106115557171377) (lf 8117459182130410602508) (lf 106115557171377) (lf 106115557171377)) (node (lf 129757942939812) (lf 8560181059691454447664) (lf 129757942939812) (lf 129757942939812)) (lf 3260743))) (node (node (node (lf 598057) (lf 10604306486) (lf 598057) (lf 598057)) (node (lf 8707709976289488486564) (lf 981890277923356726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827885064449117683724) (lf 8560145015501272629268) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16175194319)) (node (node (lf 11879456911) (lf 918839886160166976) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447573) (lf 1144052857642664014) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107619411) (lf 8117360110635189665818) (lf 6107619411) (lf 6107619411)) (lf 2072827)) (node (node (lf 12550627475) (lf 981879287370694700) (lf 12550627475) (lf 12550627475)) (node (lf 12953559213) (lf 639588115048153100) (lf 12953559213) (lf 12953559213)) (node (lf 14832853197) (lf 1044956066809085984) (lf 14832853197) (lf 14832853197)) (lf 3326241)) (node (node (lf 11611185315) (lf 1135006073687015468) (lf 11611185315) (lf 11611185315)) (node (lf 1613893) (lf 738668406630514702) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 8191210153817619808312) (lf 1908841) (lf 1908841)) (lf 3424597)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 3825541159) (lf 139646432886830) (lf 3825541159) (lf 3825541159)) (node (lf 1035941177416278150) (lf 8191210130727875624974) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 909387) (lf 8117459209618201296958) (lf 909387) (lf 909387))) (node (node (lf 9597722763) (lf 1035922479140667397) (lf 9597722763) (lf 9597722763)) (node (lf 62125695672337) (lf 1135020368277913658) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232238784527) (lf 936831191234117654) (lf 52232238784527) (lf 52232238784527)) (lf 1085498367919390896)) (node (node (lf 10182836929063844724740) (lf 954876379760590926) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94298575369917379513745432) (lf 1135039062928654438) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 121510599237781) (lf 855775192826560544) (lf 121510599237781) (lf 121510599237781)) (lf 25770836032)) (node (node (lf 14832279693) (lf 105563719991350) (lf 14832279693) (lf 14832279693)) (node (lf 140200686117023) (lf 828739301008474124) (lf 140200686117023) (lf 140200686117023)) (node (lf 14967070927) (lf 8117423167627042734118) (lf 14967070927) (lf 14967070927)) (lf 3457327))) (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 1144030862041055278) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 738671705165398036) (lf 14027399365) (lf 14027399365)) (node (lf 1126030764565676202) (lf 8560280149878373056580) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 13758472331) (lf 16912523310) (lf 13758472331) (lf 13758472331)) (node (lf 1080969475564830864) (lf 9371873836529263165504) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8781650092566125297862) (lf 8560081966206000955414) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023635)) (node (node (lf 86871553228934) (lf 131950455947350) (lf 86871553228934) (lf 86871553228934)) (node (lf 94905178115550791936065562) (lf 127550328954912) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1549287205854937160) (lf 891813885987192864) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3326217)) (node (node (lf 122608365592727) (lf 1035933478015516736) (lf 122608365592727) (lf 122608365592727)) (node (lf 35738222010401) (lf 7231952416195958210572) (lf 35738222010401) (lf 35738222010401)) (node (lf 14899970264) (lf 8560136023695180660784) (lf 14899970264) (lf 14899970264)) (lf 3473723))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 33538124849165) (lf 1135023666410192948) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504387) (lf 7305703368091958116372) (lf 14698504387) (lf 14698504387)) (lf 7584211047)) (node (node (lf 1187857) (lf 864793392096739386) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 1144026463994560588) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948559) (lf 8191291199919214952470) (lf 16174948559) (lf 16174948559)) (lf 17114783975)) (node (node (lf 14563877013) (lf 1144046255673950320) (lf 14563877013) (lf 14563877013)) (node (lf 35738222026797) (lf 1130512370738184252) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584816600607743361050) (lf 990899676335603744) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211543)) (node (node (lf 12013838499) (lf 1144030864188883028) (lf 12013838499) (lf 12013838499)) (node (lf 106115624304816) (lf 8560262104693537964044) (lf 106115624304816) (lf 106115624304816)) (node (lf 57731273252903) (lf 8117540266714912718896) (lf 57731273252903) (lf 57731273252903)) (lf 3440973))) (node (node (node (lf 1384583) (lf 113260301967438) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488437388) (lf 138552155930678) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 8560181044298291658772) (lf 114912724082885) (lf 114912724082885)) (lf 1144046262788341966)) (node (node (lf 14027202705) (lf 981890280943468608) (lf 14027202705) (lf 14027202705)) (node (lf 846777897163571348) (lf 8855419056655101018196) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14698569923) (lf 8191210137324945391642) (lf 14698569923) (lf 14698569923)) (lf 139105000063196)) (node (node (lf 14698373275) (lf 10603642926) (lf 14698373275) (lf 14698373275)) (node (lf 16980091061) (lf 5534689831825006821388) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 6936768495413189017636) (lf 14832853197) (lf 14832853197)) (lf 3260709)) (node (node (lf 12148121765) (lf 7527136367765052981292) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289283) (lf 936826793187606542) (lf 117111747289283) (lf 117111747289283)) (node (lf 13282160193960348811304) (lf 7674737348549831868472) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 1144016568389681198) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 8191237152325639897102) (lf 5973286983) (lf 5973286983)) (node (lf 1007659) (lf 8191327250706466537534) (lf 1007659) (lf 1007659))) (node (node (lf 10403045515) (lf 138550008930348) (lf 10403045515) (lf 10403045515)) (node (lf 91882494649641645356941328) (lf 138550948053050) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 114912858300615) (lf 1044917583901622294) (lf 114912858300615) (lf 114912858300615)) (lf 958563)) (node (node (lf 14295408787) (lf 1080977169192976462) (lf 14295408787) (lf 14295408787)) (node (lf 106115288703145) (lf 138001326563388) (lf 106115288703145) (lf 106115288703145)) (node (lf 990910679573217428) (lf 1044926379994693664) (lf 990910679573217428) (lf 990910679573217428)) (lf 3227907)) (node (node (lf 120956615032972) (lf 16912728118) (lf 120956615032972) (lf 120956615032972)) (node (lf 1144019871287689374) (lf 936825693675978764) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 14966972575) (lf 6936804530807277813808) (lf 14966972575) (lf 14966972575)) (lf 3506485))) (node (node (node (lf 303109) (lf 3457393) (lf 303109) (lf 303109)) (node (lf 3959791659) (lf 138553900974126) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 936830091722489876) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 8191345269503022563398) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758734477) (lf 1035926877187244037) (lf 13758734477) (lf 13758734477)) (node (lf 3959857203) (lf 138551350706240) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125265038) (lf 8191183113528157863958) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1728691)) (node (node (lf 3825410071) (lf 16912539734) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559963) (lf 1130506871703568422) (lf 105016045559963) (lf 105016045559963)) (node (lf 1549287205720621080) (lf 1044936275599491104) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3293453)) (node (node (lf 999903581552459926) (lf 112160789938252) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575905) (lf 8117414146134136815628) (lf 4362575905) (lf 4362575905)) (node (lf 843875) (lf 8191210149419573297200) (lf 843875) (lf 843875)) (lf 3547567))) (node (node (node (lf 598023) (lf 3441023) (lf 598023) (lf 598023)) (node (lf 97318390292645) (lf 1135039059573211188) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 8560081965106489327636) (lf 44535388921869) (lf 44535388921869)) (lf 8523735143)) (node (node (lf 5435957263) (lf 102263641784378) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025196665124454420) (lf 1135039061183823948) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16174948557) (lf 8560280124589605617686) (lf 16174948557) (lf 16174948557)) (lf 16510681304)) (node (node (lf 50031738707987) (lf 139654889250942) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115557187757) (lf 999902478013808700) (lf 106115557187757) (lf 106115557187757)) (node (lf 9224371956933029675210) (lf 999907975236206624) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326231)) (node (node (lf 1351717) (lf 138553096126554) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 7969660050658608447502) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 7231970454783723536440) (lf 131407277777095) (lf 131407277777095)) (lf 3440975))) (node (node (node (lf 1646725) (lf 131951999623280) (lf 1646725) (lf 1646725)) (node (lf 34637904994319) (lf 1144030862041055286) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301325) (lf 8560262109091584475156) (lf 121510062301325) (lf 121510062301325)) (lf 7584161841)) (node (node (lf 1812111379) (lf 1080969472745799744) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796951) (lf 9371981933915436531796) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133264076869) (lf 7674737332057157451802) (lf 51133264076869) (lf 51133264076869)) (lf 1139548160517701820)) (node (node (lf 120407194820747) (lf 113260301500462) (lf 120407194820747) (lf 120407194820747)) (node (lf 35738356244535) (lf 7674512144379207122956) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810645) (lf 8117423166527531106340) (lf 1810645) (lf 1810645)) (lf 3227943)) (node (node (lf 56628540203047) (lf 1135019267826745388) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295834821) (lf 1044913185855111182) (lf 14295834821) (lf 14295834821)) (node (lf 16175145191) (lf 8191345261806441168952) (lf 16175145191) (lf 16175145191)) (lf 3178841)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 1144019866924613678) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 675621310113693716) (lf 7047028805) (lf 7047028805)) (node (lf 2056429) (lf 8117459212916736180292) (lf 2056429) (lf 2056429))) (node (node (lf 13624369291) (lf 105562176487470) (lf 13624369291) (lf 13624369291)) (node (lf 132504104607917) (lf 9372026955618059157562) (lf 132504104607917) (lf 132504104607917)) (node (lf 131405666967751) (lf 7305658333195195957270) (lf 131405666967751) (lf 131405666967751)) (lf 974947)) (node (node (lf 7822230218758660702340) (lf 138552290631758) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526441) (lf 846759199962005526) (lf 12953526441) (lf 12953526441)) (node (lf 52232775721031) (lf 882802288551657504) (lf 52232775721031) (lf 52232775721031)) (lf 3514795)) (node (node (lf 87421577519247) (lf 1080966175754420282) (lf 87421577519247) (lf 87421577519247)) (node (lf 1581121) (lf 7674584201973245181964) (lf 1581121) (lf 1581121)) (node (lf 140202699514015) (lf 7674674293757002055728) (lf 140202699514015) (lf 140202699514015)) (lf 3424567))) (node (node (node (lf 1351813) (lf 3391859) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 981883680853508148) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 6493992585651732906004) (lf 6107553867) (lf 6107553867)) (node (lf 16175177901) (lf 8560289163674697580624) (lf 16175177901) (lf 16175177901))) (node (node (lf 9961593089371192508422) (lf 102263641554998) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12148170899) (lf 1135033562820296768) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 8191210135125922136086) (lf 62127843418185) (lf 62127843418185)) (lf 8523800679)) (node (node (lf 5972893717) (lf 138553095938138) (lf 5972893717) (lf 5972893717)) (node (lf 102816351084699) (lf 1130517867491098672) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368585) (lf 990895278289027104) (lf 14564368585) (lf 14564368585)) (lf 3260687)) (node (node (lf 158331889188880) (lf 954876381304094798) (lf 158331889188880) (lf 158331889188880)) (node (lf 4362477601) (lf 7305793435686459179020) (lf 4362477601) (lf 4362477601)) (node (lf 15906709669) (lf 8117450194722365145136) (lf 15906709669) (lf 15906709669)) (lf 3293509))) (node (node (node (lf 204817) (lf 3309953) (lf 204817) (lf 204817)) (node (lf 97318390243469) (lf 138550947823670) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140365) (lf 8560117993903508357140) (lf 51132727140365) (lf 51132727140365)) (lf 8523735087)) (node (node (lf 3288604689) (lf 138550947823621) (lf 3288604689) (lf 3288604689)) (node (lf 103915996995749) (lf 138552290230350) (lf 103915996995749) (lf 103915996995749)) (node (lf 8855378520966094717072) (lf 1044919782924877850) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 15571026104)) (node (node (lf 10671579283) (lf 864785697058848812) (lf 10671579283) (lf 10671579283)) (node (lf 12685107373) (lf 1130525565012131902) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 1044949469739221024) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211553)) (node (node (lf 10773132750418740527108) (lf 138554572521584) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624729795) (lf 6124994650483552600078) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365787996358) (lf 8191201146618365050936) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3260753))) (node (node (node (lf 1384601) (lf 16912728199) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 138553900974134) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117504253868195217548) (lf 6493947550754970746902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507192074449)) (node (node (lf 12013707411) (lf 138551351107648) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508503) (lf 1144034160575987798) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327672045589) (lf 8560280126788628873242) (lf 64327672045589) (lf 64327672045589)) (lf 140204310257855)) (node (node (lf 8043618172539877081226) (lf 131951999451182) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823350956087) (lf 675616912067182604) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832804045) (lf 8560280132286187012132) (lf 14832804045) (lf 14832804045)) (lf 3391789)) (node (node (lf 92370185240710) (lf 1135026964408254508) (lf 92370185240710) (lf 92370185240710)) (node (lf 47834058006599) (lf 8117315068041846112270) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974505) (lf 7674728343549600366652) (lf 1974505) (lf 1974505)) (lf 3293529))))) (node (node (node (node (node (lf 155655) (lf 3473755) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 102258474139694) (lf 1384489) (lf 1384489)) (node (lf 927851487757353094) (lf 8560081961807954444302) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 893003) (lf 8560226102284798001212) (lf 893003) (lf 893003))) (node (node (lf 1006739467) (lf 864785695515344940) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688745) (lf 1135019268766269498) (lf 62125695688745) (lf 62125695688745)) (node (lf 1695823) (lf 792716001010778134) (lf 1695823) (lf 1695823)) (lf 1085498367919587536)) (node (node (lf 12013756563) (lf 138552155930629) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 1135033564565127258) (lf 1515577) (lf 1515577)) (node (lf 119311307530437) (lf 990882084149297184) (lf 119311307530437) (lf 119311307530437)) (lf 1148555359906676926)) (node (node (lf 14832328845) (lf 138550545989684) (lf 14832328845) (lf 14832328845)) (node (lf 69823216672815) (lf 8191029985643268849676) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451415) (lf 7674674288259443916838) (lf 69825364451415) (lf 69825364451415)) (lf 3359023))) (node (node (node (lf 1597579) (lf 3457387) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 1144027563506122798) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 6493947549655459119124) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 8560226106682844512324) (lf 1958059) (lf 1958059))) (node (node (lf 81000834017446539126980612) (lf 131948911902727) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080969475564863656) (lf 927847082126590016) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 131406606491847) (lf 7674638250666331865110) (lf 131406606491847) (lf 131406606491847)) (lf 679987)) (node (node (lf 711652314142883974) (lf 138552693284948) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 94905178124558541550665770) (lf 138000520839200) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038939215151126) (lf 1044931877552914464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227913)) (node (node (lf 122608365592731) (lf 954868684722700352) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592305) (lf 8117360102938608271372) (lf 4362592305) (lf 4362592305)) (node (lf 14832836817) (lf 7305757426680649449520) (lf 14832836817) (lf 14832836817)) (lf 3359035))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 1135012671293751348) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198019) (lf 6936768486617095995412) (lf 13893198019) (lf 13893198019)) (lf 16980484269)) (node (node (lf 927820697673220230) (lf 16912523318) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339638579221) (lf 9371900864724097204300) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178595533) (lf 8117459187627968741398) (lf 132505178595533) (lf 132505178595533)) (lf 7986667575)) (node (node (lf 12416393367) (lf 138554572144645) (lf 12416393367) (lf 12416393367)) (node (lf 9224227823600260169882) (lf 855787289937690684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357961290) (lf 1044939574134423584) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3293461)) (node (node (lf 2617548835) (lf 1144027565653999694) (lf 2617548835) (lf 2617548835)) (node (lf 869299194305118384) (lf 8560181039900245147660) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15570862244) (lf 8117504237917893689392) (lf 15570862244) (lf 15570862244)) (lf 3342663))) (node (node (node (lf 79791760605869320014184452) (lf 102265185689658) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 1035933474257109046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 7674728321559367811092) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114718439)) (node (node (lf 14026940559) (lf 927847085414924352) (lf 14026940559) (lf 14026940559)) (node (lf 101716973625493) (lf 981901273039814740) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698586323) (lf 8560081968405024210970) (lf 14698586323) (lf 14698586323)) (lf 2089211)) (node (node (lf 14698111123) (lf 1035922482899238956) (lf 14698111123) (lf 14698111123)) (node (lf 16980123837) (lf 6493893502061884063756) (lf 16980123837) (lf 16980123837)) (node (lf 16980353243) (lf 7305658340891777351716) (lf 16980353243) (lf 16980353243)) (lf 3178789)) (node (node (lf 12148056227) (lf 138550008266796) (lf 12148056227) (lf 12148056227)) (node (lf 46734412161093) (lf 792711602964267022) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621357445551800360) (lf 7305793459875714990136) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3473749)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 864793387331960878) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 7305793436785970806798) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 8191246185913173721150) (lf 909355) (lf 909355))) (node (node (lf 10403029131) (lf 1080958476085460999) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446953) (lf 8043735281518988918842) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232104501263) (lf 972859988789952534) (lf 52232104501263) (lf 52232104501263)) (lf 1085498367650955440)) (node (node (lf 10182981044251920580612) (lf 113258758062158) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511025036863824265240) (lf 9372026979807314968678) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311307415701) (lf 936839987327189024) (lf 119311307415701) (lf 119311307415701)) (lf 25770721344)) (node (node (lf 14832607381) (lf 112160789856310) (lf 14832607381) (lf 14832607381)) (node (lf 140200551866527) (lf 846753699786391564) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114587355) (lf 8191210143922015158310) (lf 17114587355) (lf 17114587355)) (lf 3522863))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 16912138286) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 792714901499150356) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 8117504250012521594950) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 16912539694) (lf 112711552835723) (lf 112711552835723)) (node (lf 8855301943827363070096) (lf 8043735284817523802176) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8191291231262545068174) (lf 6936804516513626652694) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023603)) (node (node (lf 1253401) (lf 16912138245) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 792723701014855716) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691760790363645214744) (lf 936849882931986464) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3195149)) (node (node (lf 122608365592719) (lf 138551351296064) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362575929) (lf 7674674273965792755724) (lf 4362575929) (lf 4362575929)) (node (lf 14899970256) (lf 7305766433879904206896) (lf 14899970256) (lf 14899970256)) (lf 3506491))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 138550545399860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 7674638249566820237332) (lf 14698504331) (lf 14698504331)) (lf 8523751535)) (node (node (lf 1140973581) (lf 918836587625283642) (lf 1140973581) (lf 1140973581)) (node (lf 33538661720085) (lf 1135026966555738188) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448465) (lf 8560226081394077073430) (lf 14027448465) (lf 14027448465)) (lf 16577798361)) (node (node (lf 14564139161) (lf 1144046255204073479) (lf 14564139161) (lf 14564139161)) (node (lf 33539064504365) (lf 936852083230507068) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825607806998102042) (lf 936857579513495584) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227927)) (node (node (lf 11476983971) (lf 119857371365462) (lf 11476983971) (lf 11476983971)) (node (lf 106115624272048) (lf 8191345237617185357836) (lf 106115624272048) (lf 106115624272048)) (node (lf 108203214782563847118798918) (lf 8191345257408394657840) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457357))) (node (node (node (lf 1646727) (lf 10604306518) (lf 1646727) (lf 1646727)) (node (lf 26941189349391) (lf 138552290164790) (lf 26941189349391) (lf 26941189349391)) (node (lf 112713566560397) (lf 8117504222524730900500) (lf 112713566560397) (lf 112713566560397)) (lf 1974385)) (node (node (lf 936845489248256140) (lf 1035933476472012864) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 828761849185206420) (lf 1135026967092609108) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698569875) (lf 7305793443383040573466) (lf 14698569875) (lf 14698569875)) (lf 139105000063164)) (node (node (lf 102815008776339) (lf 102265185058862) (lf 102815008776339) (lf 102815008776339)) (node (lf 16980091053) (lf 666609712812425228) (lf 16980091053) (lf 16980091053)) (node (lf 16980353243) (lf 8117360116132747804708) (lf 16980353243) (lf 16980353243)) (lf 3309861)) (node (node (lf 6641602578041397330052) (lf 7600923344060025405484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758931139) (lf 972855590743441422) (lf 13758931139) (lf 13758931139)) (node (lf 1621357445551554600) (lf 8191246182614638837816) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 918839882200645678) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 8117504219226196017166) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 8191345265104976052286) (lf 614443) (lf 614443))) (node (node (lf 11476787339) (lf 9060139054) (lf 11476787339) (lf 11476787339)) (node (lf 106114751766697) (lf 1135026965347778618) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609573945547) (lf 6125057705276382412822) (lf 122609573945547) (lf 122609573945547)) (lf 958547)) (node (node (lf 12147957909) (lf 1080977169327194190) (lf 12147957909) (lf 12147957909)) (node (lf 12953526453) (lf 846753702403866636) (lf 12953526453) (lf 12953526453)) (node (lf 972894631594852500) (lf 828759092217905184) (lf 972894631594852500) (lf 972894631594852500)) (lf 3260675)) (node (node (lf 120958896783508) (lf 139648580960310) (lf 120958896783508) (lf 120958896783508)) (node (lf 1144019871287689374) (lf 972854491231813644) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 17114587295) (lf 7010591507102250238000) (lf 17114587295) (lf 17114587295)) (lf 3522869))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 1144040757645852718) (lf 3959808043) (lf 3959808043)) (node (lf 15638143177) (lf 972858889278324756) (lf 15638143177) (lf 15638143177)) (node (lf 1974509) (lf 8560280150977884684358) (lf 1974509) (lf 1974509))) (node (node (lf 7527046280383705464964) (lf 138550545121285) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 1144019866924793920) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092016033906830) (lf 7674692293861860409366) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 137455463973042)) (node (node (lf 5972893719) (lf 1035947767908483077) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648923) (lf 891803993939427366) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368585) (lf 882808885621522464) (lf 14564368585) (lf 14564368585)) (lf 3162383)) (node (node (lf 999903581552459918) (lf 1035940075085283404) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35737953509409) (lf 7674701295563557027852) (lf 35737953509409) (lf 35737953509409)) (node (lf 811075) (lf 8560145030894435418160) (lf 811075) (lf 811075)) (lf 3178821))) (node (node (node (lf 139269) (lf 3473791) (lf 139269) (lf 139269)) (node (lf 103915728511147) (lf 1144052855897833524) (lf 103915728511147) (lf 103915728511147)) (node (lf 42336231399437) (lf 7305739396888977145876) (lf 42336231399437) (lf 42336231399437)) (lf 7449927759)) (node (node (lf 2214731789) (lf 981886982408585274) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447603) (lf 1144052857508446284) (lf 103916265447603) (lf 103916265447603)) (node (lf 14027432081) (lf 8560289131788860375062) (lf 14027432081) (lf 14027432081)) (lf 16510681272)) (node (node (lf 50031738707979) (lf 139654889193479) (lf 50031738707979) (lf 50031738707979)) (node (lf 12953559227) (lf 1044938474623098940) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956933029675162) (lf 1044943972181000224) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162395)) (node (node (lf 88253503491431971867082756) (lf 1144034162723766362) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 8191020979543525720078) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 7305757431078695960632) (lf 128108608413863) (lf 128108608413863)) (lf 3457359))) (node (node (node (lf 1253521) (lf 131951999639664) (lf 1253521) (lf 1253521)) (node (lf 61026184060943) (lf 126450683002934) (lf 61026184060943) (lf 61026184060943)) (node (lf 121509793800333) (lf 8191345242015231868948) (lf 121509793800333) (lf 121509793800333)) (lf 62129454063665)) (node (node (lf 1812127763) (lf 138551350525957) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 1135039061720694868) (lf 34638441930791) (lf 34638441930791)) (node (lf 51133264076821) (lf 8117504225823265783834) (lf 51133264076821) (lf 51133264076821)) (lf 2089087)) (node (node (lf 120409073901723) (lf 10603905070) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244527) (lf 7969660049559096819724) (lf 35738356244527) (lf 35738356244527)) (node (lf 16980353229) (lf 8191210142822503530532) (lf 16980353229) (lf 16980353229)) (lf 3260711)) (node (node (lf 88858040197222780681601030) (lf 1135020367338389548) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295867589) (lf 7674584203072756809742) (lf 14295867589) (lf 14295867589)) (node (lf 132506789404873) (lf 8560280143281303289912) (lf 132506789404873) (lf 132506789404873)) (lf 3211609)))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 1080976068271767598) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 6789077440436839301140) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 8191246189211708604484) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 113258757996590) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030833297) (lf 1144052856300486714) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912858267791) (lf 7674593214670058078230) (lf 114912858267791) (lf 114912858267791)) (lf 974931)) (node (node (lf 1237015) (lf 1144027564110495822) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 1130525562327777302) (lf 12953526425) (lf 12953526425)) (node (lf 52232775720983) (lf 891809487940616224) (lf 52232775720983) (lf 52232775720983)) (lf 3547567)) (node (node (lf 105014032031895) (lf 138550948642874) (lf 105014032031895) (lf 105014032031895)) (node (lf 35738356228145) (lf 7674593209172499939340) (lf 35738356228145) (lf 35738356228145)) (node (lf 1144036915530023070) (lf 8117396151526836600880) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3473719))) (node (node (node (lf 1613957) (lf 3424627) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 138550545137716) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 8560027921910960783380) (lf 13893214411) (lf 13893214411)) (node (lf 2072813) (lf 8560280160873489334360) (lf 2072813) (lf 2072813))) (node (node (lf 9961593105863934074886) (lf 105562176487478) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12550824099) (lf 1135039060378517568) (lf 12550824099) (lf 12550824099)) (node (lf 12396576851988690042896) (lf 7674728322658879438870) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8523800663)) (node (node (lf 3825475609) (lf 1080990363466727526) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 972874283179769904) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777865) (lf 1044938474622779424) (lf 1777865) (lf 1777865)) (lf 3293455)) (node (node (lf 158333969637400) (lf 113260301566030) (lf 158333969637400) (lf 158333969637400)) (node (lf 106115691421881) (lf 7674728317161321299980) (lf 106115691421881) (lf 106115691421881)) (node (lf 15637979301) (lf 8560172052492199690288) (lf 15637979301) (lf 15637979301)) (lf 3342661))) (node (node (node (lf 335889) (lf 3342721) (lf 335889) (lf 335889)) (node (lf 130304007577765) (lf 1144016568389681206) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458639373) (lf 7674692292762348781588) (lf 51132458639373) (lf 51132458639373)) (lf 7449731119)) (node (node (lf 5436088337) (lf 138550948438074) (lf 5436088337) (lf 5436088337)) (node (lf 103915996995733) (lf 1135026966689955918) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728595) (lf 6789194537325686030362) (lf 1728595) (lf 1728595)) (lf 1040507)) (node (node (lf 10671579275) (lf 918828892587393068) (lf 10671579275) (lf 10671579275)) (node (lf 16980091067) (lf 1130531063778312272) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 990910671452045344) (lf 1810525) (lf 1810525)) (lf 3244321)) (node (node (lf 10773132750418941878276) (lf 1144046257351671920) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14161600707) (lf 7305586271203111387150) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365787996326) (lf 8560136028093227171896) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3342673))) (node (node (node (lf 1646745) (lf 139648581017726) (lf 1646745) (lf 1646745)) (node (lf 91277957943849737030778894) (lf 138554572144694) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707800064226900869260) (lf 7231817313704694988822) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507191877809)) (node (node (lf 14161191059) (lf 1144019867529101376) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 138553900974166) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762089264516544363790356) (lf 792723697592205344) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 140203773386943)) (node (node (lf 10403094669) (lf 16912728110) (lf 10403094669) (lf 10403094669)) (node (lf 69823350956079) (lf 6493929530858903093260) (lf 69823350956079) (lf 69823350956079)) (node (lf 16980353237) (lf 6936768496512700645414) (lf 16980353237) (lf 16980353237)) (lf 3440941)) (node (node (lf 1035920284480454790) (lf 1135033561478119468) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687948871) (lf 6936768483318561112078) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908937) (lf 8117450201319434911804) (lf 1908937) (lf 1908937)) (lf 3342681))))))
set_option maxRecDepth 524288 in
private def p25557 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34ca7bec6bd0d7e2bfa7bdc1af0b61396e72d85c09ef316cc7a2c53f1e893dde36a86d7029e0c827bac5410b61142628486b69ee72af41ff8ab49ee33034708848b1c1d134633284d10d193dbe18b82f29edb16d432c86c503ea17427b5c03b007e3d9a7b4c6c91ead1e0641b87809ecf14e428d47578b4206520acc75702b1394e11b8e529eab17d43658f549ecb0a0413d454989ca161c2a447d7906e1f5a2a8c03b00720054009819b032615440be4f6385861ada7b0c6e3046e0e041934f5d807600f47ae4f5f85720d6c1784eeb846a0d347754f5d862e0d8c1794f5b85660c241804f598f1a1eb2736ce6d0d511e1e42887869e7b3cf40334f578cc61c0a43dc59710f53d5633085de9ea7199426686869ea300fc7a748139026211c3ea4f4f8bfa17027a6c5950b6102f602080bc9e9719542e74727908a1c9c03347df8fbe06f43d987649e93051c0414f478fea1d2e424874a9e8b1504041483d909a20f43544f29837a3ca43a74f4381ba07127a0c03709f23cfc08787f70e87212c3a14f3f883614d279ecf030e493cee07981229d270524093472f9d261cba79cc9d907fe271279bc5411e113cd679a838506f2286a79aca3b06ee2b02799c38714252cd652e8b3515013cc635e86c515013cbe15a82b7147d1e76423879c907f211c41f86a88ff321143fc4f2d8eb61cde42487369e571fe4794c8450ebd3c167948f0515f53ca62c3858b15bd3c9e7938a83070629a2793c37906fa2972792c6bd0caa12cc258858307f61bec72f85ce9e4720543d64f2180823c7e0338727108a3c763af81bc9e370e0454047f18d8614943f885ce9e33158456b4f158fb23c0e425872e96b307d452e4b4d87062cd61c28a0a8d570d3c44a45cd9e321aac3118f031e2a17f434486870b821b5c2e1822b01da00fc0418e7f003e2d3431186ab0bbe013c375894511c223f459a85cc969b08ac18b829d03dd2cd61a6834b112a07b445d45cd96b22cd42e68b4c9e331aac31186030d0e10cc36a4f17816209a278ac5fd0d561b540a786d69e270dcc1e74f118f22071440687629e1f1ea43cd4f0d8a6a1ca603387290ff51dae422876a9e071aac31186eb0bfa3c0c34486d70b860f1412d83709e17039c0414f0989b6020a783c14f0105202635f858709ca1524404880f0f5e2164195860f0df53c162c48adc9e071aac2fe86d71e030b8c2e146f585460a84041457f8dca15fc37a4eed8dd215642ab86251dd9156e2ad862d09de13b411e8eff847200ba77ec1611ca30d747284efb85820afc22047b18f621ed44054ef98dce1b3433387029d431b9475047ef908e1fba411c6510976186441184909def053c1158ef581da020a779c7b50f613bc63cf8815906e2052725c5971c953aa630c8ea90f593a9e37183831d4d3bbe141827c9ddb1ab43844eeb8dc60dd47534eb38b6a3aca774c3ff0b9d3b9e31c86ee9dcb10c40414ec18dd6391c1a28e49057e0b04760475790921d5a771c7611dc31ca40334e478dd618ac11f82411c8d3b7e3af87a3908a1e8a411c823109a1f4a3d2c80d0f493b7627285269db718ec3434ed9853a0f32413c8270c313b5e33187009d7f1bac35a82bf05823afc2ae4ed589da00ba769c6eb0ad205b42ac85570c561ad41a34ed187ee11ea767c649016a09a2400c85110013b362bf86f09d97198c3834ec9820204b2225c4e909d600ba155c6eb071e1c22153c2ab00f20a9a223c44b088e00ba2e9c5b50ba52086111821d0b851c8639088210c311e2630c827b104621343c44ec7843e0a9238ec71d10113b1605a826a9d8721344014ec1889e3afe226802e88831114220802e8e371c6c4014e5f9d7221523e7c8370f9d15de2bb8e5e9d07138c2b085468f1f190c741471f8e3e1e3a757c6df04663aba75ec3ab06013aee3c58eb9908e204a75bc23704f53ad6119828504f5393672686189d670ffc2e947f1902a20dc3f84eb181d20ab2757c37f05063ab637d8e9f04f53aae30c88071d5320dc4134ea7856e0c9a752c237056e0cba751c4e10a493a862b986ec8f93151c233880110a21f226e9c6790ce6374a3c6c8370f193a7e3c6883710ad3a7607c811c83fb01340fe4729905a1ca274dc3d708113a66026821f03f93a5e09c80f5021a06fc74ac7431d27212c3ae4e9181ae06ea747c0ff01fa1ada746c2b9067d3a2e33c84c08a0f0424283855309e13a2601d814b01053a1e2ec862c9d0b013c1ee843f080d07fe026823903fd35266a484130822352a6a4cd4f08323522741c6eb047618b2740c14f086e39fe0268221010530ce0bf8185186539f6027842b0105357633a86791ab939ee1df82e306411da642587688f8321243e04e7989a6020a73bc5970b5939d6372863f0ddd39ce372857b06ce1bc2738c31d063e020a737c435010539b641f88470f5539961c48e649cd714e42d6456389ce158c72cc6e90b1a3962734c7d10c321c744144e6782e205d401747a790a21e9a38dc71b10a53916722855c9ccb1bac11d83550685398e3a788450e75398608d81969cbf19143794e5d862e0bb272dc42f0da9396622485549caf0fdc2e44e5590a61ea642687a89ca70ad41934e5184760d0a727c61910a6393642688229c971b9c1c68706909f21444274e498ab61ad41a24e478ab6391627684ef005d390e03b807d055d) (q (ReplayFast.packedGroup 6 0xc241598302a07f08ec1ae833ea07b189c1a3485f8cba217a81dc617065d40e61ab83ca8d431a8437d500186aa400281bc0d7015140d636490338a721b52818c1ed05e140be1ad901a888f111c316497d870e25f2816c6110a8d40ae36487049467197451950298d964092813c1ed05e5409618b86d8a04707b42e1502183ea09ea80fc6c503ea3db4778cef1060140762da86c5107d406e15c83409ca7197c729501984820d0a80bcee3037540563158268a027052409550118f2e1aa2807c2210405403608d8514a0170ae41764fcd86ba3f32804c1ed200f190c2e450058c8e0dbc3795003869a08d4195500184760cfa7ffc2b90d6d3ff605a84829ff708ec7464f9b88863e6a7f4c6cb1fd13fe62f98faa9fef17cc36a4ff58d6e3fce1ed83f89fe31b3433387009fdf192405a84809fdb1ae441f4feb8f6a1f6a7f4c5f31fc93f9e2ba85b29fcb17742f0861b1fbf20847ef4ec182da3b027f1c1cd03dd3f8636585f30daa1b5c295831d0a4a0fec2ee85e10c363f7e0fe81c90b853f761eb84069fb714fc2fc86d49fb3088c0fe4fd782960c827eac63f0dd9396e2ff8e5a87e719041f985c09fa718fc2e04fd1812a030a7e7c4cf0b613f3611d83449f970d6c1a24fc984560c827e3c6ad0aea14527d6c5250fde20123c8c7910e4915ce2b98fac9f8b02540654fc38c3617027e0c8531d8620927dfc5790b65125610d820d09293ef638987389f770d9c1af83909da3131421f86410ae23b427dcc6450dd93ede04a80c49f6b0d9c3794fb38d921c022bbc3670aed3ec629c86dc9f5f0ad41974fad86ce1bc27d5c64107ee17027d4c63f1d413e9e07380c89f4b1f5c4034f9f8c8a16043764f9d8876151a7cdc5650aa93d2e3358f9c9e7718943804f378c7e3c962bd86ec9dd3138c762c43d0a8d3ad614d829701053abe08081269d5b08dc1974ea58d9219ac3804e8b8cd63e7a741c7d50fde149273dc0e50191394e1198826895f18942574e4987ae102a412c43b1049391636f8f248ab71ba42ad48238872208a42fc6df1d591f2637087c890bb01247cd47f18b6a1fc2428c4d91e6d20263718808909b1ba4722484b8d863ba2424c65d1d5d211e20f8e8a908b1bac72444958b6a1252421c6e31ca521060218f3a907716d47a545498dbe152241bc6531d6920d63248ec4905b0e0475248258dc23a0a40dc2271cf50cae371832a821b00cc08645cf8b6a173a0eec03503b9076601a81d883b700d40ed41d7806a075a1f4c03707d10fae01b83ea814f00c405340a38062028a052c031014902a601880a88247010c091412580860492090c043024102ee02080ba817f010405f41f9808a07e20fdc04503f507de02281f6822300cc08841df806a077a087c033021d100e0238402880b011c2024401808e10022e8c5b50ba11df6426877c8f9721343e547e3909a1f8a40cc85110491fae42887ea8f3321443cc4011905a00423bbc82d0eed1db6416876c8e6720b4399480f905a206a39ec82d0e791f7641687dc8f8b20b43e24715908a1c523e1c84510311eee42287ba8eeb21143ba474f908a1d3a3dac8450f851e863da87a08f2f1ed43cb47858f6a1e123f9c80f0fe51fa640787e88fa3203c3e84827906e209a3f2c83710691e4e42387928f7f211c3f247b38f661efa40fc7b3103d1ffe3d987fe903b1ecc42f47c78f661f1a406c80d10391e4640687908ef320343bc476f901a1dba415c80d10b91c4e42587128f73212c3dc471190921c423b8c8490ee11aa642186a890532104354482590761aa230cc82b0c311cb641486188e57209430c40678e5a019a392c72b00cd1c8e39280668e2f1c8c03340118e2e004238cc71900211c5638a80108e271c4c0084f6990b61bea401c853109a200c2a743278dc60c9a197c6e3065d0ca63718328865b1b8c19646fb8dbe1bea2a5c6e10a95153e370854e8a8f1b842a3454d8dc215321eec04f07b9134631e84d09d27012c7494f578dce3da2372c6e71ead173637285cc9ca31bac7284efd8dd63bf2765c6e71d953b9e3728ee69daf1b9c76b4fa3843a07f2766c6e51d993a7601d8e9c9d37013c74d4ec980963b222bbc6e50aed3a363758e8c840301341004205809a0812205c04f081510260278408880f013c203440d809e1032382c6e70e091c0e37387028e0f1b9c38347018dce1c02384c6e70e11080e02682028ab31ba42ac45578dd2155a1a3c6eb068d1576374855c8aab1ba42aa46f18dca1bc2063c049018d032e02480ca8253012c094412d809604b2095c04b0255032602480c88187012406140c58092031205bc039016d047601d811c824f012c09341ef807a07ba1fcc03f07f10cfe375833e86831bac1a043438dd60d0a1a2c6eb06891bce37286f28ddf1b9437746ed8dca1bb27a7c6371e9d3e763738f9c9f430f441ab839a8e231c440084f9f8dce1b247cec5930e013e6e06180971f3302643164f9786ca0f427cacf951f2e286c14289f29f2f0a2414589e29f2b2afc51c828314013e4e20583df0d6d3d0609e8f409f233e4469483b91a313e461dd83bd1b293e3e0cd8197011e02da24ac6550ba10f7624a83dd08113e3637086e3152d3e2e2e186d7044e3dda7c4c9c50b1627427c3c5fd0da93e1619d862c9f071b8436f8b0a9f030eec69144d1853e13427bfc3b9077a) (ReplayFast.packedGroup 6 0x1843b5518181ce031a8b7c0eb22dd39be1168e6e8137027404d862ca2ff11c40cd45d581da08b434282a8893b175424e8408909b0aec017451187ae14420bcc84d02f200ba787c2b7060a3c3c1934fff8dd63ffa8bec6170c1e1f5c40a84910ce6173a8bdc5810de545e6072885c93af10e423049d38d5a1b624e3c9d3138e16144eb4e638c723a8234dd05d01ee398a13ec65304f9186634e869b0c3145de2da864d0e4145d63208480a2e71ab436a50f381e643ca892c41907aa12244405081826242023dad12509121ed2742c4af1c9244ac7428669096545c61fc912b07b212b28b7c473016d45b6392916b901a17aa83ec40720fa102a8b4c45d22cf021c8b34e578c82395a8b3c0cf0149459632085c2a2c700dc20c8ee0a2c310a4041515f8116445a8aec6d11d1d438e87180a4a2b715d41fc514f884e453a8accee10ff71fec29951578ec206f28aac08901b63cf43ed51538eb606f2136c2cd0625098e131862104d9041e0848106a2a300ac203514f893e101a8a6c4b50809398e7318120a29713ec3ec51498bae080286ad0d50379451e213849b080d45163ad81c4a26343640f750a1a14206ea897c743226144ae1eb842507f11f6e06d845b01491f6609c912e8f6b1f6c3ec87b51e0644ac2098400a28704cc7948122a28308bc04147538f4a1d4a879c1310e9a43ca89fc221064144f630f84b6a277021c06780bca27317f431b8688a26f1d740de513583763b7c18851338852101a898c75d038944be07991009103148c200487f910221fc041512d8cd61c1a895c00d01494236023908c802b005400e8082a253073416151278026006c04142d985b21ada892c413091212fa891c1a1221544860219016a23f20f440885d2a23b1b2c205476b80ca092c82481d90ed61db439887450146002408742db823a0b6c35b511b899e3d1288cc3d71c92101c83ec6690bbd024e09c907c81230244049862c800f00cc0e2875d0ebe1d0c3938007021d434e24680bc843b08748695117891602f288ac079010202dc01383f8a0f300cc83c44a383463f4224cc499094618b2384c66b0e11191e1a5837710850dae1b586469e333c6458544a5894a12ac316511383423aba888c5210245443e07a82cd0219029e12580a69e5713dc297c1bd1e5614ba827c035026e010c211904ea21b04cc07b8f29024104160828126a217040474951098412071c0ed5107845e089c2e1507b826203cc83d510581ba405a881c097018d44060de8e95021d12a621284a91fb939be0768e6ea1ff080401280c68a2310b4238851107f143f604580baa1f70dbc37750f98f82100a87bc45b01b602a287ac13121e703cc09050f181c6023406150ef8112028a876c08d018d43ae3a88122a1d303d47a050e7904e1eb41964f4782463d1c29750e581ae022405190e38e5e06f2850d0a10eb543860998122a1bf203439250dd845e0c8286dc16b02ce00ba394c7290a5d436632185c0a1af052409450d58eba1d0c0864e9d828a3a72869c1c903dd434615f823f067d3f662f18fd90bb9433e2e482290b81433632083ef0b91432e341867f0c59159622185650ab1157635a855ca19318ac11f82411099431e272854e8d23431c36e853f0a821bd4347c6910c361a3a863c4db0b4a136473886dc909716d44254d418ce612421cfcd211a820e7c69750c5828e04aa75fc58f205515762ae844f1d7d430e22484aca023089415243258c260c9441e45f18be2198434342d185a20acc80846db8b1e1c02349c5f30db5149e34c86930d2e1e743f783030a4e0c1c29586d88fe30ffc3f850c1846a0c9a85fc1c903f942f635782ea90730ba428d47858f0a20e285dc2bd02260bb285cc64108f6120c2e080eb0c0217fc041456b89ce15ac80650b787ee1462811c643204542d608181052165421684283f8a1671b3c35b41d7859a075a858c147215f1b44856c12921570414242c1030d6d11f6242861f08f91f7e06f87df097d42a615f823f0689429e18687a50e8d429601280b703ca428e32185c2a1431d2c090509f8062036c38b5079a0f21c8a84ec6210c56120284dc6810cfa18b284cc2e7023912d63e38754895f12bc25a4cc9808e010c66450978cce1c2252fc37f06ee0dec52f504580fa4112007c121001e07da84ac2ad045608b436e50938d5a1452848c61b0c4a1202847c7b30e91423620b8726a117020415646478c8e1bca844c3f9004218047a25087902a20a2835c0e320d542162628406820f041c35b508381ce127c063508181e6043a83fc06300c201940eb876f0e8e1cd408680090145412603180610016003c0519049021d41f607a810ea0f721043a6c74d20f31d0c08747678ee21d9a83bc76f0e8d41d617d81c703f541ce2f98e488e733c0c39c40c5811a038c06242d185660c241684ee5807e3b92838ca4713e60d3c541506f94860d344f2506d86a20d2c4f5506b811a02da834c5791fdd419e27886b6a0cb13942708aeea0c739b4421506181ee048282fc0d301a2348282ec08b0179416e06f80d517cd41663b787248bdf1c9440685ee9c931094724505784760d0a587cfe1161d415608687430e99414e32e86faa0a30acc80e504f842a3b82826c38b06ae412e1a083430d5e189c38150498e661d12823c2b506960ca2822c0770559410e36486d4a083))) (q (q (ReplayFast.packedGroup 6 0x3a2292dc07705513f9631a91ea82af012c02481b082ab17048958fe4802305540ab8010a4a307d43d5879d0601070642a86fa837f0d9c928401180221d8402ec1bf00ba0702263c4c71db542ae855812c9e4720b47918f6ca49f08dc92752598dc608d48f4c43923d1495e1118202a4ab0db43795253907e20142a352518c721bca927c65f08721c8276cc3651db149363138268a49718f413452498c4e3b3a91bc357246d43fe10f90fea34f16d48d35247843e0aa2922c0d10379166622485989e7718e437645998b3215622abc5570ab21ab479d51d3a3ee474a921c7a9245a3932810c23305064082920c03d00760bc2093c145024d1e262da865903ea1e222e9c1f50ba548fe2c48ee8a05b3b0c81651dd8dc61ea48ee523d8e6e02fa91dc71b1d8948e60dc81b5012a031a908d0ed036545ee2da843d2421422e03d908a8c8b19148bd4e4782da391a8eed22d1079166e2cd91dc8eb300443ac505581e604c482a4e698cce17724ebce6913ad425e2ce90969f37138c7cd51f7807e00f42e451d3a3a647da91bc161068134de5c78d3b08b634da6ffc14b02392ed66ff845b176948d60db8e9d20d6064a919c161073140be0b0902ea463037410c8f1e8acb05dc2b251b78af20da48db522f89c23bb2916c6130d4a0c9a7e5c2b91f9512fe21084bea4571b2c2ee4777816a0a9a3a8c7770ec1178e026804f0bc507de0fb87770ea148a609c90e4a44f0204100483783ea20da78acf15097d48961ad8ec0a44702f4910cf2d0379487e09987dea1c7022406b90e2a43b19042e05055a0aa048286ac0f50272435290dce950379140e01980370a053bb62da8eec9ec711242c685588fd300ac0168f628f2b1fa43ca52198976275a736c6e3056e3bac3638e6ca42f13e46af521582c616442ab52138b6a195c41352118cae1c822b2c5910ac9483e01683ef237d34fe1d583b71a7d2eb65d78459175948362c891dd82c615928cdd19b23b947f61f285029f3748148ee4eed8d8620fa75dc27b1d76174276ac1631dd91c662bc91b682eb1dbc38c41718b2e47f47cd817502e23b52905c4e30ca608dc371863123ba47ac34e86a52409482633386cd0bbd481e07d811ca40b1b8c402880b107e3bcc309832ea40710bc1fc51dd8ac24772055c0ab033147ae2b0843b23d5480630f862b04d53bb62c785691dd9470e8e1817ca3ff00f401c8262a3fb163c2b251f78b9247dc2e151fb87b647da8fcd009204647de21883f8a3eb267c1bb897ea3e700ac0be51f1820e05f28f7c99f069a25a25d8cdf108b62ec28f6c0e9016d47ae75591dca3d318d441351e794fe0a2450551e58af202d40cd4ffb86b23fea2aed0c90aba0d128f1c5570ab21ad43158344a3c327644ca81f512fd11be23784790c59477e2da86c503ea14c28eec4e3087615328edc61b0c4a11ea8ecc5f323af1b2c2ef51d5833603a47c751d383ce00ba8e3d1bf238e0fe21ecc3d907f147462f98fe9239f170c2e3842507ae19041fc516d884245b28e6ca8106f628ea8e5c14d02394726025804903710abe07682ae87c30f8427851c7a37e020421881ef0b8547163198252a387009c27851c182ee1644864855d068d46fe2e490cf03dd46f67e185dca377373462884f91b791e7e11b82b703ea0c0413d878d0f3d46e606084ae824f03e409351b7816a06628dac591236715a486dc44d21b646c62ab855909de113c017444d89da11342aa51af82c246b615c8fcc9cf3135c73c51ab8cca163425951a98c7a08ec13251a7846e1964873c6e321cd46963648702887f131421f90689d8315a476046a78dbe197411b8385104e1eb4403832f0d4e1532784c4d91e11430615a834f21810f2618383c8a23f16d488f40078272001a890c1332241422621790889c8b16d4722518982724622795c1411e551ed606d87b485b7052c16d510182724402842c42721093e4e0278f92904718c441147c988761f22089c3690225050e2118142a28703dc8a14615826606f2192c61506493f762168fdc9d2f00cc74b4eff856e3bfa426c6671099468e0a38128a31b04ec8c6510f8276443a8afc0d522bd029e06c80a6a22f035488b50d381aa434a88cc4252231444609b9110a34304cc87250ff81ca43fa8cac139021d075e10981d69f9f16547e74fdb8d963f6a423c0e1108d12760749194885710ac24e517b86da45ea8a4c223229142660a590989097195c425519f8c6e17c282fc0d520bd416e070905a892b1af424a48418262210241dc6bd107520b6371882c8a0f0f6c283510381ca440a876c0e321d9425e3669096a33b10947ee43dd884e0f722e6c61d0b993e8e0e48fa29d37109474d4eff846a0e0c193484d8d9a3f622adc2bd109905ae2208efb02ca0d120b3c0b50886156c241862d02ce05ac1f78efea19b1b2476b411383da20d4866823d047200bc15e811305e1152e2c4854aa3371ec419651998e361bea8cbc17f01dd3c1e1158f06a32b089412e82aea2cb08940f74531907a1e6c180452da2ca0fe2031c52d00c614c28c9c427093610328c8c19d1f6d463e040807b054941fe0e381d89f33039406391031f31128607384a1034a3eda0a1c21b02861c9a7e8c0e51fa14126824907ea31b0b34088518b84e643f28c4c4fb2201461e1de81c4a30b0eec0e251838c36189c132476b80c6) (ReplayFast.packedGroup 6 0x277486486f29da73b542c18ed29dab3b544ce5161810e488a0fdc2fb03f53af602791609d6f197c15b83750d8e07d42768811102e1ea438f87a11ec23af475b4db5857236d295bc19f2215444e0a39112a56b0acc35c83090a613d6632c8f588f5f1afc3d752b384560aa281dc3490e31183e2c384e50f5e40ec19788530c1e1bea1e4c381056e3adc7b0830105020d241e452b18bca212a276c6c31d65139e35e86fa888713b427784e70c3e110a928c6c524a13fb686086199caa48da303c4e31fd911ae30c927a88c711ac3038462a55f02c41314edf9dbe0712927c6531eda07d433a827a9eb30e047b081f51eb209ea7ecd0a906820d0c35782c10c42189c12091bf1fb20f5c01751d3857e08fc1a351cf8baa0f328d5c23305061e228ccc3f10a313ace32b8eb28a9710f42a5519187e246fa6a0c3891df9256e32e837f0df51f4e32b83ff0b6a1cac7268eb90fa63504425444f82c23f2a221c44f0886474a309c28b12b5177e36686670c26473c2ef4edb8cc63b6a864c33b21914506371924ea1bf0d4c1c483ca9d8f03947634a59870a0e1c52c430d827e071476f830c889311248d5508d899a16c27dfc4d51f7d3dc636086fa9e4b165425746a18dbe196c21c88270f5a215c35083269e2f15a42d74ef78d8248ea13ec233050a09f274dd08b1c3303b426e4e158ad23962708c5951c1f13142bc85ae99db0e346764e0b86c60f426fdc363079537961c686e49b6b0d4c1a04d8f8b0e46642a44d77871e33b62cb8704944f19443298a26997b14e436c46db8cc61b2436d4c638bfa1a3a606c6630d922eea2f6d0df0bd92eee31b85fd22723e1c72d86871dee1b5a5aec63d1e2d026e04d91f095330fdc23e90cf1cf11f6e21a91408e9f2a64792863f15311a0e2ce8ea48c73165c86645c587f23d3a29ec5390b65132e273921485cb18e4792425b85661ae441e400f8e9e1dd40074257810e02ea097c3bd07520ed41dd839d1b6a37946fd92af025e033407480ed01ca2eec7088c0d036e021c0c08c63027206f43ad875d0e6e3c0c05e80a30fb6121c7b882451c163a6c8cf82a6825f472411582571c22037c12d8e150282107c0de875d0ebe1d0c3fc82e518c6132c29e82c50642051c097453d8222043427c80f31c1632f401f8f4889970504708841f01be06f43af87f905ca318c3ae874300fe0c84162811121aa13dc67681891c2d0b960c082e5036a3a74279853484b747241158b5d029e096c63182e522ba3a2429e811c84b7053c70880df239208ac0198139037a1d6c3af873709961714341843708523864707908d042a083c6bb8d8f05c6096c10e4683a24e031a2e2d1c9181a17147b884290106006420345c5817a021c95a82a489971d843ee875b0e6e053c708822b090e132c60684af017a10a4043808300722eea265c48704564acc70582ad083219bc260425784560ab48e4822b0d061a149588e1504ae052c0a3812f18c5095e8e485c5099610b4705919104ae318a8c8c1411e8213e487480f31e7e33b465e87f923221d7c9228c0c8b8b171404152b18d0a1a0c2198f070b8b00fc01e85c4a55f4abc95852b584c22eea958c3a9073a0eec6f283b51bf60ef46da822b2562318c09c8fc9058a0da40958cbd01e604343a1875d037a033415252b3885e00fc02480e51e0d4ac60a5825785ca0c82097c1b9197a03cc097807716ba48e482282a50c7a098412b84a51776383c06b8f2922214abe1d483bb1bca053c0a38cbd00ee0ef46da822b076a37ec1ce82a5048a09845dd91a119da06242d652ad8b6a0b42723c6f30ade391a919c16d1ec540fe81f92331f994aae27285851d8920e672b83f710714aa63f287ac80073d1c0018728a54f0db4766507981e641e293cc43b104d45ee370917aa41f190490751ab899a46aa90ac569242948de35f9278908b0e2491b46f38ade0d7c0b686f3108939f673e8083009212ba952ca2f146a0ffc5125251856e49447b052a38ace1bb42c7861b0c3e1b6c35685549d5308dc7548f60a5434074395529f8b2e3b5a94ec2370f114a6e1c089709cd30e4c0da46138d9a39a2196c805101620fc779861306594a661a78a02a52f0e44382529380fe4a4a8e7cfa3239d4a5611283d095fb0db473a41bf8af606fa374c4e309c22bf22b6c63f23ed059e8ff86e90ada059a4ebc43913ad1bce30f86f2a52701dc26e52919de60cb27dac57b1f693d8615b8f60a51f058c0d9528d846e0c9a813c11b204d40ee3d48ec320754a2e06080eea513199425851098c6227d2223c665088d39862ba8e609e8f04dc7a34175806a05d4884503ba076153a943c62509054a16371865d046e209a941c4cd250316542d74fc19f821bea91dd27b0b1248ea93fc5370b6549f693e8a468f5f3bcc42d87af0e3a13942c386fb0c1a153a93ec36913e549d62b49274a40b48142a65259a4b21eb2559c58b1565131e33284c6a4f7196c2c486faa4f3196c2c586faa4ef133493ac58d0b5d49c632e927084bf187c312868884ab095412f862ca4e703b42d752718cb62892937ce9907a149b607d91caa4d7135434752698b6a421c7b65267860e0f4223dc641088211ec0175265828a04a223dc3ef08f5498e119828504a1498615b832e9c5744ac715525f803a497a924c63d0d11059e9248166a4bf01ac08e525d8456)) (q (ReplayFast.packedGroup 6 0x4c038803f201101d631e8f5080e315b41268955002601c401d803d00e60aa47ef836305e649041e186af0dc9004e009856d0556242200cc6c919d9004e49280130ada246a009c07100ea2174492845309ba24c401c8019007a01cc00988a5097623641548883109a101c45088a307fe2f0c6bc824b1b81004e2b688d9112621ec038885d00e623641548075124a114c26e89310026031c45c80191fe210244788b1f12a221d46e4848f1b812c7e01c803d16d22fdc1258c0291e321742b684bb129121ee498856d10f521d6498885d007a09d41428283049621d4478838d1ae5254601d8039002e00f45ba8b9d174a0b3413989509277179433d4931849a15b44aa49258ada093474589548cd719ac2c98706920b0b3467f48b98ada22e2426c017003201d4203884c914f08dc7ac489b9a6a0ef46d1482783ea13b222ace1f182230542448c0e849b15b4126870b114d0936126856d114d109e33284cd0b1a430a126c24d115a39cc44d424d8ada23e4038866f00e6093446c82a8849b0934484803b007200fc7ae8579153a22e40cd847d11260d5c26288df12360e147f68930849b193c36f803b007200f47ae88b9084e249454e889304660a1422a8905032624ec0a98fe5167209345974455850a08cc7ae88b90c62193c36f803d007e0d241ab88df070a43043d687810fca47142e385f30bca250c33d85b508aa209a54ec36523fd093601d8039049a0b3c5b8494f88ba36ea495c6611539241601d80390ad2066a379c1f50de523ce18b86d691b300f401f900691830d5c1e648a7807e3d3c4a4488f808641e2444c6cb0bea1b5242ec03d007e18dc2e4470988b6459a2edcd01059e34a22eccd4d242e30e2255c64904cd12961ff8ea284af021c067873904ad109e2ba8f6a855719048fb41ff90de162c4364097a2ce122c78a4053812e1904029405581ca491a029c0970c6e01045f18cc900a63334073916a80a7014c5c38cc900aa335c0ff89050556109a02ac05500a62e1c04b804117c6011465082230b7616f46618c9908b622241258cab01ca0aa2213c053170e3324482845b08ba330c66983d722b50156321809680a7025c3218cc900822f8c876849f199a121c83584531926014c02a87de8557109c2128ccd08b6330a04bc04117c6025c0738ccd01c62e1c0728cab00f201146508cc903fa080c7d181cf0bb2175c64c826719ae1a2c12581ff111d025e0208be3008a32846648b1f012e12940e782ab03f907fe0ff867719550aae664804519423a1c2eb8cd7163e01045f180970bb6129411884ab10ba127c666821f044232ac3458cb50cee229c49588c10d8e3a7c4a782ab0e1223641b9838d1e1e23cc1d68c929d3f010402283870cba09fc74f86fa9d0f33240228ca1163e01045f18097094a073c1024097818e009c012809701323a1c913840883ff19bc0208be3008a32846648b1f01ca087c154926921fe07fc0228ca100822f8c58f8cc924d217647cc849f0ce63332934c66f008a32840208be3043e03941548cc90c9219cc666916b884e127c26e50ff894a43fc2ec8f98a21f41dc887429384e60a4a850c1332141389636292689c3f45ac712848b1c3d45ae247848d1c3545368a6884083ef018402f916a818706a4061412183ee0482777cf030e863bbc05252cf81ea4402966c4131dc14b2e20b8ee0894703942514ee5845e3b92964c3b7202d4b1e91090fca58b03dc7a352c3845e3a22879c2fb21e541e609890788fff1de439f47398e72028a299c1230eaa1ffc29952c18a42450a95fc9b913964af62b089d4a5770edc88252b981120364051426d8ebe1e8c09d821304d9461e06e9186a547099c1b8529981ba0ef480b522b88ba02a2911c0cf04ad478e06f81bc8e4701141078722940f0df450349a186ea26828d8c0d1228a02ea8cbc2230dad454687e91458e6e451289eca9f2532295a3cfc6c50cb20e043cf407f80fe020419042af84560aba864c2a7232d2a160d3834494d72a141c08a6a9fbf01cc03882a49fa7280c54f834d15810a5610b80dd05293ef636185d09f7300d410990169e1703741864eef80124652769c2b306011a2631086270d11399e09c81ba9c8f10cc7854baf8c8617cc2e148d38c06181404148cf91c22ebc0278021009201bc29c8f9f1c8e234c46a88cf07f22344733856711ae209440388151fa617942f9884b0e9d159e2b38fd49ccf162c2c288e32546235a723c4af0b4e1bb430d913c975f2ebc46b859110cd2ebe5d785a11c8d178e33386cd0bc5391e29c88d30ac223847dc88ce975f391c5d788d09c8f16842d28583009a14ac72388670b2e164447188d511ae1afc2728ec5247620143f785251cce122c6c982791131399e026804917fa0bfc45e4e47809e01240258cc71996122c5f04baf8b2a219a24bc6650c3e125c34344ad885210cc2564b9f889a399c8d84a9d8bea48aa4cec42922a2435a4a8cb9f175e253611081fc922f08cc77746f38d820df47ad41778de6267448b894d1602162c4ee8ae302ee16662b48598929b0d7c0b685830ace478a48bcb1312a225347234915922e24540174a938ad23d8a545cfbd017926762b486f3153a2674545858b152526767b1816313391bce76986f3071e4a8c54d4ed5a3b2190c2f98fde8bbf17cc2ef46f3933a3b4c2c1887710ea) (ReplayFast.packedGroup 6 0x23dc281862f9d16254c3858d8d128d140e47b82d51232140c49788c50c5e215c34c904312a518be361862e8d330df491b462f902a3acc0fa88aa88cb00c401b84390c6212ec23245038bca17f44a388c505aa21e438589530d9223e436c88dd11560c1c15b8381203d118e385895285a739cc28182d51ce616d435e8655125e118c16985e50c021b4c46288610a72248c270852b0caa1af436f85b5006e00cc3cb88b710f2437c46e83830c5e204475c87e310aa01cc91b86fb0abe24642c18bff0b5d0b4e29c892309c214fc2a0852b0dbe00dc01988c505a61b5c3568797116e408c42787e100e6157c28088790d322244356886121be23741c182351242214c3d48eff065e0d240a98e0b217a066437a8225126f03a41544921a46e1bec48c85871cb224e2427c84f10f2437c46e8383246e1bec48c858717811e5e29c892305661ae440c87e10acd0b4e18b88b705661ae4354879705a5118e16a8e7308c621e245ac5951f9e22d42d8446388c6231436e892f144e24dc48c8595099216c2231c92f0bca231443c8941006200dc2ca85ad0b62157c25c84c5120e24842314bc19c2a24e2513c861165e231443c8fcf1283246449bc793115524863e68eb90c5d240e74791ca916b1324597488d899a3d323cac3070db91e4e1c38a268d2f070c40f87648c7f0e2465f462f9eda22aa169c03500660c1c18b82d3116d159e01b80330a561404270892e8a07254c00c887885a70acc1694469862e382a16ac2d5126e159c4a042d585aa157c7ea894085ab250423489030b02387c3a78de5116a0ad401a80330de20d242bf83f71242138c35c85030f2a0b522bfc031006e00cc5e0818b18d111a670f874f1bca22d415a8941006200dc21d862f08d21f343df87930d2e18fc2bf86b91d4224822bfc941006a00cc28182d512420d242bf4697806200dc21d862f08d21f343c98e1f0e9e379445a82b5128200d4019869709c60b5449083491d9918be4a0862f0c6a43ec4464de592820db46f24e2186be39d270fc94106be379673a89409b4717f43434d8f853a00f42fe81e90d1e2144608831f0db9363631b85fd1ea535e6018803524c523c613a88f09aab0bec82a4d2981b2082c79e92b88813080c1028081005a1022680c6c307fe195c2c2843d09ca3a0c2484bc59c5e116c5e240138026391a676c0131fb1234e00988d299af004c75e4b9f80262e7a54cc013153130360098c0c9777004c5dd4ccd80264892664c0131cf911ee009847a8abb004c2ae4cc3802646ca0b8c01302e132fe00991c0996b004c8ea4cab802639e2650c01321b5326600991b4982b004c7604c1180263c220b5c01302d5044e00981128ab7004c2ad4179802605e2607c0131e0d2ffe009911a97fb004c737469180261a425fbc01321712f8e00990889787004c7c74ba180263ad25cec0131ef12e1e0098f4490a3004c4284b8580263bea37ac0130de9110600984408897004c2254b81802639fa5bac0131d0100be009802e8107004c0414b2f802639c24a7cb2f129e371c22d8dbc929f117c4a74b2f974e2e9422c8ba0963f116c5c24a9d8d5e1b62513c1f5144d296610582171b0d11466d48da709162ffa04ec09d08a1111e00986b305820afc11d8446944f13b472f9236939f080c80782230db9268635686b121550806333820092ab004c2198ef492a311cc0f491149147011c45146078dc2181a053c211014d252606b8eee928703dc850493181ae1852307c6bf0c1d249635f8d8e82eb01140ba431189760c4214ac3b70529246e1be89a092130e04928410d82620432061c0e5018523e63648d7691e3034487e48df8c9e289a0e3c5692465014e021805282eb071c0ba41678c82059a46cc6e123d5231e1eb9084917318c490c48ada442434a452c21725750436079810c9147037c9664401826203cc291840121d51e468f789ae815f004c1fb84eb08961104057848286df0654034801b06de02da258c61b0c3e12c2149c20b0f220a4a450cb991ab2116c6a6489386fe2962441cb8108ba32fa43dc04f0092356c5f9848b1aa921d617b83a1141121760a081bc8fb7004c3ed484d8a46450a053c24b014e002c0ec4813885e44ac1eb911d0c021904410907c8f8b0344967475381a24b1a39ec13b04da3a42200c73d0f8a02f400684008e0303cc88843d587aa10441f546e58a1e426421786d30da214b41ed82da8b9f173c366c813092117de0098e6f0d0a390a2b6c58b139d154609f91848a0b10642108e2089ff00cc0188b6e862310e432884908557083417d83110ea60492127c27504e63632126cc0517fa09c460541238c6608cc142824e80eb04dc09140738a0a1a5c27f40718026020c783822d0dad00fe00980ed1cde3c1c36b403d8c6e17f42e1403b8026012c7a440398bee1a1a00bc03101ae4482009c013007600f47af803f0ada22b412689550026237c4638381002e23e401c8071114e250c1b186cd0cce36941c685510e0101c62b6824d12aa1b242b6824d12aa005c47c88ad007e2a7444982851292379476b856d002e23e400983630aa100e62b6803b00260d2400b88f9007a3dba00bc56d11be00fc01c803d002e0d241a682631125005e038856d11be231c039801703fa22b41268955114e250c2f9920880e315b445682890506252403a8892807f)))) (q (q (ReplayFast.packedGroup 6 0x4124447400b8e660a3c2ba826d0f4a0b8c08d82c509e619bc28d919d0ace03340758d4713e2323c08887451712342464a8b9b0496002a5c4cc8f006608641868d511a2a322a399c57504da14e439949f18272486c0884733828e403428bc4eb02510a3e29c828e85bb0ef416e42918522326a1efd19d080e0f7c28c42918cea30945bd8c6d187e31ec291824b077a27c2147c26d09a615d408d8d35032a34fc22987a505c60da41b182c509e6145c6a3828f01ba0a4406c828d172e2df45c9852113e10a3e33a828f1a1232546ab8d6104223ad2147c13905ba0444145828f0e8a1ccc81b8bcd178e2e2475ac415111d351e33a8c3b184a31d45bd8c6d187e037462180430062105429082110e5134fe0a381009a6b15d408d84731ecd1e962ba87a4993719d461d405180c2014464d4d158846223a5bbcc4318ca310c00080871a2a108c5bb4d158082405a64dcc8f02221d14770860901a62d92647c13d0262323a632d1450179310e0998141184126865ec808716f5221614582891109226e893916e8f4b14e43a3c11b0336065c047900d0a361ad4818916e861b011c96542dd8272044474a8f4282030404094426d8cea0a041368d3501ba226c279811b18ba04e41628d3e84db0ee41368135042e046c16284f305ba30ec3a3908085bb0b141368135042e3d0c3af87a3062509b61dc87a5023615d418686b5057a0b7480689a10a7604ec0948c95193609b47a149a1a1ae3092186c30d02363e8c177430d842e0b14279830d02763ad408887410e861cdc3ae8f43192a345417b8d471bbe33744d081a91d82310a4d0c5751341310e0d4918b17e90c362ba821702360b146218c251876037409f830d05ee31946ef8c2b1d7a26864d0901320193af606e81a91d9a2f626efc19f1d911e9608d82c509e61e9469a8c5d1bbe037409c83b11a7f44bc08847a582360b142798d3f1d7a1e9409a82171dae3ad484082fb0e8634543ae8f429daf085c6218c3b05f63c2a3d2c7a51cc13b3613991508f4b0b1410b8d3f1d7a3b3409d84f302221d1e3a387a506253b3685d811b184a04b46218d3f0502067c1e38c6504e22822760c0d317e93af608d8ebc979719e45e54ebd9f460bca638c67918e1282617b8a08943b056c50e4eb58276429c0884eb388324552750c2e10d6d3a7e12e91ec87ab423c1ea4e91827e3ee2743d019005d3a0e1ba929a801309cc0044401891e1002740c3bb077a3112609c133026230ba5e2c45d08b6304a5dec4b9177a2f1470e4bbd88ba11645de45098d6e14248fd41dd891e077273fc3fd09210fb61f6802e91e71abc4794e7d8d5e1b5c2ff8601010539e618b83ca9ce313947d692aa9cdf03a49594907920e136426d8851165e0a841e740138092004a0eec0cf0801002e08687450e661db40ef81dd00be002c05148818826220212cc2590397072c0f74e5f80864a62297c1410a5d39660738049029e1f6a723c0ed0d0a10d426e482381e6438228bc407233a13a428b42239f46088c4114e4380fa496a712c5c9237e00a40e690668fdb0ffc41e87ed1d45387e8be87d29af3161c4124d73804a35e26a5cd4b08be2e524a1cf931286102a5dbcd73176e092c6d84a778d821af435f8a76999346e46644de581ca020a34dc2f90d3535e601182c299f30fec7f44ce7809a088c0414cbf8566389250bc943238e0fe450b4bc1827e2292551c23524c1288e32986510c9a288a52dc4cf0992020a25bc61f0c36012402784b69483086c09f8edf062528ce03d80810551289e51386790cea33e2513cce30ce6339a50fc6751b91260e0ce819292d7260c1c3896a86031b041804a17839a17224a3c5e50f29250e015802d05850a4e20882929283031c0d9492389e242ca490ca410566296a48cc6071009241e26d84d9165e1b7434283ce91bb0c5c6fd48c5842e4b2245bc43b0a9d01de03b832086830b040b783408ba719642e948ab83fa08848cb48918b1a330a346c4b10d1921e61b18e5c90c319543278a3290470bac15d81fc8c1b11cc1fc4609806203647704533826e14ca246c5b507fe208a141c60d0c12494a0adc89314120e0c507412181ee056a007c00f05160a1450b400f95460a0c50f40098416003c39d80bb0012002c09040bf891a02fa427c0cf2442488a3f9c38520a51fae36585f30dad1f8e365892b0bea0fec36a852b0a49139e32a84e68123024405b435986b246b411d82b92062190c0f6817f04d51f4637092788f9b02d49008fee8f2f0bec4a147838d921b623bfc5fd204518be07584dc8acf10b426e4503844e0c82280c4db0b6513461c786630b2e1c1a0b8cf3702e10b4e1be923a82e30b4c16a88f710c2140c2958539124624bc3618171128e3634606891912a60ffc2c58ea30fe621644ad88aa88cb136c14f868e88c718f426888d31ea505c629c852b11ee1dfc448892f0a72248c29582d50a021f340b88463123105c616a892f0d8614e4491852b10c20ffc23289070c9218bc2b387e70fc220543f5884b1d4617942c585850b86254c43c893903ca05c2317c92310c21ae408988b68a03138401b80330f7e3ae428086b90c5e22dc48c92b120451dfe491892f05aa1b0c47b846312320ffc3cb877f0f061fbc3e88ea308ca16144838879241a24e23cbc6331af222aa281c2d30a05118e74584628a07) (q (ReplayFast.packedGroup 6 0x10bc9018ff30b861adc6128fff1fc511162229174813b0b3c04e439f873e2f9439c4c2b8086331a4a4c949226d30a686883411d0d09e613c8d849813156c1764a6581f24992167ca65059e0b2c6b54401981238147008cb70802317a60fcd9f1aaa36125cac839183e343c66d8d211a522e52004c2fb0011282613c8a088223010c0884bd596ee2f5478f4c27885e0f6c2964c25889a2e8a610c149020108065ea8e3a839307241004c1f82e2405a600c22d12e10aae29182aa875b08944b8424f849e09321d5c3ad07552e9644d8dc9189e300c5d28dc103ba329a5fac38d03692fbe30f901497db186c9264be188962f822b5c38f037104c62b58130881b10a42064be5876e0e946f0491b9236262c1bc899697c346640174a67802a449c0be4a659ada36541668c4694c744a435b4a6194ce29945318d0114c12f7e6008daf22be33825eecc4f059636725edc03317b304e480b4bd5883a105c70d4b6f827204fc5b74257827204fc62c4247848e09bc12b4bd39cce3a540494bd1832a09840cb4905985e241468b4bcd9ab62fb42478d4e978f18cc8844bc1944a28bc51a8d0114612ea609f9134972f00945cb4b73806600dc0188b72907320e45d44bab9c6210447134111808e0442098c131183a04d4618483981ba20e25d4c83901c203645ca4ba3804e47ca5b1caa509762aaa282c4130a090be65b18213043635f217bc2f71bc232e417d8d8a85ef0be465882f7193d0be617c82ff1b0d1676878859d21d92e6e8f68e9f200d2e5e014817c9727022c63245db830a05fc2ed4b7f81be010c099916322ad1d06021874121022dfc5e08c6b0822319a5c4cc4b188a3104106916296cb345c6438d0b21e630ba1d8c04316c90eb61d68dd907623672309c2890c250eae6908d2f075634ea5bbc0df037a1d7c3b08727114614125b3c03701be2dda4f8c04316cd146606e8518867b0d5c19e819685230a4428c45db8bb627c25bfcc2918b6213462b47418e82309c6298c4d189e037c4264741a10203cc3a091010e96037c4208dc10a4637222b5c1390ad50a46070829096fb02c40414b7ba26200b40e4907c9137226c20c84211b7d2dde20c901696df311433b8c5c875b0eb41db8da896db35cc0be4b6982d200ba5b3c047008a32725b2c04500822f725b1cd71042a37da4f6c04313d92866026821f0105176e2ed82cb059a340a4f8cc3318620b2461649ef80822f8243cc8790d5e40924f6c04117b5002e2ba800a827702540d1817c826304ec09c81311911268620c83ea912b22546274971809237924aec04d0105226e6e5841d1b750c3e17d830e912b36746538d551b05223e3398cac910f089411582f2910b300c3398c0690eb2eac3398ba490472dfc5d48ba30a46208a41cc83901ae037c5d248399716036c690443188622f9c0678b8a8e8f1d1c41c80db01aa2d9241ccb95019e2fb23a3c0d701be03445b447399b3a0e846d84733898a4a02358c66f054d15ae09f8133183d146e02480e30105146682f905b1805002e29c800a89d734843398d2689d331543398c4e8017002c08d90930da910c606b80d116cd02766208c45189230bc44288748017002c1b4809d0da6409a04ec11b201a146c35a85bf05e1002e3378519054e046c443831b0da64034275851b086215ac953822f00160b1427985ad0b66160c3a3873306b6065439c809d1cee0e440be9127019a26bc8fa8c4913e2346a04ecf8d09d216ec25c86b101391dae4ac866d8e1623f204ec8df0bca19bc2f988390cda02743b5862d0e1608c45728ad7160a123458848878a72046c84986d88a33046c1b183171cba0bcc35a85bf0a312216620827917a51e9653b86fa884b25c4142895c8017002c21286d30aea0c5c953866f0b661d1c1b48f948ed72ad45608aab157a2a9435f84391ee6173a39cca5b0b2a006c0be473381d6226a394c6331129109629c84248bbb1874314848089ff221444e8285110d0ece1d98f90884b046c7e386d887bf04e464742dd99024ae45c1429181a62fb2007c00f051f27b425d89ee801f19bc142800f09762862146c04f084a020a136c0230251002e005811b09e619d46ae82c505ba31c20efc24b015104460208bde801714e4005405181a603645b2400b801615d413687a505ae0b8c08d82c509e63f1c80684eb0b86186c31091a3051a0654148828f00660b74088805f00a1044664781110e8a1db45c4821903be223c2118b970ed634120efcb7d190a092c0ef428f851e13fc6168c1d186e2dbc61d82150496077c0218423026e036482c42918092025424f844b0bba403c0e9428f988603742438d4709360a3c10c829100860f7c5ea8b6317ae108c018851f0e510f7e10c8c4301ba2ddc0de8289247a1d6a148cc4318422db45e881bd084600c40208ee2851f03745bd8c3f17b22684125873922750a36136800b099e15d480684eb23461e94171811b0a3613147e3848706d20b142798185016e41ac8528085051e0b7464781110e821d1439b876d052208641ef80d3051a077c5f243df890e02f45f78bdb209e2f92148ccdd17ea034c82e428f99360a3c4a69118851f037433a8c2b184a31d49608c6c801709b43d282e306d20d8c08d82c509e619bc2ba828f0e66002c21985a507be137406680eb05220b7433a8b899a1232545cd82110496) (ReplayFast.packedGroup 6 0x16942cb858f0d9200543738337027611148f8413b8b2e00542c78337174616840cd813b0da614e49018553077e0e422a9cfc323490cde09d85a1033616942cb80150b263f143a386d30b421b24373866f066a0cdc77c91a5081a186c84886ed0d6e141c1ae8357054e13ac43a8553073e0ea41de8c071b61154e1538aa51f2a253a09dc5390b4216942cb858f0d920054373813b0c361bfc84885531746066c90186671bf60d9471246678b4200542c785970aa614e42d2813b21222e8c90185931f8a199c30d86ed0dfe150429f86c9224614ac33786fd054e03bc36b8ce718aa0b7a37ec5390b42165c00a858f0aa6066c36486e706d21b5c0838b6d05ee42ca2a9c5a10336005419b86c90b2e164c09d86670b42186c37685830dce14ac36b85e52166137c3f8439f877a226a09dc5a10336469400a83350d921b5c29c85970b1e1b9c08382f721660e7c29c8597002a469419a86c90dce041c36b82f7216619bc2a982a70b2e00542c785a502fa469409d801b0a8203bc73e45538dce1b2436b80150b2e14e48d28335020e163c5d185a50b4205f42229203200e16f404d432b8ca608cc33d8831105e1ea43c3832b04f62d643a7439f86c62db217bc55323850b7e17b839f14c1074633c8d171a162f9c68d83a3141103f61e0819a802b03f42c785970b4a168400a81d10dfa0b7a1edcb771e3e2f545d542df8a721b9c7cf875712060b7c059887d0c022e1a16fce8f08fa066416f86b707b613c23abc5390dce13a22cec53922ba0b6c48184f1063200845c344e98c82170c7478451a1321b5a0e8c597002a049c2c980fd1df210342d085a50b2e114c3378f9f234a42442ce818b016a412c08282a71cde0f2a082c3cd084a1e446d48da71a3232942288413243d02b62128f1f027213a200ac5a1032e0414826875701fa02cc1b180b5015a0e7429c86c90b4a163c37386f7002a1bfc1e0888503a21a6e2378158848704c433c824316ce1a6c78f488589d6184e02e85fb8ec614b6415870c802b150429f85390d921b9c33791a50c36476c00a83cf055208b4242c2250b850056369831d165e005401084f10667298c29641598c82483c71241058a821b242cb86e702b23a4c082848482b303f43ab866f016a0a9c2d085930b2e16943ab80fd016602d406286e70c261bfc0628291032e02cc05a85410a7e3e7c21281590da6339c199846f0bf636745fc83bb188d17ee2a0853f19ce1b4c29c85fb135e21f44e58b87188208a4121433386660e42309c2910a8214fc7cf8ef9081a10940ac86d319ce184c1cf8bf88c27056436981310522184c0de875b0e6e2f7c1d489ae82b30a444428a2709d613a407a808b21aa04e416281bd11e61d6c19181588487241460941d1848600b401481d11245304e6438d171a1635546174bf999c6360c6908d9d0f2e329a167c67919b10b261678c45059230f2028c0dd00a123ce479819697c702cc0cc48f3832a02d41b845198c364a1a148c519052119c65fc848b1b0103f629c80fd0d9219c4739858f0b2e16942d0853f0a82065c0cc8b9b179223cc0368bca97371b2436983d1179603a400d8be3173523ce739866f179203a41548b8704ba497c479831705d519c6337858f0b2603f42d081990b0614e42cb85a51cea065c09380a1018a19c44d3c5410a7e268e3648c4e8ce32f2436992bf1826146460b8dc719ee332c1d586712286269c4d589a309c21f2260bc679195233946d58c0502660ed40458c650976268a603c6730cf236fc6e28c17180d317e1de8c4698bb0f341e580e9181d316e1da83af1a2d313e0748eb100da01c2626c07100da0ab2625c6d304f12f2e0748070911f19e4447487590ea19d45e54c498cea333a609cc491ab12f2695f827885d313a433a8c7081fb304c337818f01fa0ba41b18369054d1fc64ec89d1138a19343f842e998261b9c364814d0a72313a07ec5a51826165c09386c90dce14e42c78c4d1896062c0a680fd023a0ba495f8bc898af2ac4552856115712f265e48dc71ab2332c67b8d7b0496468207ec0ff01fa4afc8598278989b14fc36486e718961b9c364818b189a315661989b882eb321c66c8b8b19fe342c07b808902e9313e747811c989b05349018ff300561adc16f811c986719e44a74279986609e2625c36d1205312633c8d22982716847ea8c12988f13ac69086d3077234ba620c673077630fc27d84e90da6311261fcdbf0da63662609c5410a7e16843648c1317a2065407491ed003601c260fc74717322fc46a98d4d1a92305e22d8096982716842d285930b1e165c29c8c131d261b9c95f8c17216a09e260bc6e7216a30ca609c195018a304c95f82791b8e35646378cf70da6146486a8df1183e305a609c9b3182619e42fdd05b0bf631446548d2319ca1b4c86a910d1b3e0bec1668c3b9b0a3e8c6b749b3937a12ec4d94c13a57a26e234dc4131b71184e2758be71a3e321c66c8d1b0da6122c609869b1a2d10963098424986719e42fd42d78d6e1b5c16b8f769833300c33a8c18985b08347594a17942e142260fcfa3059a35ea2fdc6731ba109e66e386751c75093e2fd8082849b093c12682791b652dc61d483bb1b2d13ae6ae84ea9047208c5b84b6589f62d9212cc6410b86487412c846e982f332c6f88d93182e002609a800897cb314460f8ca88e73))) (q (q (ReplayFast.packedGroup 6 0x375c6ea8caf224a377204bc7471a920b0c0ee83af012e023a0eecd331a5a2fa46448c3103ba2e32164cd490e8e025e69b809685872d8c0478bcd1a5e30d41658a44815b16fc05640fd802a40ac0658ea50cde03f4091d08b1c3216ba065c015205602a475280cb07160e347e281230b4e03bc29f8541031215a41e8831d14cd048e00a902b0152032c1c6838b1ce614e4612920303360d940cd83491f66186c7528ff1144616bc25c81c90bca17240ea8bc712d225fc14281230f0a19ea0e4cfc31f65032e00a80a91f66186c0e480cb03121bba065c1c90196005481580a9256e3ecc313861b031209a416186d3084a0a4c4d742c39f66189c30d902b1d4a062413486d3086e19bc0d185410b4e03bc6738f9505262d8c6d48bdd11290a4e62d8f908393072405480152056066c19a82438d924a5a0e4c19b002a3ecc30d86ed205602a419a83710c4e099c7f880cb0452079495b8ea5081a07244f885390b7e2dcc12286c90dce041c36981310bca1bdc29581a302c60b0c35b84f1004216bc5c384b9019a07cc08885db18ae354c6a68bf1052634420f9c13103e606f43ad874b0486315c1dd8e81187e452c651424398a2370c6e78ca90a4621020f9cd231a3a2d9461740cb802a3ecc30d86c9015b032c36b40a9802a3ecc30d8ff11d4a103481586c90cde06540c9857b0ad2169c05683c10152032c73d89c501922f344d783bb13a227542c28df2819312ec4dc40ad832a169c2bd80151fe205c42a0853f032614e47d9861b1d4a103481586c90dce20e4121839d07160e341df8365215a1b5c50b80ad0262339c06489f1138a11540f98bcd17f2296478f841119ea37b466287971b2107ce22a810509762d9c33c8973131e07cc3384243802a3ecc30d86c9019606542d388390af600542a0853f03263ecc313861b1d4a40ac36486e70dae0b3c80982dd04860b7c0568ce7084a0b2216fc8391f66189c30d8267045207241648c5f135d090e0988839002a3fc40b885410a7e3ecc30d8ea5081a0b7c0568ce713e204140de876110fa2e1c10382290486458c45183bb1bcd0b7e313861b048a099c11481c900190b7628485bf06624a8a167c6c90dae06542d388390af600547f881710a82064c7d986270c363a9420686e711f242b41b8824504ce16fc11481c9001a0b2462f8a5913e204c441c8aa5172a35240de875d1e061d0c16e874107ce2efc8778cf0859334846ce83bb17f105f62478c0282230a245e040cb8da63e2a054c5410d92006406580e5013500364f88131020a06f43ad875d0f821d2c781811121ca028c87b80a9001a33bc63f8cf309762202088c6791045041616786791a16345c5c58c2d1a39032e36486e7215a06ca056c0ef019600948df409b8a8214fc626408f9c0210042088dfc802b0054047817f01360054047818301f6053429c811d0d92163c2cb85a508fa11142838fff02f902764f389e3203e27fa04dc015011e05fc00a80ad0b26027400a808f01f6053429c811d0d921b9c337858f0b4a026c18b90c90b39026e04780150a721b9c3648105034e16943a3858f013a1bfc07d814d023a0604164818322461b5c16f82eb0d6a0ae404d817d174616ec042913302220b8495f8df11af638bc6ac8e231c060ebc2088e9085c3163c0d382e08757117422c8b90812f2fac5c780971a710b8695f8c1f05c20e7402e875b0e6e26e45de9117178a2daa170d2bf0f222ed44dc42df834e03ec17086b707c20bdc2de8f84813b0054082808f0a721b9c36481a70b1e1bfc07d814d023a0d6404e4105811e005407d814d0a7204740c086e70d920b240c191230a5619bc77c8703081a189c74683ab0b1e165c2d2853f1cf22e5c5d182f7054e22ac1fc82db05be30cc08243ab8d921c0c1cfc6270c3607b413542c983060604378409b8d6e0ce404d41d18a1e436209dd0a303ca2f82062cc49194d02b62cb85931f890276321809a811f005437386c90b1e165c09d808f23e2005409d866f013a07440c291e51cde02b41c583cc815b164c04e86d30a8214fc09d81d1002a163c2cb86c90dce169429c810701662e0490481710cde06148f28e6f09d60314148912307623e7c16486ff06720cec35b846f09e200840418207135e0e7c05643378ce619e46d642c98d92469430d86271d1a3e2a0e8c09d0da6165c09d8015011e150429f85390b4216942c786c9030a07441c58c5d079a008474f8265a406171a0e8c6f10cde313c5e4409d827600540c2809d07160f2a04ec0150b1e04ec13281850d9214e4373833723ca402c04e82c9002a165c2d281850cde1b242a0853f189e0eac7c88593018a02cc67381d0813b16942c985970276031433786c90a820cdc29f8c4f002a448c132858f0b4214e437380b319ce06148f2900b013a0b2637f833b0d3502768058f9f0a563be48d282df23b616fc33c809c84cb19bc19b858f0b2604ec29c85410a7e00542cb85a50b4206145cd89a720161bc489186c90dce1bdc29585f30c02041c206820304ca1bfc19c833b21660f84316878f0b7a154c7c892bf084a0b245f24553818a0a4409885530bb717ec0e245538bb6291a132c08f20161bc48d290d105be186c3138625067e1ad413285bf07c621f40174265818a09942a98f9103a30ed40e84553801e027604e8a46866f1b2436b413b8b42) (ReplayFast.packedGroup 6 0x5453281cd21da05fc0d941cd802a0034532902b071a3fc40a6852b010a12e410286d30486060407e820302c607343008caa840700547d9800d0cde053430d8a65010a081412181810da603f45f684330dda40ac1c68ff1081a137403c85390406058c62b8f951952348c6e18dcf1b3e361409982aa848706cc3008012840b00547d986e7001a1b243378a65010a077407d861b0dae07ce37285c083bb10cc36486e70366039c26e853909d107265e891ec801b00340a486e70d9242b20bec0e9045a0aa412e85c8801b05f42bc800c8193098404fc3c1054d003600a8fb30c3640ac04f80c90cde003407485410a7214fc4d38e730782072405b82a9004a221c88a91be839321f45d0417d802a19bc04280c91d4a003404e86c9205605f41e180b50baa1b5a0bec00d019219bc04284330a82268a051c0a312e905664b1896712c234044b240c9802a027c752800d019210cc075866f09ba169c23985411f3e3ecc312887d17ed0326064839d002a3a9400690ed05221bdc2d7819107a21b4c17484eb0bf6399a064c0151d4a00348768fb30c363fc4206809f0b5e064437789c50af203245e689af077a37040be8dc8822326944d589ad1a0226a204fc09f002a0034337902b071a1ddc00a800d1d4a43b40d9902b071a1b2404f86e7022211cc07585391f3e072436980b50b36061407e815905e608a447e8b868393027c0068015022211cc0e441cd91ce23b44778d0111d5044600680151d4a43b40d981870109027e006809f0d0643b204fc111002a003405480150cde3a9429f809e822300540068105830e06ca07ec3b3052502a607585ae814725e44bd8d0112ed027e26e85ae813b10cc70c40979b7e19e4713408f81ce1372042c0150b5d003e1c78d770e0e1abc81e400d802a3ecc006800f04ce45fc054400f801a003c2d3819a801f1b9c36480151f66186c29c8097001e023c5b986d3062e19bc04282a7205603f47f88ea5081a403c4f88319058a20e4275887505d204e486a8a27059203bc5c383db09fe01946038ba4811f1b4c2178ff305b2170a042c0151f66025c006839e801f00547d9861b012e003437786c9205603f416286250c4e3a947f88a23081a0dcc33782ed05e61b5c80582b10d6a073415e8fa30452179421b81ed0b7e099c1f1809d071a0f441408e431c32300415487470b5e01a42af802f010a027c0a98f171f1a04c45e382c3011e003c33d81bd106220bc3ae87a90f963c0c08280a30c2e10ec21c832f1511028e23380a304920cbc8bb874e820b257c4cd8aa3131d027600a8fb30c4a3fc4752840d012e003417686b50d921b5c179866f0b7e0f8c13381ed1f46402c81580fd058a0e4415381930336057c2d38c0909fe225414988e50976239a006c09706c61b2400a8fb3012e03f4006853904ce1b9c04e86d306320b8c61382d6813b1b2400a902b1f66025c07e800d1d4a0da42bc819502a6424426b84b90a820d6c7cf826706923fc451183730dae179416782ef056239f4467872909fe0ca4954867a801b025c00a8fb30c3600343698f00801b14e404b836906da2f1c337801506c60a9c1ad8349058a3fc4752840d20560dcc36486e70a561b5c2f28437020a00340a981890592058c2d784b909ba01e4101811103ba07cc7f986b707760ac47ca8bc1065602720f9c051077a07ca0eec66f054e315c7ca8be4822319bc1538f951825003600a8ff102e206542d38569001904161b1835b048500363378015054e20e436480970dae0b1429c8ff11d4a103481583730a56003492b8131112a2964088800f037a1d7c3d1831319d2435462c400f9a5e32346878d55186900362f281310cde0a9c162800d05de0ac415d8205020a0a3c007828b077636846cd8ca3109a337a007c1bd0ebe1e8c3ad87c113e219bc153800f05ba480c1e981dd1b42366c0568ca2851f041414783bb0139041633782a70cf2304a006c1310cde0a9c2df8fa313e204140de875d0ec21d0c00682dd05162e241dd810d19450b760de875d0e861d8433782a7001e2e2474b810d18f9003633782a7001907761898213041a35a46b38c97015b12244404097802a40ac04b80ad05ba0f040ee42dd812e19bc00a8fb3015a0a9c31286c920d203b404d40ad812e02b40eec579033502b60ee8015012e3ecc133902b077e0e34739861b0d9202b42a082cf0b86180443e8caa859f16fc36b42c983463f120eec0151f66077404b826722fe02b20eec0151f66025c0ee82678c4a186c28c85a708fd077600a8fb30c4e186c04b80ad08e21bb48158195066a0dc413386c903b90146028843083bb16fc7c540fd8dce032e0a490ac815b005404b8fb3015315e484840978dce1b2429c80fd002a40ac056838b03ba3ecc30d80a90196025c29f85410ad22e5c8df829b052e299a0eec42f1fe61fa490140ad8cde00548158fb30c36189c05480cb012e4adc8228fc9054e03f47f88ea5081a062413586c9015a15a42bd84a30b4e1d1c29581dd05920ed44d689a9134a26ac0648d008593023c161c0c9138907766a481dd05860ebc4d742c38e8e0b2404740978cde005475280fd0b4e40ac05480cb09464adc7d986270c363fc420686c90dee0e3482282a70e8e3f2409881890af609ac0568097037a1d6c3b187c110560b0c04783b50e190b0e5b183bb076a)) (q (ReplayFast.packedGroup 6 0x2aba3d3c6cb0be605523cbd20b0f231a5446c432d8d2a0cb23c3c6bf0b0e3f023c2cab10e162bda2a8c75b0aa11df647e87778e16252a3abca3b14721c2c50d4747969a0e7a3a0cf311efa2c420dcc1b9020206da37ecb0b0dfa2ae21b0c3611742074239cc7eb0e9d1ca60a390ac82b7224c503815a8a9b0de40ad432d8d461a74352832d0a991c1e37182b50d72418a381ceb71451184e2f986131fd11bfe3858ab486ef1e9c1bb922d22811bf63858b088ddf1c2c54146e7880e3fa2057c649015d1a8692c8eea8d371b1c0fa837b1de213b2349c66923ad19c621e8eab2555199e42a8853205a181a1f1c4e107c518a61ff8248865b1b8c1964623928e477a30fc9090772229a30bc4e1210d184e8ce90d88c1b1b2c34945fb887a200a1f1c6b907c5176e1c48db48b9f0c24159837b23bd172636382b7107d0b261c282c9108516763f98e5507d90cd619a8392857f0ee47c0423f847e0afc0e9400981a600222cdc61f0c4a1a1a259c6230c5212ca2b6c2ed0aa71abc36b450d8d5a1b5a24bc497251114264a6926e8a0b09841ef8c3683e707cc4b78e8312d913fe08c811b06410bde6988c39059a341a084c10905ed13c611381ee87b310b41ec447f88fe261a274c91b02b626c224ece9f04ba00948b2447f92d20d3c4cf4471832e29941b6446f822e180c37a42cf859e2482233c4e5116d115e796905c88ab2cbc1e8445185360f32222c423082e38ca0ddc133037510c6356851287db0e14756423d8c922fbc7678483047a08e41f64425a0d606c2206cadb081a28aa0f0c1e105d510365748a730f262bca204c0b101dd10066488d530a42357a1f1c2b5069647721edc11d17850b7618d82dc87a7181418c86dc876741147e443b181a22e4a048c0eb01210eae21e880324f50e7e51d8f1b153d0a5614a80dd1e210db61c481b48673105c20e8e1c86670ccc69180d917310cce06e80d7174d08062828200825f04bc6a2432b8092013c257429985320a7c04143299efe36841dd8d2485a71b0416942e18c6a081216fc5fd1f150b7618c808285af17cc86c42cf856e0ad451e42c99caa1fca161c65b0c6a08d486086a11de61a747b442bd95360e0c53f42bb88264532156c15b14d62872147c08b051d0aae3e08404818b223c062429381ee4382148c289114d0a3e06f88ac848704e412140db81b648aa007c597001d077e06c81de817f035405f426b8b1215b2133c20920e9098609c8c4284af10b43064251841241fa00ac6010029000e09b8002807f10cc01f42498cae173a121c0d722c108161bd91aa82d718ac0b542038e9621020f9c37b06ee262a0f4c7e90665079e0238c2a83bb180436b41cd885e45c20bec5d708110486045812082eb0edc10b8ba882b3374c50f8e3c824710842f5411181a2037460240c996f2459c5eb40a996de095a04ec09d1141028e5d6845d08be37a204ec3ab1a95026e04d80df01ba372204dcd2501c2356a047c13f026632ca042c339073500560f490a2801b0054752800c80e710cc047400d801a01cc0c68015205619bc0428073134e0f0c7d9861b01d21b2436b817d0b5e11cc2b34073802a3fc481580850cde0034064809b01520e2c1e18fb30dce1b2428685790c36063c37786270abe0a04085852b0dae17942b4809d022217240ea8bc71f1a288c03982c30cf6028c0ac8831105e08cc4dc877d04a2115c8bb89d882232f1c2f2855f07ca01ce51181230cf620cc41887bf1d721f2c0398111117226f2091c9b300e61f9c40a8111097626444e18f6d12e904464c789731eda26da04ec09d04d502a67d9818f0c4e186c153826b054e1b24373850d013b07b4481409b810a00547d9862720561b24337809b07820f0c2d786d7013a175428c85bf1069026e3378015010a3ecc312861b0d92048c24084d7013502160068175031a1b9c00681750316053404283d103a2457429c811c810b1b9c00686c9002a3ecc0ba818b019218947f8852b02fe02a404285590972167407e811082eb0324364800d0dce05d4286818f039a074448141cd801a005428681831f661b9c364862712063f2c94b4175801a032400a8fb30d923fc40a686e70a5605d407d81810a7204740e88085039a12e428c86e501fa04440b6929683a30c5c1e841cd801a05d407d814d002a3fc40648539023a3ecc30d86c9030214ac3378085097210cc26e807900d2073436980fd03a217240f38ca10221074690191fb1ffe30920e6cfb30c4e186c37386c9030209a439c85c082eb003406480150d921b9c29c819912060d6c1b19296819300547d986270c3640ac006814d0cde0e345328175054e422c0648183031e063413583ad03650326815838d054e3ecc31381cd0192127441a8122839b40ac1c681cd045a49cc15641cda0560e341538fb30c4e186c36481cd01f606040e8845104d507367d9902b071a29940ee9091024505d6006801514ca40ac1c68fb30c361b247f8840d0dce1bdc33781cd0a1a060c0c786ef031a2fb42d381f30da6240c11181751f2a03f441c8bf90c26321c5c58d1d1a3e3494291845b0f6905d600a8fb3001a1b2437381cd031e19bc286857903e61b4c4818223058a060c532818d17da186c377902b071a1bdc90185bf07a63e5407e861302e907ce00680151f661b9c364861b0dae45740f941cd801a) (ReplayFast.packedGroup 6 0xa243c48b110d960b6c57284bb10060ddc0aa8fd285b72b0451d82890ca618c42ca8fcf0b62425425c8b3b0e42200a161c589069e0b0a141c2830c5615a42bd81510aea15e42af87470c9e1c6c271846114da2a1c56586c1056e161c91d86fb1586199c2ca82db1491118638d84e30e8e193c7c187cb0f9229e45178a4f0d821ae4230923b15fe2b7445a860c8f93237481483e506e629dc2d885831f811c6e5628a7314562ba454886c109ca161c7ce871b0fe50a0e31581510af615d42bc85690abe0e7c51d8b0515022be42718ad71f060a0c3e78ae50b6222d41f286dd14ae1ae423085f3162118ae2b4857b02a21f2437e81510f9215ec2ba85790c562b5457b8abf162629fc1be8799947219743c38b008c57157c2bd85790aea05443e485691f0618ac440855f0af615e42ba81510f9215a47c1862b0f0a1c2c44d87cb156918ae57c8ad7160a0c1454087cf0b620a0c5728fcf0f3218ac35c8a5685072a04363863108764aac2c282828f3312e43638ac114760a2432984e31f9e18ac84a8a57056614c458886cb100620043cc8819104a410428f8b3e900718c43f3c82f12751f3e54086c70c6210ec2c18595104a2b94141c807110a1f5c1418b108f9315d413641558be6190c0aa47a782c20db41ab83891cca176c91a472d94ca0bb2334c585156d18ae26482b906b60b7417682eb0dba045c1148a5a85b70f942d8426d8dd605841ab8845071239941e583cd0d5e1ad41608e6f05b6064a0a8c5690af627540a8857b13ba15e42bd855f04da27444dc8e8b138a161477488070fae259c188462386ca2fb20a8c57b0ad205444ea459f8fde3f822b5c16516d111861598623197d05462b485750af215ec0a88461137227744e5864f132a267c360838312363f02230c57b13c10f961b1831710f2074436e811717f905460a8857b11e50a0e67c83108463190c3d341518ad215e42bd855f04620544136828313710b5e1c38fc085070b5c48d86b909c60f944c986c105660a0c4be8fc087cb193c4ca89d10fce25fa16bc96b130a1f2c527426d8aea15ec4e541518af226ec2bd85750ad23e0c11889cd04da0d5c2af856b0b6212e44c482d7138e133c2648b2f153a0f2c1e88fcd1742060c6ef815085af1ae42718825100a1fbc16b8993160641443638b0e85af209440387e50f9e10ec271823b0c621f2423080a107ca167c16b862a8b3f201c3f2864d0b3d18ae51b86530b3f190c86c882304d115ae2bd85750ad23e0c11889cd04da167c2b586691da915ae4c489970d72160c412880509c641444ed426d8af615e42ba8231139a0d5c2b48f830ad616c42de831f063a296c4e3826c8b7b200c1e8456b8b0609b64ef8bc715ae138c21d8825100a1c7451d856b04da26222b5c825100a138c54087ef160a1b1c7f0426d8d722c44828872d046627a2118c3570dd615a42bd8f830aea15e415c8879204a2484814831703a2060c08b86bb217a0dcc36e8281235a0d142de85e517fa08c4313862b22f216c42c1859f04da21847228af31f822b4a136c58313be2f1c13689bb0876209438e89810e5a276a136cac7145a29d457a843b0f1105be1c681b912e646041368bf4801f165c1c7800f225a05bc4b99293025215aa4bbc6551f8125d627182831f8124ee49d86d48e5b16d432c872c92e702548c049479c8e251a4b6ca3116120a2455c496787f60ffc7f489d88c531b0c314496584d627024b1c0e71f6d25862c489c492bf08dc7d747959eda07d42f28795060117c631d85f0929f1c2c55c494d8c9e1954586494787861b72491c6210c4e1a1a34fc6350d3d23ce4f088f313b9203e40787fa92430d4c73c4173a1a205ca48dc9d10b0e2752482c90513c124663618884920b27144e8897f132a1e4c4ec48f38e1626ba477c88115ad130e21084c2892f125c257446d8ae223ba187c3bd16e104d609a830e888f18f422343d988da0f62305c1331cbd0a0e305828291df190454c417581ba05d246cc5851ce10c3e106830e85570aac38b48cf81da10cc60748b98a72472a45bc58b0b0e2442456c1ad218922ae838906d20dd1d1e59a87471e65228e35790ac83e707cc4c68e831331130620984031fd6130219bc3371c0e19d46d44173985205cc017433f950a0cfa2d4c4732255120626685a887bf42742408b85068d098613083de8cef31e471f84f91c59000e0218002843b08745f88d11192234c40048d228a0b324c6928d331a2600245f943df87be141409b8c1c898719dc261424b849607622fcc24f23ad17062f985c0849f17e4127454d9f4a0c420adc54d02b501de03c80768d370acc184869a894b1b0c25248878c66221a450c9191dd1226e4268ac0912b18dc6d147bf856a1efa449c1f10d250fce2ff83f287eb17fc1fa90d8911f224c44745fb89ca17ea449c5890b0e2a9a447cab3155120f61d48d24860b473456041c183ea0e1c32a85b505661afc0e0883d223e1e6c29183048a6316d415981f506120dec298488784661f4a442c3ff1c3d2206552870b15a91a7e119843d0dc2220434f86a31c9e49ea440c43d0dc23b1491d88070d3a394a426ca1b070e29a241fc37b0cb240820e0c65d070e0acc80e81c09067135431d848090470a0449d48038baa1b723f8c65d06fe3f023f3c3870f0d1f2e32787868f7f08d494847b58e16))))) (q (q (q (ReplayFast.packedGroup 6 0x15d493f8ba082d70d7411d883503ca05aa0b2c2c102ca3f320b5c35d02d61e3c05a85790a3206641f7856a8ce33cdc52346598afa2e8411e46478b4205ba31dc6850b650b7e31b82de8c3f433433186c91f0e169444a45f195f2139c57944c78d8a187a242c5fd09aa131c76d85f11f3e12142cdc935115e256448e89450f262322242d26b09aa166c2bc883301d216cc31d8485170d16ae2d583d08c57010406b80311e3d16f61d28275236111c61e184710b7a0a5c14d8b870f05187e32c81f51d7516f623883c307820e3430f816f0b79187e7398541001a14fc37a89dc8c2f28cc70c45d1801a1b622dec5bd0b6516ae15182a1170e05bc2de8b9c8b3305bc2d64471871a0e2c43383c307820e3423885319ce62322238c8630d9208dc29886c503ea1964238878b1d7217442f286d68a63178c43944ad81e613ec087448d82de16aa238c3cb07a20dcc7b2446f83d600f2230c6e31d510d7e1af8ee688ab11545668461159211bc7398aca88df1c2c550446185ca2b2a22ac45513690f961f285750f4d11562cb90cd1592111e006800f801e39da204c59720550fe60b18598855b16d4361861710950a761568a5f05390ee63ff9222861f0c3c1dc83a3074e345a1dcc30f1a560ee468d4269853218f411d835d235209a41148b7c87cb0d5c0b08470875f425c205429d82b60a741564137826e03cc42084f70e990dde21b859b09590dd61e584a307a10b860c481b685b70f0c3f542c387fe2362135c9c712ca271c1358587137d0a465578aeb15ce29c456c8703151d05be0a88c0d02ab15ec0aa89e10af615a40aa8b0b0af215d40a8855f0586223457282db02de2b0454082e1153e46bc14842e190163bcc775877f14050b0e2ba857b02aa2be452b86b90ad22c2c2718f8302a2157c4468ae50586201416dd2ab16090b0e52b8a8120a2222458841558aea15ec16189cb0af615d41618a7302aa2ac42b481510abe2bbc4468adb05a6419457442c38af60b0c4ca857b02aa0b0c17086c102a215e42af82db09c648ec4448d8d12c22b0c4bb8ae085c30df44d742db86ea0b0e0aa81510ad215d42bc857b0abe0b0c53d888d14de162491f880b0e3a3bcc42c82db111229f42738373205e3c9a16dca3f05b60b841b98efd05210b86273888914f90b6e5348a5d0c8e282a161c2c309c61b040aa81510ad215e42bd855f111a0b6c170902f06e649c41d742e18abe15ec2b4815102aa0b0c4468f8309c61b041bb923b05c2292a1bbc37d10990b8635c84e30d82118491d8a250a62222457042db89c61b04793923b15862224570865506ed0b0e0aa81510ad215e42bd8acf15723e0c4468adf08720b0c16d8a51235e22244fe8a3105c22c1a16dc88d15721b0451882db1e0a256a16dc2b306fa1b0442b8855102a1e747ad879503e23d5458342c395720df44448b07152e2ae41c98a31139e07d468683b50c3d05562ba857b0586272c2bd857514e615e4562856915de05442af82db111a2a4456d81550706196c2c48a2b0d3e27e2161c57b058626542bd857902a20b0c1f283f9137225fc16bc6c10cba0b5a1fcc583211a25821f2c2c306eb15a42bd89d485870544446857905b615a42bd855f02aa1d1c161816f87ca05bc2d842c386ea29745378a3f14f629b416189e686eb49c4360837509c60ebe91d8ac306ef3c147e0437595be2a5c4fe8a511fda2bea16dc3570dd622340b08389108a0d0c1e683cb0d5e440c39481b0853b28341ba8a1482ab0a7476c836502aa0f443478f7b063e1024469416f86c605ba148cf4f05b610b426d829085b722542fe8c630c4e463c36e844f00ee0a467a7803d0bfa0fe436e802d05ba13c2102c447207d05be18b887903a211bc3484155920e133426d84d9128e11520a8c15102aa003e2cb85690af215ec0b7820515722c2453d8ff10b6228c44b68b07001e0a4454b42058af215d42bd855f02de165c74588f91fe2081453f8a39157e2b8c54d8b0d1d6e2c02102c5971f66192c7f8816f1d1623e416d820514da2a1c5108ad305120a4614883af0f3d081647c85971fe240ac1b9816f1d163ecc32582db091a138c2d884b9139e3a6c36486e1087618c4102837723ce282c5378a7d046e45ec3f343778dc223e42cb8ff102de16c47458e9b139e40ac1b98fb30c960b6c24684e3087618c410284b90d9218ac14482370f122b8436a85e50cf620c44178e4d06ee0ed4592462b8876165c2d884b91d163fc43648a350d8a1b542f28a25146a28bc9528585049108165098a5d0e9e0a242da81f50d8a081468592b513d60ed452183691afd12363708ac514e628ac5488af3087618c4144929c85b71b845528a8314362aac55e8631046e16d43388ab4857b16d4950416f8b2e0e342d8866b252605ba0aac1510ad215ec3158155161215a42bd8b0b152e3e0c4a7857b0ad215e4567857515de28c457d84e114f60e0c3608237057a2b7c7829237091a21542cf8b06857b13842ca88b50b621b741f28a510d7207042f98b068507161c6bc86bf0e3a21643f98a3882ab15ec0aa8b130c560af42ba8af70af21e6456a41558af60a0c31585790aea05442b48f8302aa0b6c440446194d23bdc55542db8af618ac14185790aea05442b48f8302aa1e1479387cb0dfd05561c98a9f15822b5c540839f147608dc21d86310ca6) (q (ReplayFast.packedGroup 6 0x3e7c47e404d86be012402581b306ce21a200ec00f0492007448e857b02ad00760df800f099a00742bd877c803b003c26284cd049201b41af806b003a0dac026811d06de065a1b5c00f099a1df40df4249837e003c2d18249099a13143be801b80da0d7c007806b003a006c57e9005023a156c0ca4249801e168c7ea891c83ff06fc2c1868503fd013e027892b070224d2036c00f06d613542668fa90aea06fc25c806b009e01b41cb85391256247448586ab023624d47be843907fe162c1bd824887b715d408d83978a72424c7c3436b9f5206fc3bb8fa906d50d7e1af839711f90dae1b588f486f7179419086dc86d719b40df435f86be157c1ed836b06f50136007806900de19140269254871b161c2c4890e86f724d41bd816110f90dee1ed837b0d0a21f21bdc1bf02a6003c1bd88b707190f6e0a981bf0b060d9c2ca816302c20e5c49a838d91c20de449e838d12390e5e1af855f1fa90e362fd923687031a7c48e437b899a1dda1b3c37b037d0d7e0df835f07020d9c2c8837b8e1621dc172887c86cf0e041af800f0b46054c0df837b10e216540b0891111ae24a41bc861906cd0dee035806900da01bc1c6837b14cd0e361c0800f06be16942d18153037e16540d38161071a214c76185490a96243a1c6c1bf009e012c1c688d111aa10041d49236871b06fc027804b06f2384c65d8e0d0e16148449682e512690e061af8153037e21a42ca816302c2239c47688cd11d6196c38d892486bf06fc1af886907020dfc431438186be06fc37b838110e205b42b48397009e012c70b8cbb1c1a148c437438186be054c43781bf001e1afc27289252476193c43684cd10ed0d7e0a981bf001e47240b1816106e60d7c46b88d50d7e1394492923b0c9e234426688da86bf47240b1815306be15ec1b981bf127a24d430782b711910d7e8e4837306be0dac0df893d0f5e24d21b5c157001d0d7e8e4837306be0d9e4769047200622cc445836b12790d7e0df800f02ae24d42c3860f1012358c15b83b5117d0a960bf924a837f06fc00782a50c3e01a4037894b1d16003426e85790e050cae2b48556854b0b94007806900de0a947cf84dc854b15ec2c9912d0d063eec37841bf9e6e25620abc06900de3cec3768f9f009b12dc26e40218b6a2214414400f837e003c010804d1e6e1daa026cf371295008601081bf003e252a010c00f037e0cac00f887d02ae14f401085790ad20a948e4804d12b10a96027804910fa3c941b98959054a3c1443d891c8043007c29e887d009e0124792815700420d8c1b2835f12b10cae0df800f073a01743b1882b0a7a007c43e804f00923c940ab839d06560d8c1b2870d06bf24d448e88e1115e1afc2c586588657007c43e804f00923c940ab80690036012c010855f0af215a41af837311be0cac4a0815306ce24d4492893c86cf0e74386432b873a0caa1afc87d073a4724195c70d009b0a94298838311c1008600f887d009e0124792806b009a00742d985af004204740cb81a707961b4c36885e10b350086034806d03a20aa401081ed0f99008601091f8854b160c327887d121624d449385910d7e3f0449e401f80d601a400e83670af62bf42bb8573200a0f6a007c1bf0dfe007400d801f00420a9448a800d001e21b2152c2a50656178c1af8381127e236c43b838d11ea22a475b88c287030d7c006800f0bc621cc1ff85b10b66160c2c7855f0af221c4955854d10d50d7e496844710dd0a9620488630dfe0a942f1835f10c90cae15285e306560e0447c86ff10c60d7e436835f03ea21ca1c0c38f06f7388443e432b91f22192152c32b054a23e4432837b10d239cc43e432b854a23e443142a586e60a942048862854b0a941c0886506e61022152c3732056165c43341bf892e06fc2578f57009e0124362832b0cca1a3437a82a50ade218c1c38864854b01a403681571dfa0a9237ac6f511c622641c388bc8deb1b14195856f070a0e0c44b46c5923e227c1bf838511ce21b40ab88d0895f125c7ab84ae8adf01ac034806d00de1bd2257c1bf095e247c362856e895f199444a41bf892e06fc17288ae837f06fc1af84af03ea0b94355c04f12562512257c2e511910d7e027804d00921aaa0dfc35f037e22bc4648381095d1c861c284ae86bf1d347ab878306be22741c388be86bf1e0c1bf835f0e411e0e45888ff06f6232a3a6c8af11fa0dec4644721913a22c41bc88988e370e1444e47039cee21f232cc8bb0cb20b22257c8e102ae21f224bc703092e121c172804f1256166a24bc373095e125c2b7891f0e07198c44a456f809e24ac48984e710a63b0c48e8e631e7615bc48644978092013c2fe84968a7b15d429e46ff8b260caa37ac59510fd12be02780490b0612bc362c583219a247c48781ff0b0e1a144884581921624f441289268adf16042b78901104a2442355cbfb1b12122c6c54157871205840ab469f87fe2512342c04900964a3a32cc6ab117519460cc926d0335156e07580b683c300942ad82dd03c1167635c922e8aaf163c2ab44f18ca210e425d849289a72a7c1a58ac087df0adc360859c847b15c41b280b523ca046408a823d0cb2134c1f743d5a1b213c2087c3d5021d12d625a82928cd30bec09990608ad7223c3348aba88af034422b92448a3310d4673428f82720a3a04ac0952105126e24d919c87df) (ReplayFast.packedGroup 6 0x16dc2da8ee10e2e1d843e084050a3a29945aa8b1b035a2d1c1d28e66828700d4061412b87ae10ac2dd812a8003082c000410b80762ce459480dd02722c54032841516960f5c21585bb02562ccc085877122a504ae8a485d7039e0f74316410b8b7216d409540bb80762ce459480dd027216e42da807900fa081c08580bb16ae08bc28c8b4316660edc0e1875b0ee204ae0fc827104e62d1c0d48b188177081c06e813908460004599822116860edc34b86908003037409c85b90b6a000458c81a9168e09c41d281f90ea2070a000c0450b7216d413981f90ee21dd438b873b000202ea085c07d025500ee594803b02862d0c5328b1b03fa2d442d18c21040e0894590810b166107f601d8a65163604e40fe8b5309ee08242298473162e035c4a442098076050c5a18a65163607f45a984f70411083610981db20ee4632104c52b027216dc2da85ad09362d2c20a85350ffa1fd440687c10d22100c5ab84871c8d07f6295816e828708ac34e412d8846203c348408d82de2d4a01dc08d163201045328b1b00662ca45a781fd16a2107c06f803b168604e478e813902861c9c5ab8213018716fc598408d84862c5c5328b1b16522d3c0fe8b51083e037c01d8b43011a030c5a3820d041204b2106c3a1006600a474c8b33008a08345ec424394ca2d3c0508243163213047648192898329944c142439652299458d8243092f121c245919d169510862dc85b7025203c4388915283fb00ec5a18b4f162a052421781fd16ae42d409441fd829204e42dc85b7043610840fe8b31044a007c4b880e916322c5c0208031213e021c388828d81e204a20fec21b184229945908b1b0217443c0ed403b828e08ac0fe849700760a345ab842f16962ca43318b4f01be16dc2da810b162e18ac58c848b0ce61302315d0f1041306ac246410b82162d3c05082091632260c0a38eaf03250826245824283fb2d3c09c80e501d22ca458c8b1704122d4420f81fd0c55082658a90b083fb08ac0a38209166607f4014812884130824107869f8d2a2cc234ec42d01da00ea053c7691e0616a48958b1708a6029a34ac5bf16ad076e2dc82cd03b51a462da821b084617aa346c5b709f20faa345c66d16851a1606f80dd169e2ce410f847a8cdb1b4c5ab4139965204cc58e81390cc7299458d46598b720b1417381db16610c365d98df91b4237bc06c8219061905e60bc85588c8f1a9c1c286a30d2a1a7435292048bc71fac2f983170bc5191639791e282833c7c0a081331db918fe034815100d505ce1a0817289a7134c52b45fb86ae065a2fcc537003d05ee0bd8a15142639cc50782e50bf113be2c8921506be058c78b85ad09de009426d90d7128117e63858a1082f705ec31c896e82f728440068a1302a23f520bcc17b02f117de27085b50d861fb22f1c6cb1fb61fac8e88fe9063a44ac5bd45e19e6e2b1201cc66109b200e22e9c68f0b660a8c15080688b57152434744b188ca06fc92441eb8c0207ac2e1427f95de09fc1728aec84ff09fc5788e730f6909fe4e484b10d0609fa258caed052300342cb857684ff198c72585971d963fc41c7829084f720543c686650d7a1954119838703ea174c7b6827f04f60fec2f280b9050212c4345412582663ca409245a3829211ea2cdc6cb206516661a782c883c33a3c6ff400f801e078211ec00f0479164e00785aa8b03003c323448d801e12322bbc00f0b3105ae007816a82ab003c0aa4269801e09a20a8c00f02a105be007816e840b003c1024173801e05ca2b9c00f119d15be00785f887bf003c1ef424f801e093a1b0c00f06c11576007925c85bb003c16e4299801e0a6209dc00f0275155e0078bca8a9b003c73e454b801e2eea2a4c00f120d14c6007863e896f003c6c744af801e224224bc00f1dc9118e0078462815f003c057447b801e2552038c00f00e100fe007803e88db003c2fb4467801e1f6a225c00f2585111e0078cec8887003c4694441801e110a1cbc00f173d0e36007846c8703003c6664167801e059a1bdc00f08f50dbe007855c86d7003c6614367801e32aa1afc00f193109260078c1483ff003c6084113801e044a0bcc00f02f106fe0078c0e82af003c5ff4083801e2ff2037c00f0d2101b60078ba080d7003c5ce4069801e2e1a027c00f10a1013600784408097003c2254049801e3a22017c00f005d007e0078082803b003c597401b87161c12007c00f009e13140df804d0d7e007c00e801b0092012c457890b0cba1c8437d88531d8601a42ca8685036624f40a9846680d3007c43e404f803e06fc4579271003e013c037800f00d21374026891d037e006c390923710aa1fbc42b887d0fae007c48e81bf009a1afc00e801b001e12e4906893d087a13942488fe10701013e026801f123a06fc00d8721246e215c3eb801d001e12e426a890b0872013c248401f803e006a026c01b003e24d200ec01b037e160c00e8587071a12dc7da8934803b160c00d81bf003a162c0268911096e3ed449e404d8b06006c34281ff096e3ed443e401d8b0624a4342886e8037007400789350af6006c0ab401d801e01340df801d0b1601b41af8049009601ac1b3859103620dcc91b88531d86006c3be84d50b01006e00785a31f3e006a035c04d037e00742c5865b0d7e01b41af8049009623a44348591036223b41b98fc111ca))) (q (q (ReplayFast.packedGroup 6 0x11c5aa851f0175011e0038b4900022c740238b17017614845a580bf09e613dc895847716a502fe00087d9163902ee0008b1d01e63d1c795884109e62d4c0338754808f000458e80f30066010c09c85b90b6e06f43ad874b0e22210404380471631019e0038b4900022c743e3803b169615e48954047800e2d240008b1d0a4212a45a54045969e14ac24680df083e001c5a48001163a011c279852f0a422d2c254919d1632121c02287370eb62172022d05d22760112023c0df083e001c5a48001163a04e40de875b0f8200ec5a5912b08a61f7c243919c808b011c590403b8b6e16d42908404800f01145a885b7000e106c01d4045808a2ca202fcb4303b62cc2022c05f169e000458e8045163603cc00385b70b4e2d4c27d918900c20faa02fc0451636017c5a18b2901be16dc003841907d2116c58b89a109f62d4c0008b1d030e2c8486a910d06162dfa02fcb290cda037c01b8001163a010c09c85b522da081c1078215166642fc5984045800e00dc2db804516ae10741f48b2900be2d0c05d8001163a010c09c85b50ae62ce410c80dd00ce207c05ec6750bd1017e59485b7000e01145ab841d07d2053401b8001163a16d410d80e11672017c5a7843301da11ec50c822516662cc413385eb103e1dea022c14d006e011405e8b4f01062ce405f8b43165203860008b1d008604e445240c383062c8205fc0bd169e16dc003804507d2053423385a701d62d4c22f8b16817b16dc003804500be0fa205dcb4f00bf116c22c8b17031a2d4a022c06500c210642088b4f16962ca4004c43700122c6472c80e7168602343b88550801305340418b39086e000458e80450896339c5a18009166501162dc85b501d62c5c0228b3304e60ee40fc404581d62c5c043817d090e02f436987370aa22d0a003c7bd0f6e1ee43d987790e6e1d743a48b29000e103c03280610836106420e841116a22d3c5ab8b4b008a2ce402f8b1b011a039c0758b19162e488c89d8273090e05f4599405f8e96017a046c001163a16e42da814d0896339c5a181fb1665017e0008b1d21ea043473383090da62d0a022c007083a2d5c20c8b4f08362d443d9874900022c7409c8083029a2c6c25685a716a5001e59487b70e96000458e804516a2017c58d814d000e037406f8685011a2ce45a78b33164215cc3348b42800f00dc3d9804516a2000458e80430272019c0038b39042e0864345400780022c7402181390f6600dc0338207008a2d4402f8b1b029a1ee423d8b4f000e2c644b8843716ae1c8c10a8b331f462cc2003c04516a2017c58d814d0f761cc43db87c1006e024c5a5800701d21c2458b40938b6e16d405d405f965201145a887b90eba017c04940bb8916100a02fcb290f661d243de876f00022c7409c805f01ba035c06f8b39162e2d3c2b9810d095a2d0c1628b5303b611d424e8b308127000430a8b1c808b2ca43d9874900022c740228b1b01e613e48ca408d81ae011e0bf8b16808b1ee43fb81391e7e1edc01b8001163a010c2dc85b709ea2d4c0c18b2101ee1c44044818d162d001e3d987bd00022c7402181390b6a10a466b820700ce03540708b19167230040fb8b56800b2ccc5a18267166100063318005008a2c840ce8b1900022d240038b5108362ca409c868d0f721d74922404580022d240038b5108362ca45328b1b09f21a34847809280770fac27a808c800f00145948001169200dc09c814902022c840038b5503562c6402080d101161082003c14902022c845948a65163604a40788029005600140008b49006e04e40038b4b133a10a42438457163206a48a780c1168e0d041d78b4f003e0a7420c80df040e3c7c02285091665001e09c85b70b6a104408784fb16a6169c5a791e3091243e43ad4005965200148098b50800b049c58d80011692106c27c868d0f661d240498ec91641000601d8b3902722ca40008761230d00060029013000a049c58d8b29006600ec59c813916a200045a581cf218a2d0a000c001169e2d443ee803b167246742438846800b00ec59c8001169e038409c8005033a067c0d08b2916322d1c5aa8275074a451405f400580762ce40008b4f01c204e4590800516aa06ac0d68b2916322d1c1d2914511e1001600080050b061232002cc211642198c0198b29085e052401d8b3900022d3c070813901ea001c002808b01122c6458b81a90a362d1c10383a5202e440420984f310262d2a003c0f5165200cc217814900762ce40008b4f01c204e42dc85b7000e2c648f191010eb613cc3888047008a2d2c599899d102603044ae400780022d3c01d8b3902720a3c2de8b55035a2d1a000cb290cc6001c5a5804700762ce406e800116a2052409c8033017613cc0948101084200ac590825701122c5a05dc149051a4402003c03b167203740008b5121ae231c07880f909e6440458d4001885a00ec59c81391652037405d80c30002049c58d810b028e2d0c10b83b7028a073c5a585a909e608340038b3108461a520e7c0dd008e10544624145885a14ac05d80c30002049c0b7819a828716dc2da84150555042e093801f1d5e03ac0c940c3806600c458d8b17028a03ac00f400180022d5c211803b1672086459480dd039e2d2c1eb8139229e3c8458c4001965200ec59c8b1502160004599812b1696050c0e782110185073e02380dd0272) (ReplayFast.packedGroup 6 0x28637185c8801f00b4007409581a21f62049c78515f101d61db807480cf406c033408d8c220cb2045c6b31145022636f81c0810f138c3334075827e0a52033d057088d01966f18d431aea2ee439e8c6080c701a40aa863b0db9018615082a300c201a40b7806a80c30c7c15081fe80bf292454382c91441016e4f38a5d069e28fa02cc08308f61b7202bc6530c9a28d2023c49921d90116011811c8077223c5564035890e15aa018c1510b59009e18a929505d50026583856115e5001e2ba8e6a800b19bc2b34003808616e42db812101161d62000c00316a2000458e8031000a2c6c07980750e961d6c3aa8139026e41ec5948b5309e606f403080668007001458d80451652002458b80d700062d2c0008b1d027216940de8b550eb6148c1014003800e2d241eb8009162e44cc0008b1d000a2c6c0798003008a010c243849f1632033c04380468013009c0038b49001213cc02280051636000458e85a516522d5429187d9169603447ee849f1631009e00484f3000a038458d4009800a2c6c0008b1d00121f1c3aa8841008a001c5a485a91696000401a8b1c8013001c5a480450b522d2c12b802700122d5c20b8001163a16dc2da8405006b148c02d4009808a001c5a4916f048a03ac0028b1b00022c742df8b3100121db43a2810d059a2d0c0a784668013001458d85b904a2075c5998b75168500160038b49008a10b42dc8035029a143c01d8005162e11cc075805f04ae007c598802b222a472c122902303b21d9c0464005800e2d2401a850f029a011400280091672020c5ab8417118e2d2a004c00500c2001c5a480350a1e000458e800916ae105c5a5912b08a6015c781875d12622ca202bc045014a459c0448b19012a2c82004c03b006a05340038b49008a10b42dc80570e7e002400f808d04521dcc59887690495015e00280610076001c5a480350a1e000c022842d00022c7402185b90b6e1de43b7808d01ce2ca458c808700ae1d6c004873b0e2a03c48e5865916860edc0dd4009806a0014030803b0012011202bc045000e2d24216803b006a1de404680e71632021c3b7850f0006000458e80430b7216dc39b8711244603c413991cb166619641114005807600d40018007169201142168001163a010c09c80570e6e1dc40028b3901b21c94406805916ae0234004c0e716522c64004913b1696123c02dc5a516a9016601d85b50179001601a814d000e2d24022842d00022c742da857301da11ec50c82250009015e01d800300022c7402181390e2e035c594403b800e2d2401a814d008a081c23d8b390432084434f4035808a001c5a48001163a2d440188035162e015c5a985111696105401d87c716521d5414980c2806b00d40188045000e2d240008b1d0b5205fc5a58b291642105425a803a80af157c01a80a100ae2cc402c80571662001c5a48b430d2a00c409c812c80b3426407d819880af001c5a48045085a015c108821316722d0c076855c80af00c409c805716ae108c0968b430ff6000c0038b49008a10b40008b1d008604e47708609019a157459c405780ae2d0c5948031000601140038b4900022c740218139162a035c0a1812516960bec0958b3280af00d40188003000e2d24022842d00022c7402181390296112c0418b29019a2ce40a181bd1696029c3ae4035806204e42798035162e2ca406b81bd0ebe1fe4031403589e600c40008b1d02fe2c84594914300c24b12018c045000e2d2400080931639000e02280071692000458e8033006a00c402c805b00ae2c6c5988b1700be2d4403284f30006024e28f852116aa126c5a54065800e2d240228033163600d45988031162e017c07585b505aa10b44a880490c19017e075842d029a143c4a8801e808b001c5a481390b6a2d3c5948045006a016459891e30ebe1f0c0918694808b2d3c59480df008a2d440038b4900022c7409c85b700ca2d540498b1b01e644040de84f30eb61d743b087c10ed21f74056805e8127019405f81830b5d01960328b17012602fc5a78b29000e2d240228b5100022c7409c8b150a0e16845a9845d23c61d743af819b1e061e8c28780fb2396036c37282c5017609145a18375026a2ce47638b32817701145a88b4f1652037c58a875d0ec23c0c3ee81df09862cc45ab86cf1d4101965a78b29017e001c5a48093008a2d440bf8b1b00022c7407980df0272478c880875d0ec213cc3b487dd01aa017e5a5919d2256121c22987df097e01945ab85bf0da6017a049c0bf169e000458e8b1901f22c6c07980bb010e2c5c0008b1d01e62ca458c8b4f01be001c5a4804516a210bc09c8b1523c644043ad875d09e61f043a1810d058a024c0808b4a8127104c0494101a33a392489590731d0a129c34984791042096207ccb29169e04e40bf8183162e2d4c3229168817f2d3c0008b1d164203dc05f8b19011602ea05fcb21000e2d2407c8089162e02fc2af80d5169612a42d740d5969e2ca409c91e30eb61f042db85b50826035420140bf80022c745a78007169201145a88b530a1611dc0c6912b16362d2c05f85230b422d5207cc001163a03dc02185b90b6e1c4c3ae8b29169e04e48f140e1800241ec58e40d5890e43b205fc5b70b6a0aea022c045165102ee06a80071692000458e8043092e011e2dc85b7151501165a7841f00022c7406f80451636)) (q (ReplayFast.packedGroup 6 0x46c74786b700e204047e5818302da0f8484d808f0dad0406120833b0b4e13542ad819880e3053421982b91ff63a34056810109b601c4221868882031b4436782eb01f21a2207dd02f071e0e2415c86eb0b4e13542278161207e06643108627012103e6076901081eb110c34740f39e6e26ba078cf3711e5038601986dc81bf2b8c3858ae481b705b41b740d582c20662069c2e71fad03060a59206817701841e740638af226e44e889e113aa272c3e589dc80a3246c4f040499e0a030448d404789d6289c174922910e9010e0a885b2806717f4068816f009245cc28a805101a215dc0b7804900c6128401981ab218900ce00b868922e6145401980d10b9a121413080d30086357c6918d65192208640798f411a9a02ec31b80470665010e00b84850086334471f8dcd077a086406e91210176036a021c017090a03546418cfd19ca0ef402184230432441206ac0f521d2035466a8dd11c5a037489591430a4238da06ac42301aa32a46de8533225614846e140d58432037405d8cc1077a4482069cc73187231e46288c2308460ef410c80dd2241018e344804902de45cc28a803301a6018a019c017090a00cc01b817118d244ac49540d381a2136c26c816f0aee00740248017222643140a388ad0c722e04094824d02060d1c14e8c611816350c6758e13027a1d4a031c16f22e6145400b848504c2018c71f8cd51aca31e46e88111077a070c3ad875f0e961fe43808e37225619dc79f8e2c80c705bc00b8063043208541078c3a80c7005c0b780d504c215dc06884850cde018c08880bb01a6464c2e585ed0846036e20e8e2881ab010c4f740d382de044413081e706723b843b080d31e1a461c8dd40d399a2182c6e640bb8cde44ac0f384450bdd018e1308d5f13da348c5f8842301a64564786840122561762024c14b01a207fc113803c802f018c00b85390abe16cc26d84d90c6e3e1c88380492125018e00b85390abe32f47d890930c0a018c08c81fe80c714f400bc0bb002e157c79d848500c6157c79d801701aa4a0c4e540d58abe3cec00b8adb0bfa157c79d801715d2162c24285e108721b7c06d80d515e61b0c2da868f0ba61b7455885410a7e0a6451589f912b618d4729885681b703542af8f3b002e2ba457986c3090a178425c84cd15b610e41ff865701b62be42c58629092217943ea87d70dba1fbc75c88570a5613b42f8852905fe29ca06dc0170abe3cec364929f139503562af8f3b002e2bcc57484850bc2035413f843b01be12e42668adb0b0a0ffc32b8d010c52036c29585e520862be206fc0170abe3cec24280df00c72be436490cd253e018a06fc0170abe3cec53980d504fe014c5588af315d21bdc2c3837d0be2215c42a879d081a28ac379827b149a27e418d846281ab005c2af8f3b0db62be406a840c81b7121400b85e10872157c79d8ae90b16014c55884b909221f5c53988570d3103662c8857680a319fc02840d787360f3a06ac4cd0cca16342138481089a0ddc2054053863e0c7402981ff0da60342047c53f0b9a1214369868f09b6023c5e140c99cf63f447b14053863e07fc2e94051807a089c7a785cd2272225407684d907b2432c16e82550395005e00b848509e63d3c895892b0c3e36342af8f3b00a216444824051890a13cc7a7912b1256187c6c6855f1e76014422a8ac315ae29b4510879315a5014627980c8802f12142798f4f225624ac0b8861f1b1a18dc01e85fd0abe3cec3378053005611342d6852b0b5e136c027820708de20844a89107044a19448e590d7002e065491c8973066a0e7402880c98ac2002457d8b0b14622b7c3c98a7a80a30144279912b13e204c42af8053089a3e0c22a80d50a0a071478f875d0ebe1d8478187a30f860c34064831309fa0b1c56183fd0bee179c71c40d589e6157c2c18ac30b0a162c568844d00a7480c2d640178a82136c26681ff0b4a433406a805304d6005a029c54108861a2412f80a70a7e155435a850d044e2e040e9836a802f121429c8541014e13340ff85a509b6110c06a82071e76005c0c0910b12c6061402892bf00a6358c6e78e4118ee0ef45ed8417083a38ac71a40178a7e029c26d8017032a035c36882dd003a0b7a06bc5a5090a14e42a080a703fe136c22180d50652005c87890131e7604c495f8d6316c2373c7208c771bea334c60d8cfb022205d43e28a4105fa0bd41d888a113a9005e29c84db0a7e1734047818b002d023e36882dd1205005e29c8127014e3cec2d290cd1f06150426d8443090a13340ff80d5040e12e41948fa7257e358c5b08dcf1c822f3c6698c1b19f6023c00b90e521c6213c12383b1083a18d413b89d681ab089401e40a785ca168486685a70abe14e4295848501aa15a40538b0b15f22b5c58284e31f3a20143f78d8d233e2b942528b10814f121429c85410a7e16842d3856901ae318c14c8061219a225401e8627044a029c4b8844f072606e206bc0d50b4e14e4295848513a226e44e589d50d7e209440287ef1b1a467c79c8ea281ab03542b48d8d1e0903562d090cd160a15a458585851b1a2b92068c5b30b0216c2067c3a71079030e8ae86e4817f0ffc3668826817b169c0a840bb8cc21b2c2a540a189c20282056c06106a60742031c58f257d018603084711ead018615082a300c2018a053c1ef005a1712052c747073d) (ReplayFast.packedGroup 6 0x3be48158583052a09dc15d824702da0a3c370843d110d006e47c86c9051e04ac00d80f31e960a540928277087a0aec2c2828d017e091c08c85f32069046647c801b05760a34364828f1e960a540928277087a03cc2c280bf0bbe091a05fc65f104e02fc40b84bb0e3e06a441f816b02d9006e3648f4b11f20a540928277087a0a3c32f838b00360aec0068ef90b06160414685b3048e12e405f407f953a1b5403b807f089605bc0cb404d809a120a017c119016200ba1f4c0612271046e1ab83891a82473a038c35b00e102066658b1f198101ee10c811b040d01ae040807b00d610d481943e181d610cc00e43dd8dd6058406581b287b307e415b820e872f16441cb411d9e6e04721ebcf37129d012679b804880a33cdc02840df9e6e037a1e9cf3711dd0ee679b8f88876f3cdc78c40639e6e018a02bcf3700ad002679b800880b73cdc02d43b19e6e134a1d7cf370e810e9679b875687433cdc48d40939e6e024a1cfcf3711010e3e79b889a860b3cdc182437d9e6e3cd21bbcf3708fd029679b80a486eb3cdc20643719e6e22aa1b7cf3718ad0d4e79b8bc6868f3cdc7e943419e6e44f219dcf3725490ce679b9270866b3cdc93e43319e6e4192196cf371f290cae79b8f8286373cdc79743159e6e3c12189cf371e610c3679b88f686173cdc49c42ff9e6e27ca17ecf3715490bee79b88fa85eb3cdc53e42f19e6e29a2176cf3714b90b9e79b8a7a85cb3cdc53c42d59e6e28c2166cf3714690b1e79b8a1a85873cdc50242bb9e6e274215ccf37145d0aae79b8932854b3cdc49742a39e6e2a32150cf3715b90a5679b89c485273cdc525428f9e6e25fa146cf3713290a0e79b8a9484f73cdc52142779e6e275213acf37152d09ce79b8afa84e33cdc58342679e6e2952130cf3715f1097679b89ca84b33cdc51542579e6e2af212acf371415094679b8a6e849b3cdc540424b9e6e267a123cf3713b1090e79b8a82845f3cdc57042299e6e2aaa111cf371449086e79b8a3a84333cdc58242179e6e2ad210acf37153d084e79b8b1084233cdc580420f9e6e29fa106cf3715c5082e79b8a3884133cdc56042079e6e2b92101cf3715ad07fe79b8b1283fb3cdc55f41fb9e6e280a0fccf37153507de79b8ade83cf3cdc58541df9e6e2c220edcf371571076679b8b0c83af3cdc1b841d19e6e28fa0e7cf3714ad073679b898683973cdc52741c39e6e29420e0cf3713c906f679b8a5283773cdc56141ad9e6e2b520d5cf37144106a679b89b883433cdc567419f9e6e29b20cecf371491064679b8a86831f3cdc569418d9e6e27d20bfcf3713c505f679b89fc82eb3cdc4fd41719e6e27da0b6cf3712d1055679b89ea82a33cdc4ff41499e6e28020a3cf3714e5051679b8af682873cdc558413f9e6e2bca09ecf3715d104e679b8a4c826f3cdc4fc41359e6e2a42097cf3715b504b6281913f03a504ae79b89dc825316b423d85ae824f3cdc8f0412582da0caa091cce70a19048679b89e082373cdc51d8a81104e2c42087ca65036104163c88f9a819f033c09740a9856a4772051c65b021d026e040807909b9017e0518bb11bd5011e2c080470b4e05ba023c0d1014e011a02ec0a702dd011e05e811b0aea15e42bd80430242048c023870b00ba024c4778ab511ee23ec6bc86bf0b0e201c4028dc91a4a026c0ac88150fde12f436981411b421fac24a8abc80bb02f402181230a7e15ec2b4805d0da61b4400e81590092246c78284b301de1ca4082405d8246193c38580bd024215ec2bc855f079e382c1e883730692063c0c88357107201745178a9514f2229c2f18afe80bb1afc2c3892500be34947e08bd318a5011e05e80430aea046c091853f1eea04842bd85690af227845828125008e0e74386881d0eca01745938d2509d6178c2c286d30d9e18045728e0b12863322023c575023602f42bc857b0ad2010c0918f750a7e04844f08125160a2b5c4a989571582011c19480fd0b0a063c0c88ae510724a2c31f82070c0213ac05483bb1e3e12f46ce404795822784369815909d616141da8ae5066e06240c78191008e4a2c12282dd06e1049657c86e90dd609b40b08ac1024a06d4857830e824b09b45608af91f061d5c540812501fa0d6c52b86b90b9e1fac58841258dd61b4c36884eb076a0cdc198881b1fea171a091c57b1626048405e857b0af2157c57b84e315aa010c2958b011af21afc2c388051a4a1fbc29283fb05062a6c09187872476192c4a68ae3039a17cc36591bc82470dcc1d488c1157d04862bd85690dfa048c54b81211461048e13689d4824315a42bd86fd0af229ec2f18b07114e1e7c1a49266823b1bbc54f411b8af615a408e8e8b021a3fc405e855f008614ac0068b01161a2c2408d8ae2823b1604866411b8d860b0a088c82d0f62431a087c235087a1b7c86092431de6214c235410d8b420542025c25d126d00be017804b07e2144c86785f8821702d425540ab82be02aa081c4410ab1022e045872c815b15a41fc84ee80e301c463182b900e202b41a28627112902b62fe861f02c2018403889230159040611984c681f7045c00f40ad87323a32038c071011f0c6c08b900a80e301c41e981fe8107020c36a4071857201c417682f1029e089c0ff4071811e1b2403880fb015a0e62047c14d007e0ae40478fcd04760a92047c6eb0572)))) (q (q (q (ReplayFast.packedGroup 6 0xe0c363923710aa1fbc2528fe103b101667fc8fab03b217944258ed104190066095801900b1016e32b86c7104e07d440888170f521c7c3d083c880b304ac341820d03f208440fe859704163adc7f881d880af0ce437d404b80c2009e02580ed00b2016c1e083c30baa0aa42a980268097028402d847107820f0c02185410a7e0e6c045804b026e160408280570365041602d83c1078603944b8854d004d015e050805b07860f042388059008615041cd804b026e15e42b482db0a7a0dcc14081530946060c72e856d056217940aa8057041e082c79181d880af0ebc1a98057020a04fc0fd821b0202093209fc1a70f5a3bcc40a885b0f4a0c5441d83fb1e490416166813f04e208dc082818e834f0fb4197823502fd05560bd82ed0e9e04040aa4137826e16ba025c0e9009615341754137834e0662050c38900c5016602d847100b20d641cd405b80c60164238806307120f041e18373014206fc02d821505da04d413d86b905061384044873880b70f0c140847100c60e240df8373078202840e6834100b607441a7813702ea1ae427080890fd6049a0e8c3410d8208dc0e587eb024e07d43c9885f0526161c1fc81c2839b018c18d83c3071201841b983c101424a343d6878d039a070413381d1106e1fac0de41cd87820004031831b078611c41c481bf06e602840f98147049a0734110c6bf05c907ce140837307860f04238806307120284453831b000206fc0f986c1039a1fac09f41cda51a1eac383860709be138490a8272814305fc161817b039a09540df90c10002096415c87ab0d7202820f9c7eb0425016614b829b00b107360bd834f02fd06fe29e85d51f61016e1c4805a80b301841e083c30c7e01a42bb859500b2069c38c92928097089402540f181e20e7405f804e81e30e9c1d183a9073a073405f81f30e161be407881bf0b02029c0198d32837f005c6988d23006608ac29f8541037e25c407481b114ca06520f9c0bf073a0c120e6c161017e0e7414e41a98d5e240c54e419b81e6058c0ed417986ca05220b6c59d0289034e00084608103034c0404151850605d41a781ca824f1d3c0de834f02a10486109824d04361e7c10a40f183fe07f41bf820a81a7220c22f84591705013e02780f08193089c069404f8192013c00b812701e605b408c80db0b020b64090856907420ca20b6c01701c21a3c05385a5219a13a41ca8d43077a36ca064c04f090a005c09380f30bfa03842a080a70a7e0a641c881f3017e2d6c0649277024206a4125816d051a0a5419c86a0819314e4242812701e6097409081a905760a3c13b80510d7e1fc2027c485024e03cc027861f024206a415d86df0d7e17f407085390a82029c29f825d053205b4147863506fe1974119878704ee03242248295077210e491b884910ae07c49098f55048d033e85985b2809f049c07985fd002e0384347825f014e1694266804f01b643341108227047e0e64067826b089a05e2093c1270c3e03840308c63021a15243688fa0824f049c08c859306ae046405d861f0735049e0308f9702331b4c01940db857e34c41de8d9e80c7049c29f85410232018c1b081cc80c7049c08c82d900c60e6c1aa828d02420a3c32e82bb0a72097427086b90112091c0cd858301b601420cdc127057614e412e84e105b2048435f806306e61bec2cf88548233046403182d9073504660b68127057614e412e84e105b2048435f806306e60a34147865d06ae092413b83a11f821bec0d4885710aa12143c687ef025620dc7f0824680c7049c08c8921039a018c369903880c7018c03085aa80c70a3c08c828d05b20484093853904ba1ae415d84e10112091c365853f0a820b141f886eb118201b41ab82490796018c0f08e6f033504661478119062e073409386d3063a0c1c125828d05b2048429c80690576097427086b90112091c180834908a20dda180c2b707061b048ee82c90f360ee444983008233092c14683cb06920a3c15d82d902420e0c11b8f6102321eb414a878d102a1fac6c68247249e04aa093c3f1024d0e2e030868e824f0a3416c812107fa091c32a838b0dba274c2f282bb0802139c42b8815024e3ef2200c2d90242014470a83b887170ff41238307062e0734159838b0bca407c147438b862e0734159830705b204841fe82470d7a0384095838b10aa1e74093830087fb1b2c7fb43f1851a0b640908387051d0e2e32786fb0b0615da16cc61f02561b2400686d50c3e04ac00682d90972010a16cc5e50d923d2c14a82d90b1e09dc21e82bb0b060e2a1f5d28510ae1fca1c5c6290be6091a16fc23502310b66866812b001a00c2081c5910206485214fc29f16b900e6330863d0d9617d4070803909621b5a092c5c1233a3fa208cc3830c323a9a086c0611e9e17f47c38c63085e1b5c26d801c821712142e68f4f007a17f47c3842f20661b5c16f8ff305b102fe20480bf1eae04aa05fd1a50c3619bc815810d0d9200342d98119017e03b49599095063e396c03640bf8cde40ac086800d0b66049408c91a50c4a186c75f86c9017e042c36a81ed0b7e3ff4337902b021a00342d986c90daa10d48d2866b252618bc31190dc821719bc815810d001a16cc8d286270cd6460c085836906ca4a4c1904125823246943138ebf0cde19ac113822b0136042c05f41198d92174205fc4090cd6) (ReplayFast.packedGroup 6 0x6340da81bb03c7052c02741d3804e0e0c0c841b586920d5c16f819082cb0a440ec40fd839e0d440fd408386ca02e2013c04f06e60d5c07e8373004e1bac42281611a821abc1b690ad0e5206d41e3402786e640e42c0831f063a0dcc0b2892106ae23040e38043004e020c1b38248838f14fc29c86d10aae19420b6c0bf03f905a608185951eea05b20b2c0530175055e2c8803e8107012c1b2900101721abc18f8082825b05a423686dc824707cc07040d7807e1644027403f807e003c1b580251e2e4604947804e807f00fc2b483970b5a00a486b403f8ad20dac0148e930b59003e2c69275020600c493a84c5099e132470a86b5095e15a454981c70ac615040ab81e3007e035c00782dd03020bba06bc1e30d6a481c0b2823903a604b4091403f8a8249d42678e150d5a00fc1fc84c9038e3a2c00e80d683b3083402741c988aa1584139419b8ce2095c2ce821682cb075c5e1403b8392065201ac035007505360b285a52396053429b819b03fe015a0cdc5370a7606fa08ac23f002d022e338870b039d01362be80b50c92022c72b83f7022a0794026414585d2015a07ec0610799023e0fd8285043501ce07680d5009e03f4385808f07ae066c1af920d0ad216441fc80290aee16bc86b80730365023e38582ff028a0dcc38582f10c9e085c2c38f7110ae1e3400580930f9607642bc86bf040a0e4c119885f106e113c1ad808f02c207c412b862717c615ba07ec0d50412013c125855f0016024c358839307020d6c0478161076e03f45f1831906ce0842125c0d503f6082414586b10726011c1ad8d23076a36aa079c04701b50356148804e80c717cc2cd404f809e018c079404f85b20e74027401981aa0062013c66f004d046608c801880c3018400c42498cde185a123c29f003100e601c801881b3036400c407180e2006204dc66f013500c6337803080bb017400c4017802e006206fc66f01bd014e0298018847f19bc1e9403380660062021c66f008503d607a801881c3038400c40a7814e0062115c9230031089e1c58018842319bc31f420f890a0062106c6390031082e3379292840b19bc1d241ff84d200620fec66f04d907e61028018812719bc04941f3a136006205ec66f0179077e33783b283b319bc1cf41d187d2006204fc66f013d07363bf8018837f0a6400c40738cde01ca0dac66f1c8506b61ed8018834f140400c418398c600620bcc4b7003105de232801882e71f8c00c416d88c6006201ec03d00310156337805482d319bc1574163888600620aacfbf0031052e9418018829344e400c40bb81760062037c06f00310516337832c827f3d3c00c41379eaa0062095c5cd0031047e2fe801882371a0400c410f8cfa0062086c6650031042e31b8018820b180c00c4103899a0062057c4db003102b6343801880af1a3c00c401b8036015c06a82c680af006c02b84d10435015e15c801b002e12140d580ad05aa13942c38f9d0e3a216402b888d014e4a0a02bc6bf015e015a06ac0610712230200dc10502c2474c00d884506ae040c1a180d5021615e45f1833d018e043a085c3570686211472883e50b020cf40cc8a650849035642282c10b2a035200dc01b0749041600d83890749040e0b4901881ef16241d5400381ee000a02cc58b00b10366086810a801f01e4007408f86b6023a010c6c3004103561f28579098a0dea064c595000d009e0688357099e132400e8026817f14f4422811b0d5e40ca05cc3cb00960f42013c3d1004e0f2a057c37301e102861c880be8117395c0f280af216d019e03383f70ae23d9a033c3f307ee15c429c84310db23eac225814b01660e3202cc6bf0cb60de437d402f8b2a06d200cc20f003204ac01788f903fd00be00c812b02c2084402c81df0b0e1b7c363820b0cba0e1c37d8855005e35041c485db06ae21148e9834302e6099c158862100ce46440b681d8805f082c1c3821100b2077c2c386c70cba1bec4298ec3003204ac0b084e5011642a4050816b02ca06b416b8f9d028a157c06a80ab032e190c01740a184221b1c00c805903be161c095820b011607f41c3865d0df6215c3c6816102920a9c196883f122e011c0ec80b9032e29940d98595054e03f40648fe90be646742e3408b83fa0e1c32e86fb10ae1e341ae835b0292212441f81f103b247642f986cb0c363e2a02cc6df00320c8c09582110d8e05dc29885910aca09240fe820b035a0d740e3865d12b60524153832d041a215c1198b4123d1006602c81ad003207e40ff838307b204ac10880a101da099c04581450a7215d42658fe70aee077c2ca860f041a054c7f6814902f206641fa862e8117041404581030419022e1c186c70cb6022c7e0852b01b2077a081c3f903be0b5c10540a1825607fc08281f907060f6436381fd0142099c08181df0c1e054c09b820d0b2a39a408f8007028a20942b08787100a25d443086cb0a4d04de1c1927b0cb6214c7e087a9028a3bac73083690291040e2b48163020504162c3858b03be0fe410640a186961b1c164820a80b300640fc81ff07060f6409582110d8e48340ef860f0b0e054c050885710a620543d4810503fa3bac0a491b704ce0f8c02c8144820b1b1c0fc920d03be161c05088550fde215c40a84e50dc60f6402c8fe1028a07642ce826701db11a402588dc81431fcc105408b89c2)) (q (ReplayFast.packedGroup 6 0x22e409180d0804b00040b081b3004a047c07040258002150403485a501ea089401e402180020d7411d824703b20174038804f02c205a4055903f032e031c35781008037041429f80e08003013c01f806309e60594000870b02ae1ba41958031039e1ae4010816b00350086000816502ae00fc38580630062073c35c832b0dd2085403583b1056a10fc103802503aa08641268613004100c601f870b00020284089806a804b055c19590a3175e08642f282ad0425006e00d8231049a173c10940218d8e4ab4109400180020594031803f0e1607ec0ab804300620a2c31982190656079c09685830b2a081c21e802500e6082c0108215046a1f4c1fe82128043160c19586e9043207ec31980a1039e1ae49079147049a3fa41598021042501ce0b28157007e1c2c031836700d60edc050832101e5009638580310b2a081c2c18157065608640fd8633008601e403e809b004a085411a87d304261b2c12786d4804b055c37480a1039e1ae4039400182ca018c279803f0e1607ec2a0815705161ba4000811d02c202840e786b900e60edc05e8093004a06543588046804b180403c80b7222a00942e383d522ca03ca049c165000204740ab803f0e16018c2a086e90142073c35c8073076e02f40fd828b0a7e01a404f8092817b0284375803f02ca1c2c0fd828b00c613cc8e5915d0d6203ca04fc0eb01d203cc0238c4a812705840c981950b02011c4b8809f036d01ce05080fd039e05840ab832b0af219040398367042216bc0598be307be06bc04f80ee80e7441c30087eb03ba170c10986bb03aa16d4168824c8003018c0b28157007e1c2c374821903f60c8c1a6807303ae073c00086b91cda02f2039c03f0e160c8c035816503f60d34145853f00e603c4358830f1b4a1b4c16e82e31b6e135c0598673176d022e252827080c7018c064809280ff0c5410382190b0a079a031c291040a0a4401f870b00c601fc04580df0432084c34d80bc80c7018c04940bd8e160a4412640938522024a054c133246101fe050800b026a01fc04940a1a35e02f2046c01b02f501fe1918165014100fe01f80d703b500fe027821701aa082401f807f028614e429e803109721654114808d087a18a4031825680ff03541c7807f0152090c05e821701aa082401f86bf0c9e1bec7e0885500a615e439980d2817b01cc81740a980fe0bfc10b80d5041200fc35f864f06460bc40ad82b70df63f04307885300a6054c3d4857921823bfc1f986410ce20d240f58be301f6065a03fc21709ca0354104803f0d7e193c03f8243017a18c4029843f009a044c11481430ce20a7435c86fb1f8203dc429805302a640ec05440bd817a01fc121821701aa082401f86bf0c9e1b7c178815b056e1bec307885710aa054c3f280dd02863f04029843f236e184c0cd40dd81aa082432785390a7a00c425c8595011a19ea03fc21701aa08240b58efd06ba05848d7823b00a60dcc03f8344817b085c06a82090cf202f406e82c7050e039c0b58efd06ba40fc0b091af00a60dcc03fc6af022201fa073c0d50412085c01f86bf0c9e0c3417d8243053a1fcc42b88550fae1fbc0a080e70452165421f803100a6044629c87cb0285039e21e8e7e817b19e410b854301aa082401f80bd0452039c16340bd8b2a10fc0188d5b0a7202f41b78d6281cf085c27280d504121afc073815302c20a7407b40e78cea19e412280d50412085c01f86bf01ce05ac38c824306920b2419a40e7842e0354104805301ce215c1c7923681cf10f410b862904ae0354104864f0fae124c13787d10be62cb2069c67101aa082436f82f105660fcc90786e7033500fe2c18587007e076a046c5390bca3eac2f290330a7a3ec47e3809b09fd01ae06a806b0ca6086a035c0d500a6013c0ab81e700d605740af808d01aa014c0a98215049a0adc0ab81e701da08640e786c701a616540038261014a1ae47cd40d3849a086421d82070b0a044410d406b81aa013c069814d0aea01ac003853d0a7229942ca85150416145a035c57500a6055c0f3843b000e14f42c185950972081c09d800501d6039c0cc83bf0361001629c853d0aea0074002843100d5053606a8215049a0adc029815703ce10ec371863104c2138c07681cf0d72178c10982bd046e086a069c0d3009d04ee65e8fb104321b2c2f286290425034e06a821506fa0824126805302ae079c21d86e30c62086c1c9823705121e24109813b0016034c118834681a711840698b3b06d21ac209dc20904360a241c9821506fa09340e783b1061211845a281df167502360a98215043608dc318837d011a002c3cb8260811b054c10a8237087618c40e783b1056a439c8cd808d234e0004130855f042606040eb85f3027500462dc85b716460044595405380a6080c08ac165009d040603f814d07b9014e0cf845500a60e7437b804f020208fc02e814a8203013c0ab81a109ca014c1ce86f7037604541694053833e0bf40e980530c9e07c47b888550f3a06ac0cf82fd01da0674159805303a606442f28101060e407c0c741018bca020c0c682850202063e2f9818e832303b40ce86c103ca06440da8307010606342cc81f188aa160c2c3803f034106d6076819d03a61b040da41e581da06740e986c106ae02e418381b59da607d40c7859b0bc5014e17e819f00ba014c04180b908aa) (ReplayFast.packedGroup 6 0x114c000839d10861eb43c0878d04a609f48b3852d0e69001e001800106ca01ec005806b060e01e436585f31ff2004c36a40058006002c035864107e600040148307062e0074059800500f6018c03c85f31fd23fe42e088c7066d001600080270006002c035804d1d9e059c131862300a208e401684e30006000400f802b001601ac02680510d7200fc15a8081002a010c37180491daa00ec2da805f23be32fc40c8707059617943f091fd2261000e02780090646000407680050c9e055c00880c9000e0b3c2c1830b038609cc0fb804705ce0e0c7b88fed10ae2154429817d0fae1e743d4823d01060b54029830712be18c421c84f10606000c1f54011800200140ab827304fe03b40e186b90662004417382d50112178c13840118002055c00480ed000a193c36f8e11038609cc0fb8315056a0b9c1c18f711fda21540be859d0c92049413840098012002e027816d0001002600280d704e90016027800509c613cc0048543000203b40fe831500221afc0428087054609ec91f88050fde002c45082b305d9021e04280110d7e0004076800509c60024043923f247620141c282c3000213cc36f82b50b3a0b3403385e2810f021400886bf0a860024000831501da001414982b5010e1fcc111408580221afc00284f3000207f407684e300121b7c2b0805301020214308843d0a8a0a8c14981710d720ad41a787bf0d51021600080050ac2014c04080110d7e150c004831509e607f4076808505460a4c0b885990445021600080050ac2014c04080110a86002418a84f303fa03b436f80850d7209ec0e08633046a019c3e981bc810b001400886bf09c6021407b927b10a61ea442a8001000a1584029808100221afc2a18009062a13cc0fe80ed09c61b7c046832506360c9c7768067024d023642a87ef10a60004076827b0016096c1764085804e0002033c6410249004600284f3000207f407680090a860a8414181cb00220724040815102ea18cc051838505710046002800100120a842718027008e48ea005c0010b6a3f843a7400580120004013800504aa023412c82230d82002c2c4927b0586215c42a88530fae1fbc3d490c102fe08f402983110676023c15c40058002009c00485430c9e004400585750a7a02fc18a84b9008e1bec42b88530fae1ea4042806703960a0c42183ef069205440a980b9033208f400240678c9e002400080bf0a860c5402386fb10aa215c42987a91d861fbc36f84e5011e019c02986310876153c0a980910b6a246494282a2812315d40058001037a1d3c4218349024e02e40cc800581620012047c4e51fc20002042c25105ca10f424883fb07fe3fa417a40478d820882008c009025e000401381470d8249ec42a87ef0b1201a409e8fe106e9002600080ed0b2a15dc70880c907ca004c05c8349001209640a38135027204f436085870591002600080c90b2a15dc00980b906923844029843b0c62020c01383e50c9e0e743e5856100120a9414182b905ca0aac0ba804b0c8e11841428153008e0042034c5430662138c09e4027804e01a2040c0b506ca02042af823d23ca066406080b8810303b403fc001002d01f608a807e806b045401a407b822a023a03cc115024101de08a807a80e704541d8406d822a07e2034c1150149019608a829c80c704541a0405f822a0c4a02ac1150725014608a8260809304541264043822a086a020c115043100fe08a8214807704541094037822a0822018c115040d00be08a81fa805b04540f3402b822a073a00fc31706c607b4811801505e617fc08b801f00da4aba014c0b9000100360818056801300940fe80130106009400980b90b2a009400985410a7e0f3c004822d180200a2004c0250b2a150400983cf005a383c02982810a7e0d24007800d073a1a4c05281b920d60eb40048031005e435c0158264806306240c0806480131584004827505aa229c173402d843e0154014c2e10251009600080a703c5004e36880d90002004c0fe804e80270004368814f0026169c00686d30ad215e42d0802900d600b40ac802500a2012418a8187036612cc065402d8002012c072802c804b03bc024815880270004009802500020c5c00983570ca202cc0144025862e0c74368814f0da600a429f83670b5e02cc32885dd08fa0f1406180ef032a0694084810703d1004e000814f063a0c5c012801307c219442d283bf005b06e402740258062000418b831d0da2014c00686d304f200a429f8037004a480c015802d239600fc30e803b0b8611740f780b110e900fe7f980011fea1fa40fe88c1010a17ea01bc6d309d6117c22c887501c6306401b803b0e52240c0628095028900ee5af8675167900de22c8c19008200dc27583e709f60ba453281e1018a2d7c0548b3c8063000418b814f078a071a014c53f0039009604b86750ce636ea010c04f0002083c0b080210dd601740128a65032a008c07080d10236043c0484023832a083c86b8023216a00ec2ad8056804b000402e807102c20084375802500f203340d380af00ee14e401881a9239600a407f80cf045500c60ca80e9030500a62d785390296083c029801b002e1bac0d491cb067e00ac01480ff0316101c90181ef019e15fc040805f013a0be410083bb22410096000805d0296083c038816100421bac012906b018e065401182410132))) (q (q (ReplayFast.packedGroup 4 0xb140378061001a089c057801b03464adc05c818102f2029c00b821d05ed00760008017002a018400580e1014e14e400980b9058a01bc0068227015e006c0c28333073a02ec95b8181026207143b1882b000200541ce870e803700040bc85390a82029c095804f00363a74011401ba42225040228194802b008400080150016038429c80130a82029c00d8017058a075c12281bf00aa01946d98d4300ea378a00ac04f0002002c07082c50a72029c32880210a82006c0a5801502ee06fc02a90ed01ea16940dc40158002002c07080a70296055c16285390ca200840098541041e005c1b88ddb1a7a0eec01a8e090b4a015c8f680451969004627285468017000408f40098206009406840058002042c002803d023e00240e880ad01f20522004c001027e00f47d18137000a001c7248041005e014c31a803b0b6a0124325810d008601dc018823303ea3ae421c83ff166e1caa003c001041d0016000803900020104024803b039a0014021802b006e1a6c003806d0061001e0158049006e0c2401f8073121100160008178800701c4000c04f0006002c0358e110006002c035800100ce00ea000c0030082002c01f804300620004002804b00b60122002c00300860004002834906c60d94015802f00f6001c78986330006002c01f823700d6) (ReplayFast.packedGroup 3 0xc0348015026a04f41bc86bf2476078c097400980020014008800304e61afc198800900fa07dc00d852b004209d402c88550fde05cc045401b8002038406880af02c500260008008802b000403f8069001201f441288050e3a1fbc42c80210006001400a82a305a60bb200ac001000a0de42738015054208bc35f8172802b00141bc804724f5004e921885280231504006c16f00060344000810302aa005c01980e11c8e036a001c001041e0014000800d035a005c029804f02ae000c0ed821700d210ec35f85870022201438e87ef10b205cc12b806509cd0036338800b809e0074000800b01c214e400980150176)) (q (ReplayFast.packedGroup 2 0x1c0068349023202e2003c00b0006000400380530c6a05e40e0400d800600040058583000a0b0c32e800d0dbe1afc027801904f608dc1c280130fe50036005800700a610e421d8293001e070a004c00300020182001c0030a720032001c0d70006002413f40038002004400d80a700420014003805300fe) (ReplayFast.packedGroup 1 0x180ed0006002c00080050012001c0818293004e072c91b8853009e3b0c0ab81c3002e4aaa004c00100b9001e00480010006002c02b85af0396))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25557 : (runProg 6 (evenMask 217) (s25557,get4 s25557 0) p25557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h80 h87 h91 h107 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u114 Z2974 114) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s25557 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u91 91),(R Z5188 u62 62),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1787,Z6973,Z1787,Z1787⟩,⟨(R u124 (R u114 Z2707 114) 124),Z7748,(R u124 (R u114 Z2707 114) 124),(R u124 (R u114 Z2707 114) 124)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4120 u15 15),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1182,(R (R Z5508 u62 62) u91 91),Z1182,Z1182⟩,⟨Z1974,Z7182,Z1974,Z1974⟩,Z2897⟩,⟨⟨(R u65 Z424 65),Z4472,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1363,(R (R Z5812 u62 62) u107 107),Z1363,Z1363⟩,⟨Z2160,(R Z7400 u80 80),Z2160,Z2160⟩,(R Z3258 u128 128)⟩,⟨⟨(R u78 Z684 78),(R (R Z4936 u15 15) u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1564,Z6756,Z1564,Z1564⟩,⟨(R u78 Z2394 78),Z7571,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R (R Z5256 u62 62) u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),Z7048,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),Z7801,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,(R (R Z4218 u87 87) u107 107),Z228,Z228⟩,⟨Z1226,(R Z5589 u107 107),Z1226,Z1226⟩,⟨Z2012,Z7224,Z2012,Z2012⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z514 u15 15),Z4569,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1441 u91 91),Z6253,(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2198,(R Z7428 u80 80),Z2198,Z2198⟩,Z3341⟩,⟨⟨Z744,(R Z4978 u15 15),Z744,Z744⟩,⟨Z1612,Z6821,Z1612,Z1612⟩,⟨(R u112 Z2481 112),Z7640,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3839,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),Z5332,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),Z7095,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7849,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z316,(R Z4355 u91 91),Z316,Z316⟩,⟨(R u121 Z1280 121),(R Z5652 u62 62),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2055 u48 48),Z7268,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z564 4),(R Z4701 u62 62),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1496,Z6481,Z1496,Z1496⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z7455 u80 80),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,Z3412⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),(R Z5004 u15 15),(R (R (R Z782 u14 14) u15 15) u48 48),(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨Z1634,Z6859,Z1634,Z1634⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z7667,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3966 u62 62),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1116,(R Z5432 u91 91),Z1116,Z1116⟩,⟨Z1945,Z7141,Z1945,Z1945⟩,(R u117 Z2833 117)⟩,⟨⟨(R u4 Z353 4),(R Z4416 u62 62),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1322,(R Z5745 u62 62),Z1322,Z1322⟩,⟨(R u57 Z2086 57),Z7334,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z628 78),(R Z4910 u15 15),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1537,Z6689,Z1537,Z1537⟩,⟨Z2353,(R Z7481 u80 80),Z2353,Z2353⟩,Z3472⟩,⟨⟨Z892,(R (R Z5056 u15 15) u62 62),Z892,Z892⟩,⟨(R u65 Z1703 65),Z6913,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u113 113),Z7699,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R (R Z5209 u87 87) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,Z6995,Z1814,Z1814⟩,⟨(R u53 Z2726 53),Z7763,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4143,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1191,Z5534,Z1191,Z1191⟩,⟨Z1982,(R Z7191 u80 80),Z1982,Z1982⟩,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z431 65),(R Z4506 u62 62),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1395,(R Z5833 u62 62),Z1395,Z1395⟩,⟨Z2167,(R Z7409 u80 80),Z2167,Z2167⟩,Z3263⟩,⟨⟨(R u78 Z688 78),(R Z4951 u15 15),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1582,Z6762,Z1582,Z1582⟩,⟨Z2415,Z7598,Z2415,Z2415⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3808,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R Z5269 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),Z7057,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),Z7808,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4240 u87 87),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1231 u87 87),Z5600,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2021,Z7234,Z2021,Z2021⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4592 u107 107),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1470,(R Z6309 u80 80),Z1470,Z1470⟩,⟨Z2214,(R Z7434 u80 80),Z2214,Z2214⟩,Z3355⟩,⟨⟨Z748,(R (R Z4982 u15 15) u107 107),Z748,Z748⟩,⟨(R u64 Z1616 64),Z6826,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R u112 Z2501 112) u128 128),Z7646,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3866,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1084,(R Z5361 u62 62),Z1084,Z1084⟩,⟨(R u117 Z1911 117),Z7109,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2789 117)⟩,⟨⟨(R Z332 u87 87),(R (R Z4364 u62 62) u91 91),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1299,(R Z5676 u107 107),Z1299,Z1299⟩,⟨(R u112 Z2061 112),Z7275,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u68 Z581 68),(R Z4714 u62 62),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1500,Z6537,Z1500,Z1500⟩,⟨Z2318,(R Z7461 u80 80),Z2318,Z2318⟩,Z3420⟩,⟨⟨(R u65 Z840 65),(R Z5013 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1654 u128 128),Z6870,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z7675,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4072 u15 15),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1126,(R (R Z5441 u62 62) u91 91),Z1126,Z1126⟩,⟨Z1949,Z7148,Z1949,Z1949⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z372 68),Z4432,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1331,(R (R Z5759 u62 62) u107 107),Z1331,Z1331⟩,⟨(R u121 Z2117 121),Z7347,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z633 78),(R (R Z4919 u15 15) u62 62),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1543 78),Z6725,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z7498,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3489⟩,⟨⟨(R u114 Z903 114),(R Z5101 u91 91),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R Z1735 u50 50),(R Z6935 u80 80),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2689 u50 50),Z7706,(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z5231 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),Z7010,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),Z7784,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4181 u62 62),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1202,(R Z5549 u62 62),Z1202,Z1202⟩,⟨Z1998,(R Z7198 u80 80),Z1998,Z1998⟩,(R Z2911 u128 128)⟩,⟨⟨(R Z466 u14 14),Z4524,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1419 u60 60),(R Z5868 u62 62),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2180,(R Z7419 u80 80),Z2180,Z2180⟩,Z3317⟩,⟨⟨(R u78 Z698 78),(R (R Z4955 u15 15) u91 91),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1600 u87 87) u91 91),(R Z6785 u80 80),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u112 Z2431 112),Z7612,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3827,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R (R Z5290 u62 62) u87 87),Z1023,Z1023⟩,⟨(R u68 Z1860 68),(R Z7071 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2756 53),Z7821,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4252 u87 87),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1235,(R Z5615 u62 62),Z1235,Z1235⟩,⟨Z2026,Z7242,Z2026,Z2026⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z548 4),(R (R Z4614 u62 62) u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1474,Z6361,Z1474,Z1474⟩,⟨(R (R Z2265 u48 48) u60 60),(R Z7440 u80 80),(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,Z3375⟩,⟨⟨(R Z752 u80 80),(R Z4990 u15 15),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1620,Z6835,Z1620,Z1620⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z7654,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3881,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1099,(R Z5395 u62 62),Z1099,Z1099⟩,⟨Z1919,Z7114,Z1919,Z1919⟩,(R u53 Z2809 53)⟩,⟨⟨(R u4 Z339 4),Z4380,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1310,Z5686,Z1310,Z1310⟩,⟨Z2066,Z7283,Z2066,Z2066⟩,(R u124 Z3088 124)⟩,⟨⟨(R Z595 u80 80),Z4720,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1511,Z6549,Z1511,Z1511⟩,⟨Z2325,(R Z7469 u80 80),Z2325,Z2325⟩,Z3427⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5027 u15 15) u62 62) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6884,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2635,Z7683,Z2635,Z2635⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4092 u15 15),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1134,(R Z5465 u91 91),Z1134,Z1134⟩,⟨Z1961,Z7161,Z1961,Z1961⟩,(R u64 Z2874 64)⟩,⟨⟨Z387,Z4454,Z387,Z387⟩,⟨(R Z1339 u122 122),Z5767,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2131 u107 107),Z7371,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z638,(R (R Z4924 u15 15) u87 87),Z638,Z638⟩,⟨Z1548,Z6736,Z1548,Z1548⟩,⟨(R u112 Z2385 112),Z7518,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3498⟩,⟨⟨Z917,(R Z5118 u107 107),Z917,Z917⟩,⟨(R u114 Z1746 114),(R Z6942 u80 80),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u114 Z2693 114),Z7719,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R Z5236 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),Z7025,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z7794,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4200 u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1221,(R Z5579 u62 62),Z1221,Z1221⟩,⟨Z2007,Z7212,Z2007,Z2007⟩,(R u57 Z2918 57)⟩,⟨⟨(R u78 Z479 78),(R Z4545 u62 62),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u124 Z1435 124),Z6061,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2187 u122 122),(R Z7424 u80 80),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3325⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4966 u15 15),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R (R Z1604 u87 87) u91 91),(R Z6789 u80 80),(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨Z2442,Z7635,Z2442,Z2442⟩,Z3572⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3832,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5308 u62 62) u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),(R Z7078 u80 80),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2781 117),Z7830,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z281,(R Z4306 u62 62),Z281,Z281⟩,⟨(R u121 Z1268 121),(R Z5630 u62 62),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2030,Z7259,Z2030,Z2030⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z557 4),(R Z4641 u62 62),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1485,Z6453,Z1485,Z1485⟩,⟨(R u124 (R u112 Z2280 112) 124),(R Z7446 u80 80),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,Z3384⟩,⟨⟨(R Z756 u80 80),(R (R Z5000 u15 15) u62 62),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u64 Z1624 64),Z6852,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7660,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3885,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1108,(R Z5418 u91 91),Z1108,Z1108⟩,⟨Z1935,Z7122,Z1935,Z1935⟩,(R u53 Z2819 53)⟩,⟨⟨(R u4 Z346 4),Z4407,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1316,Z5709,Z1316,Z1316⟩,⟨(R u112 Z2073 112),(R Z7295 u80 80),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R u124 (R Z3101 u122 122) 124) u128 128)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4732 u62 62),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1531,Z6564,Z1531,Z1531⟩,⟨Z2345,(R Z7475 u80 80),Z2345,Z2345⟩,Z3446⟩,⟨⟨(R Z887 u50 50),(R (R Z5049 u15 15) u62 62),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u65 Z1692 65),Z6899,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z7691,Z2658,Z2658⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4113 u15 15) u62 62),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1146,(R (R (R Z5479 u62 62) u91 91) u107 107),Z1146,Z1146⟩,⟨Z1969,Z7168,Z1969,Z1969⟩,(R u64 Z2879 64)⟩,⟨⟨(R u65 Z415 65),(R Z4462 u62 62),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1347,(R Z5788 u62 62),Z1347,Z1347⟩,⟨Z2151,Z7386,Z2151,Z2151⟩,(R u64 Z3221 64)⟩,⟨⟨Z644,(R (R Z4929 u15 15) u87 87),Z644,Z644⟩,⟨Z1557,Z6745,Z1557,Z1557⟩,⟨(R u112 (R u78 Z2389 78) 112),Z7546,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3505⟩,⟨⟨Z940,(R Z5155 u62 62),Z940,Z940⟩,⟨Z1760,Z6959,Z1760,Z1760⟩,⟨(R u124 Z2700 124),Z7730,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z5192 u62 62),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1788,Z6976,Z1788,Z1788⟩,⟨(R u124 Z2709 124),Z7755,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4122 u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1184,(R Z5519 u62 62),Z1184,Z1184⟩,⟨Z1975,Z7184,Z1975,Z1975⟩,Z2901⟩,⟨⟨(R u65 Z427 65),Z4493,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1364,(R Z5813 u107 107),Z1364,Z1364⟩,⟨Z2161,(R Z7401 u80 80),Z2161,Z2161⟩,(R Z3259 u128 128)⟩,⟨⟨(R u78 Z685 78),(R (R Z4937 u15 15) u91 91),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1566,Z6758,Z1566,Z1566⟩,⟨Z2401,Z7572,Z2401,Z2401⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z5263 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),Z7049,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),Z7804,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4234 u87 87),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1228,Z5594,Z1228,Z1228⟩,⟨Z2013,Z7227,Z2013,Z2013⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z515 u15 15),(R Z4581 u62 62),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1447,Z6277,Z1447,Z1447⟩,⟨Z2207,(R Z7430 u80 80),Z2207,Z2207⟩,Z3351⟩,⟨⟨Z745,(R Z4979 u15 15),Z745,Z745⟩,⟨(R u64 Z1613 64),Z6822,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u112 Z2482 112),Z7641,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3841,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1070 u87 87),(R Z5338 u62 62),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u117 Z1905 117),Z7105,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R Z328 u87 87),(R Z4356 u91 91),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R Z1282 u91 91),(R Z5661 u62 62),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2056 u48 48),Z7269,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z566 4),(R Z4702 u62 62),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1497,Z6493,Z1497,Z1497⟩,⟨Z2295,(R Z7457 u80 80),Z2295,Z2295⟩,Z3413⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R Z5007 u15 15),(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨Z1637,Z6863,Z1637,Z1637⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7669,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4056 u15 15) u87 87),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1123,(R (R Z5434 u91 91) u107 107),Z1123,Z1123⟩,⟨Z1946,Z7142,Z1946,Z1946⟩,(R u117 Z2834 117)⟩,⟨⟨(R u68 Z361 68),Z4420,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1325,(R Z5748 u62 62),Z1325,Z1325⟩,⟨(R u57 Z2089 57),Z7337,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z629 78),(R (R Z4912 u15 15) u107 107),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u78 Z1538 78),Z6713,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u112 Z2375 112),(R Z7483 u80 80),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3473⟩,⟨⟨(R u114 Z894 114),(R (R Z5071 u62 62) u87 87),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R Z1706 u113 113),Z6914,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R Z2665 u113 113),Z7701,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),(R (R (R Z5220 u62 62) u87 87) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1815 u107 107),Z7005,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u53 Z2727 53),Z7773,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4160,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1197,Z5538,Z1197,Z1197⟩,⟨Z1984,(R Z7195 u80 80),Z1984,Z1984⟩,Z2908⟩,⟨⟨Z440,(R Z4508 u62 62),Z440,Z440⟩,⟨Z1396,(R Z5837 u62 62),Z1396,Z1396⟩,⟨Z2173,(R Z7411 u80 80),Z2173,Z2173⟩,(R u64 Z3273 64)⟩,⟨⟨(R u78 Z695 78),(R (R Z4952 u15 15) u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1583,(R Z6781 u80 80),Z1583,Z1583⟩,⟨Z2418,Z7599,Z2418,Z2418⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3809,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R (R Z5275 u62 62) u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),Z7066,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),Z7812,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4245 u62 62) u87 87),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1232 u87 87),(R Z5606 u62 62),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2022,Z7235,Z2022,Z2022⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4607 u107 107),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1471,(R Z6333 u80 80),Z1471,Z1471⟩,⟨Z2242,(R Z7435 u80 80),Z2242,Z2242⟩,Z3357⟩,⟨⟨Z749,(R Z4983 u15 15),Z749,Z749⟩,⟨Z1617,Z6827,Z1617,Z1617⟩,⟨(R u112 (R Z2502 u80 80) 112),Z7648,(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3868,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R Z5371 u62 62),Z1088,Z1088⟩,⟨(R u117 Z1913 117),Z7110,(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2806⟩,⟨⟨(R Z333 u87 87),(R Z4368 u91 91),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1300,(R (R Z5678 u62 62) u107 107),Z1300,Z1300⟩,⟨Z2062,Z7279,Z2062,Z2062⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u68 Z586 68),(R Z4716 u62 62),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1501,Z6541,Z1501,Z1501⟩,⟨Z2319,(R Z7462 u80 80),Z2319,Z2319⟩,Z3422⟩,⟨⟨(R u65 Z843 65),(R (R Z5019 u15 15) u62 62),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6872,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2613,Z7676,Z2613,Z2613⟩,Z3672⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4076 u15 15),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1127,(R Z5442 u91 91),Z1127,Z1127⟩,⟨Z1950,Z7152,Z1950,Z1950⟩,(R u117 Z2846 117)⟩,⟨⟨(R u68 Z373 68),(R Z4436 u107 107),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1336 u122 122),Z5763,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2119 121),Z7366,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z634 78),(R (R Z4921 u15 15) u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1544,Z6727,Z1544,Z1544⟩,⟨(R u78 Z2381 78),Z7501,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3491⟩,⟨⟨(R u114 Z905 114),(R Z5113 u62 62),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R Z1736 u50 50),(R Z6936 u80 80),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R (R Z2690 u50 50) u60 60),Z7708,(R (R Z2690 u50 50) u60 60),(R (R Z2690 u50 50) u60 60)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R Z5233 u62 62) u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),Z7012,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2732 53),Z7787,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4182 u62 62),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1203,(R Z5555 u107 107),Z1203,Z1203⟩,⟨Z2001,(R Z7199 u80 80),Z2001,Z2001⟩,(R u57 Z2914 57)⟩,⟨⟨(R u78 Z472 78),Z4536,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1420 u60 60),(R Z5871 u62 62),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R Z2183 u122 122),(R Z7420 u80 80),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3319⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R Z4962 u15 15) u91 91),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R (R Z1601 u87 87) u91 91),(R Z6786 u80 80),(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R u112 Z2435 112),Z7619,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3828,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5303 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),(R Z7072 u80 80),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2757 53),Z7823,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4284,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1239 57),(R Z5617 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2027,Z7244,Z2027,Z2027⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z551 4),(R (R Z4615 u62 62) u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1475,Z6409,Z1475,Z1475⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z7441 u80 80),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3376⟩,⟨⟨(R Z753 u80 80),(R Z4992 u15 15),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u64 Z1621 64),Z6836,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z7656,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3882,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1100,(R Z5410 u62 62),Z1100,Z1100⟩,⟨Z1924,Z7115,Z1924,Z1924⟩,(R u53 Z2810 53)⟩,⟨⟨(R u4 Z340 4),Z4384,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1312,(R Z5700 u62 62),Z1312,Z1312⟩,⟨(R u112 Z2067 112),Z7287,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u124 Z3098 124)⟩,⟨⟨Z599,(R Z4729 u62 62),Z599,Z599⟩,⟨Z1527,Z6553,Z1527,Z1527⟩,⟨Z2334,(R Z7470 u80 80),Z2334,Z2334⟩,Z3428⟩,⟨⟨(R Z859 u113 113),(R (R Z5028 u15 15) u107 107),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1659,Z6889,Z1659,Z1659⟩,⟨Z2639,Z7685,Z2639,Z2639⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4104 u15 15),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1135,(R (R Z5471 u62 62) u91 91),Z1135,Z1135⟩,⟨Z1963,Z7163,Z1963,Z1963⟩,(R u64 Z2876 64)⟩,⟨⟨(R u1 Z389 1),Z4455,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1340 u122 122),(R Z5781 u62 62),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2136,Z7374,Z2136,Z2136⟩,(R Z3208 u128 128)⟩,⟨⟨Z639,(R (R Z4925 u15 15) u87 87),Z639,Z639⟩,⟨Z1553,Z6740,Z1553,Z1553⟩,⟨(R u112 Z2386 112),Z7533,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3500⟩,⟨⟨Z922,(R Z5125 u62 62),Z922,Z922⟩,⟨(R u114 Z1750 114),(R Z6943 u80 80),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u124 (R u114 Z2694 114) 124),Z7720,(R u124 (R u114 Z2694 114) 124),(R u124 (R u114 Z2694 114) 124)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3797,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R (R Z5245 u62 62) u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),Z7031,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),Z7797,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4202 u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1222,(R Z5582 u62 62),Z1222,Z1222⟩,⟨Z2008,Z7213,Z2008,Z2008⟩,(R u57 Z2919 57)⟩,⟨⟨(R u78 Z485 78),(R Z4546 u62 62),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u124 Z1436 124),Z6129,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2188 u122 122),(R Z7425 u80 80),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3331⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4967 u15 15),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R (R Z1605 u87 87) u91 91),(R Z6791 u80 80),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨Z2443,Z7636,Z2443,Z2443⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3833,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5312 u62 62) u87 87),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),(R Z7080 u80 80),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2782 117),Z7838,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4308 u62 62),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1270 121),Z5631,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2033,Z7261,Z2033,Z2033⟩,Z2999⟩,⟨⟨(R u4 Z560 4),(R Z4642 u62 62),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1487,Z6457,Z1487,Z1487⟩,⟨(R u112 Z2281 112),(R Z7447 u80 80),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3385⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R Z5001 u15 15),(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨(R u64 Z1625 64),Z6853,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u114 Z2598 114),Z7661,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3886,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1113,(R Z5423 u91 91),Z1113,Z1113⟩,⟨Z1937,Z7125,Z1937,Z1937⟩,(R u53 Z2820 53)⟩,⟨⟨(R u4 Z347 4),Z4408,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1317,(R Z5715 u62 62),Z1317,Z1317⟩,⟨(R u112 Z2076 112),(R Z7301 u80 80),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4904 u15 15) u87 87),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u78 Z1532 78),Z6585,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2346,(R Z7476 u80 80),Z2346,Z2346⟩,Z3469⟩,⟨⟨(R Z888 u50 50),(R Z5050 u15 15),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u65 Z1694 65),(R Z6902 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z7693,Z2659,Z2659⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4114 u15 15) u62 62),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1151,(R (R Z5486 u62 62) u91 91),Z1151,Z1151⟩,⟨Z1971,Z7170,Z1971,Z1971⟩,Z2882⟩,⟨⟨(R u65 Z418 65),(R Z4463 u62 62),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1349,(R (R Z5794 u62 62) u107 107),Z1349,Z1349⟩,⟨Z2154,Z7392,Z2154,Z2154⟩,Z3237⟩,⟨⟨Z645,(R (R Z4932 u15 15) u87 87),Z645,Z645⟩,⟨Z1558,Z6746,Z1558,Z1558⟩,⟨(R u112 (R u78 Z2390 78) 112),Z7553,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3506⟩,⟨⟨Z941,(R (R Z5163 u62 62) u107 107),Z941,Z941⟩,⟨Z1765,Z6962,Z1765,Z1765⟩,⟨(R u124 Z2701 124),Z7738,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3737,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z5206 u62 62) u87 87),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1789,Z6978,Z1789,Z1789⟩,⟨(R u124 Z2710 124),Z7756,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z175,(R Z4124 u87 87),Z175,Z175⟩,⟨Z1186,Z5520,Z1186,Z1186⟩,⟨Z1976,(R Z7188 u80 80),Z1976,Z1976⟩,Z2904⟩,⟨⟨(R u65 Z428 65),Z4499,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1367,(R (R Z5816 u62 62) u107 107),Z1367,Z1367⟩,⟨Z2162,(R Z7406 u80 80),Z2162,Z2162⟩,(R Z3260 u128 128)⟩,⟨⟨(R u78 Z686 78),(R Z4948 u15 15),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1568,Z6760,Z1568,Z1568⟩,⟨Z2412,Z7574,Z2412,Z2412⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R Z5266 u62 62) u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),Z7051,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),Z7805,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4238 u87 87),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1229 u87 87),(R Z5596 u62 62),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2016,Z7228,Z2016,Z2016⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z518 u15 15),(R Z4582 u62 62),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1464,(R Z6301 u80 80),Z1464,Z1464⟩,⟨Z2210,(R Z7431 u80 80),Z2210,Z2210⟩,Z3352⟩,⟨⟨Z746,(R Z4980 u15 15),Z746,Z746⟩,⟨Z1614,Z6823,Z1614,Z1614⟩,⟨(R u112 Z2485 112),Z7643,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3854,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,Z5341,Z1076,Z1076⟩,⟨(R u117 Z1907 117),Z7107,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2787 117)⟩,⟨⟨Z329,(R (R Z4361 u62 62) u91 91),Z329,Z329⟩,⟨Z1288,(R Z5670 u62 62),Z1288,Z1288⟩,⟨(R u112 Z2058 112),Z7272,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z574 68),(R Z4704 u62 62),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1498,Z6497,Z1498,Z1498⟩,⟨Z2304,(R Z7458 u80 80),Z2304,Z2304⟩,Z3417⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R Z5010 u15 15) u62 62),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1643,Z6865,Z1643,Z1643⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7671,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4064 u15 15) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1124,(R Z5435 u91 91),Z1124,Z1124⟩,⟨Z1947,Z7143,Z1947,Z1947⟩,(R u117 Z2835 117)⟩,⟨⟨(R u68 Z366 68),Z4424,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1326,(R Z5752 u62 62),Z1326,Z1326⟩,⟨(R u57 Z2095 57),Z7339,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z631 78),(R Z4913 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u78 Z1540 78),(R Z6716 u80 80),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u112 Z2376 112),(R Z7484 u80 80),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3475⟩,⟨⟨(R u114 Z897 114),(R Z5086 u62 62),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1712,(R Z6932 u80 80),Z1712,Z1712⟩,⟨Z2666,Z7702,Z2666,Z2666⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R (R Z5221 u87 87) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1816 u107 107),Z7006,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u53 Z2728 53),Z7778,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4169,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1198,(R Z5540 u62 62),Z1198,Z1198⟩,⟨Z1986,(R Z7196 u80 80),Z1986,Z1986⟩,(R Z2909 u128 128)⟩,⟨⟨(R Z461 u14 14),Z4516,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1415,(R Z5864 u62 62),Z1415,Z1415⟩,⟨Z2175,(R Z7414 u80 80),Z2175,Z2175⟩,(R u64 (R (R (R Z3287 u48 48) u60 60) u62 62) 64)⟩,⟨⟨(R u78 Z696 78),(R (R Z4953 u15 15) u91 91),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1589,(R Z6782 u80 80),Z1589,Z1589⟩,⟨(R u112 Z2429 112),Z7601,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R Z5276 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),(R Z7068 u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7813,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4246 u62 62) u87 87),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1233 u87 87),Z5607,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2024,Z7236,Z2024,Z2024⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4608 u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1472,(R Z6341 u80 80),Z1472,Z1472⟩,⟨(R (R Z2263 u48 48) u60 60),(R Z7437 u80 80),(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,Z3359⟩,⟨⟨Z750,(R Z4986 u15 15),Z750,Z750⟩,⟨Z1618,Z6831,Z1618,Z1618⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z7650,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3875,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,(R Z5380 u62 62),Z1093,Z1093⟩,⟨(R u117 Z1914 117),Z7111,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2807 53)⟩,⟨⟨Z334,Z4372,Z334,Z334⟩,⟨Z1302,(R Z5679 u107 107),Z1302,Z1302⟩,⟨(R u112 Z2064 112),Z7280,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z587 68),Z4718,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1502,Z6544,Z1502,Z1502⟩,⟨Z2320,(R Z7464 u80 80),Z2320,Z2320⟩,Z3424⟩,⟨⟨(R u65 Z845 65),(R Z5020 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6876,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2623,Z7678,Z2623,Z2623⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4080 u15 15),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1128,(R (R Z5452 u62 62) u91 91),Z1128,Z1128⟩,⟨Z1951,Z7156,Z1951,Z1951⟩,(R Z2857 u87 87)⟩,⟨⟨(R u68 Z379 68),Z4440,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1337 u122 122),Z5764,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2126 121),Z7367,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4922 u15 15) u87 87) u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1545 78),Z6731,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u78 Z2383 78),Z7502,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3493⟩,⟨⟨(R u114 Z908 114),Z5115,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1743,(R Z6940 u80 80),Z1743,Z1743⟩,⟨(R Z2691 u60 60),Z7712,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z5234 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),Z7013,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2734 53),Z7788,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4184 u62 62),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1208,(R (R Z5557 u62 62) u107 107),Z1208,Z1208⟩,⟨Z2004,(R Z7200 u80 80),Z2004,Z2004⟩,(R u57 Z2916 57)⟩,⟨⟨(R u78 Z473 78),Z4538,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1431,Z5914,Z1431,Z1431⟩,⟨(R Z2185 u122 122),(R Z7421 u80 80),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3321⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R (R Z4964 u15 15) u62 62) u91 91),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R Z1602 u91 91),(R Z6787 u80 80),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u112 Z2436 112),Z7633,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3569⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5305 u62 62) u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),(R Z7076 u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2763 53),Z7827,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z274 78),Z4293,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 Z1242 57),(R (R Z5623 u62 62) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2028,Z7245,Z2028,Z2028⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z554 4),(R (R Z4616 u62 62) u107 107),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1476,Z6412,Z1476,Z1476⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z7442 u80 80),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3378⟩,⟨⟨(R Z754 u80 80),(R (R Z4993 u15 15) u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u64 Z1622 64),Z6844,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7657,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3883,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1103,(R Z5413 u62 62),Z1103,Z1103⟩,⟨Z1928,Z7116,Z1928,Z1928⟩,(R u53 Z2817 53)⟩,⟨⟨(R u4 Z341 4),(R Z4388 u107 107),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1313,(R Z5703 u62 62),Z1313,Z1313⟩,⟨(R u112 Z2070 112),Z7288,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨Z618,(R Z4730 u62 62),Z618,Z618⟩,⟨Z1528,Z6557,Z1528,Z1528⟩,⟨Z2342,(R Z7471 u80 80),Z2342,Z2342⟩,Z3430⟩,⟨⟨Z864,(R (R Z5034 u15 15) u62 62),Z864,Z864⟩,⟨(R u1 Z1663 1),Z6896,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z7689,Z2645,Z2645⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4106 u15 15),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1137,(R Z5472 u91 91),Z1137,Z1137⟩,⟨Z1965,Z7165,Z1965,Z1965⟩,(R u64 Z2877 64)⟩,⟨⟨(R u1 Z392 1),Z4456,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1344,Z5782,Z1344,Z1344⟩,⟨Z2147,Z7377,Z2147,Z2147⟩,(R Z3209 u122 122)⟩,⟨⟨Z640,(R (R Z4926 u15 15) u87 87),Z640,Z640⟩,⟨Z1554,Z6742,Z1554,Z1554⟩,⟨(R u112 (R u78 Z2387 78) 112),Z7535,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,Z3501⟩,⟨⟨Z935,(R Z5136 u62 62),Z935,Z935⟩,⟨(R u114 Z1752 114),(R Z6944 u80 80),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u124 Z2697 124),Z7727,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z5246 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),(R Z7038 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2739 117),Z7799,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4204 u87 87),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1223,Z5583,Z1223,Z1223⟩,⟨Z2009,Z7220,Z2009,Z2009⟩,(R u57 Z2920 57)⟩,⟨⟨Z490,(R Z4548 u62 62),Z490,Z490⟩,⟨(R u124 Z1438 124),Z6193,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2194,(R Z7426 u80 80),Z2194,Z2194⟩,Z3337⟩,⟨⟨Z742,(R Z4975 u15 15),Z742,Z742⟩,⟨Z1606,Z6800,Z1606,Z1606⟩,⟨Z2447,Z7637,Z2447,Z2447⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3835,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5319 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),Z7083,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2783 117),Z7840,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4316 u91 91),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1271 121),(R Z5645 u62 62),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2042,Z7262,Z2042,Z2042⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z561 4),(R Z4644 u62 62),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1490,Z6472,Z1490,Z1490⟩,⟨(R u124 Z2282 124),(R Z7449 u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3386⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5002 u15 15),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u64 Z1626 64),Z6856,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u114 Z2599 114),Z7663,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3891,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1114,(R (R Z5429 u62 62) u91 91),Z1114,Z1114⟩,⟨Z1939,Z7126,Z1939,Z1939⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z351 4),(R Z4413 u62 62),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1319,(R (R Z5723 u62 62) u107 107),Z1319,Z1319⟩,⟨Z2079,(R Z7305 u80 80),Z2079,Z2079⟩,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨⟨(R u78 Z626 78),(R Z4908 u15 15),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u78 Z1534 78),Z6592,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2347,(R Z7477 u80 80),Z2347,Z2347⟩,Z3470⟩,⟨⟨(R Z889 u50 50),(R (R Z5052 u15 15) u62 62),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R u65 Z1698 65),Z6904,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u113 113),Z7694,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4116 u15 15) u62 62),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1153,(R (R Z5501 u62 62) u91 91),Z1153,Z1153⟩,⟨Z1972,Z7176,Z1972,Z1972⟩,Z2891⟩,⟨⟨(R u65 Z421 65),(R Z4464 u62 62),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1351,(R Z5795 u107 107),Z1351,Z1351⟩,⟨Z2155,Z7393,Z2155,Z2155⟩,Z3256⟩,⟨⟨Z651,(R (R Z4933 u15 15) u87 87),Z651,Z651⟩,⟨Z1560,(R Z6749 u80 80),Z1560,Z1560⟩,⟨(R u78 Z2392 78),Z7562,(R u78 Z2392 78),(R u78 Z2392 78)⟩,Z3528⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5170 u62 62),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1770,Z6967,Z1770,Z1770⟩,⟨(R u124 (R u114 Z2703 114) 124),Z7742,(R u124 (R u114 Z2703 114) 124),(R u124 (R u114 Z2703 114) 124)⟩,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,(R (R Z5208 u87 87) u91 91),Z970,Z970⟩,⟨(R Z1813 u107 107),Z6980,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2724 53),Z7757,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4140,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1189,(R Z5530 u62 62),Z1189,Z1189⟩,⟨Z1977,(R Z7190 u80 80),Z1977,Z1977⟩,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z430 65),(R Z4505 u62 62),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1394,(R Z5830 u62 62),Z1394,Z1394⟩,⟨Z2164,(R Z7407 u80 80),Z2164,Z2164⟩,(R Z3261 u128 128)⟩,⟨⟨(R u78 Z687 78),(R (R Z4950 u15 15) u62 62),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1571,Z6761,Z1571,Z1571⟩,⟨Z2413,Z7582,Z2413,Z2413⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R Z5267 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),Z7056,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),Z7806,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z251,(R Z4239 u87 87),Z251,Z251⟩,⟨(R Z1230 u87 87),(R Z5599 u107 107),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2020,Z7232,Z2020,Z2020⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z540 u91 91),(R Z4584 u62 62),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1469,(R Z6304 u80 80),Z1469,Z1469⟩,⟨Z2212,(R Z7432 u80 80),Z2212,Z2212⟩,Z3353⟩,⟨⟨Z747,(R Z4981 u15 15),Z747,Z747⟩,⟨(R u64 Z1615 64),Z6825,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u112 Z2491 112),Z7645,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3861,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1079,(R Z5350 u62 62),Z1079,Z1079⟩,⟨(R u117 Z1909 117),Z7108,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2788 117)⟩,⟨⟨(R Z330 u87 87),(R (R Z4362 u62 62) u91 91),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1291,Z5671,Z1291,Z1291⟩,⟨Z2059,Z7274,Z2059,Z2059⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z580 68),(R Z4713 u62 62),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1499,Z6533,Z1499,Z1499⟩,⟨Z2316,(R Z7459 u80 80),Z2316,Z2316⟩,Z3418⟩,⟨⟨(R u1 Z814 1),(R Z5011 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1653 u80 80),Z6867,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7674,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4068 u15 15),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1125,(R Z5438 u91 91),Z1125,Z1125⟩,⟨Z1948,Z7146,Z1948,Z1948⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z367 68),Z4428,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1328,(R Z5753 u107 107),Z1328,Z1328⟩,⟨(R u121 Z2115 121),Z7341,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z632 78),(R Z4916 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1542 78),Z6719,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u112 Z2377 112),Z7494,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3488⟩,⟨⟨(R u114 Z899 114),(R (R Z5100 u62 62) u91 91),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1723,(R Z6934 u80 80),Z1723,Z1723⟩,⟨(R (R Z2688 u50 50) u60 60),Z7705,(R (R Z2688 u50 50) u60 60),(R (R Z2688 u50 50) u60 60)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R Z5222 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,Z7009,Z1818,Z1818⟩,⟨(R u53 Z2729 53),Z7779,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4175,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1200,Z5543,Z1200,Z1200⟩,⟨Z1995,(R Z7197 u80 80),Z1995,Z1995⟩,(R Z2910 u128 128)⟩,⟨⟨(R Z462 u14 14),(R Z4520 u107 107),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1418 u60 60),Z5865,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2177,(R Z7417 u80 80),Z2177,Z2177⟩,(R u64 (R (R (R Z3290 u48 48) u60 60) u62 62) 64)⟩,⟨⟨(R u78 Z697 78),(R (R Z4954 u15 15) u91 91),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1595,(R Z6783 u80 80),Z1595,Z1595⟩,⟨(R u112 Z2430 112),Z7602,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5283 u62 62) u87 87) u107 107),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),(R Z7070 u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,Z7819,Z2753,Z2753⟩⟩,⟨⟨Z264,(R (R Z4248 u62 62) u87 87),Z264,Z264⟩,⟨Z1234,Z5609,Z1234,Z1234⟩,⟨Z2025,Z7238,Z2025,Z2025⟩,(R u121 Z2938 121)⟩,⟨⟨Z546,(R (R Z4613 u62 62) u107 107),Z546,Z546⟩,⟨Z1473,Z6353,Z1473,Z1473⟩,⟨(R Z2264 u48 48),(R Z7438 u80 80),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3373⟩,⟨⟨Z751,(R (R Z4989 u15 15) u62 62),Z751,Z751⟩,⟨(R u64 Z1619 64),Z6833,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z7653,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3880,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,(R (R Z5388 u62 62) u107 107),Z1098,Z1098⟩,⟨(R u117 Z1917 117),Z7112,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u4 Z335 4),Z4376,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1305,(R Z5685 u62 62),Z1305,Z1305⟩,⟨(R u112 Z2065 112),Z7281,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u68 Z592 68),Z4719,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1505,Z6545,Z1505,Z1505⟩,⟨Z2321,(R Z7468 u80 80),Z2321,Z2321⟩,Z3425⟩,⟨⟨(R u65 Z849 65),(R (R Z5021 u15 15) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6878,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2634,Z7682,Z2634,Z2634⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4088 u15 15) u107 107),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1132,(R (R Z5462 u62 62) u91 91),Z1132,Z1132⟩,⟨Z1957,Z7159,Z1957,Z1957⟩,Z2859⟩,⟨⟨(R Z384 u80 80),Z4452,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R Z1338 u122 122),(R Z5766 u62 62),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2128 121),Z7370,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z637,(R (R Z4923 u15 15) u87 87),Z637,Z637⟩,⟨(R u78 Z1546 78),(R Z6733 u80 80),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u78 Z2384 78),Z7508,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3495⟩,⟨⟨Z911,Z5116,Z911,Z911⟩,⟨(R u114 Z1744 114),(R Z6941 u80 80),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R Z2692 u50 50) u60 60),Z7715,(R (R Z2692 u50 50) u60 60),(R (R Z2692 u50 50) u60 60)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R Z5235 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),Z7023,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z7791,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4196 u87 87) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1219,(R Z5564 u62 62),Z1219,Z1219⟩,⟨Z2005,Z7202,Z2005,Z2005⟩,(R u57 Z2917 57)⟩,⟨⟨(R u78 Z478 78),Z4540,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u124 Z1433 124),Z5989,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R Z2186 u122 122),(R Z7423 u80 80),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3323⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R Z4965 u15 15) u91 91),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R Z1603 u87 87),(R Z6788 u80 80),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R u112 Z2437 112),Z7634,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3570⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5306 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),(R Z7077 u80 80),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7828,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨Z277,(R Z4305 u62 62),Z277,Z277⟩,⟨(R u57 Z1248 57),(R Z5624 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2029,Z7251,Z2029,Z2029⟩,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u4 Z555 4),Z4629,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1479,Z6423,Z1479,Z1479⟩,⟨(R u112 Z2279 112),(R Z7445 u80 80),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3382⟩,⟨⟨(R Z755 u80 80),(R Z4997 u15 15),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1623,Z6850,Z1623,Z1623⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7658,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3884,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1104,(R Z5417 u62 62),Z1104,Z1104⟩,⟨Z1931,Z7121,Z1931,Z1931⟩,(R u53 Z2818 53)⟩,⟨⟨(R u4 Z345 4),Z4392,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1315,(R Z5707 u62 62),Z1315,Z1315⟩,⟨(R u112 Z2071 112),Z7290,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩,⟨⟨Z619,(R Z4731 u62 62),Z619,Z619⟩,⟨(R u78 Z1529 78),Z6561,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2344,(R Z7472 u80 80),Z2344,Z2344⟩,Z3441⟩,⟨⟨Z885,(R Z5035 u15 15),Z885,Z885⟩,⟨(R u65 Z1689 65),Z6898,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z7690,Z2649,Z2649⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4108 u15 15),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1139,(R (R Z5476 u91 91) u107 107),Z1139,Z1139⟩,⟨Z1968,Z7167,Z1968,Z1968⟩,Z2878⟩,⟨⟨(R u1 Z398 1),(R Z4461 u62 62),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1346,(R Z5784 u62 62),Z1346,Z1346⟩,⟨Z2149,Z7384,Z2149,Z2149⟩,Z3211⟩,⟨⟨Z641,(R (R (R Z4928 u15 15) u87 87) u107 107),Z641,Z641⟩,⟨Z1555,Z6743,Z1555,Z1555⟩,⟨(R u112 Z2388 112),Z7536,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3503⟩,⟨⟨Z938,(R Z5146 u62 62),Z938,Z938⟩,⟨(R u114 Z1755 114),Z6953,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2698,Z7728,Z2698,Z2698⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R Z5254 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),Z7042,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),Z7800,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,(R Z4212 u87 87),Z225,Z225⟩,⟨Z1224,(R Z5586 u62 62),Z1224,Z1224⟩,⟨Z2010,Z7221,Z2010,Z2010⟩,(R u57 Z2921 57)⟩,⟨⟨Z493,Z4552,Z493,Z493⟩,⟨(R u124 Z1439 124),Z6224,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2196,(R Z7427 u80 80),Z2196,Z2196⟩,Z3339⟩,⟨⟨Z743,(R (R Z4977 u15 15) u62 62),Z743,Z743⟩,⟨Z1611,Z6812,Z1611,Z1611⟩,⟨(R Z2453 u107 107),Z7639,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3837,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5325 u62 62) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),Z7093,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7844,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4320 u91 91),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1279 121),(R Z5648 u62 62),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2052 u48 48),Z7266,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z563 4),Z4696,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1495,Z6473,Z1495,Z1495⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z7451 u80 80),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3388⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u48 48),(R (R Z5003 u15 15) u107 107),(R (R (R Z781 u14 14) u15 15) u48 48),(R (R (R Z781 u14 14) u15 15) u48 48)⟩,⟨Z1633,Z6857,Z1633,Z1633⟩,⟨(R u114 Z2602 114),Z7665,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3892,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1115,(R Z5430 u91 91),Z1115,Z1115⟩,⟨Z1942,Z7131,Z1942,Z1942⟩,(R u53 Z2822 53)⟩,⟨⟨(R u4 Z352 4),(R Z4414 u62 62),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1320,(R Z5730 u62 62),Z1320,Z1320⟩,⟨Z2083,Z7332,Z2083,Z2083⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z627 78),(R Z4909 u15 15),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u78 Z1536 78),Z6668,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2348,(R Z7479 u80 80),Z2348,Z2348⟩,Z3471⟩,⟨⟨(R Z890 u50 50),(R Z5053 u15 15),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u65 Z1700 65),Z6910,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u113 113),Z7695,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4118 u15 15),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1155,(R (R Z5504 u62 62) u91 91),Z1155,Z1155⟩,⟨Z1973,Z7180,Z1973,Z1973⟩,Z2895⟩,⟨⟨(R u65 Z422 65),Z4468,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R (R Z5809 u62 62) u107 107),Z1358,Z1358⟩,⟨Z2158,(R Z7399 u80 80),Z2158,Z2158⟩,Z3257⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4935 u15 15) u62 62) u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1562,Z6752,Z1562,Z1562⟩,⟨(R u78 Z2393 78),Z7568,(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3530⟩,⟨⟨(R Z966 u87 87),(R Z5185 u62 62),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1782,Z6972,Z1782,Z1782⟩,⟨(R u124 (R u114 Z2706 114) 124),Z7744,(R u124 (R u114 Z2706 114) 124),(R u124 (R u114 Z2706 114) 124)⟩,Z3732⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25557 ok25557)
